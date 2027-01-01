/** Explicit adoption, validation, pin verification, and merging of user-audited
 * declarative foreign contracts (docs/drafts/user-contract-audits.md).
 *
 * Uses the exact same contract parser (`parseForeignContracts`), trust checks
 * (`checkTrust`), and clause elaboration (`elaborateRequires`) as TScert's
 * built-in library specs. All filesystem reads go through `tools/files.mts` so
 * every adopted manifest, contract `.d.ts`, `@pin` file, and `@package`
 * `package.json` is recorded as an observed stage input and invalidates cached
 * parse stages on edit. */
import { createHash } from "node:crypto";
import { dirname, isAbsolute, join, relative, resolve, sep } from "node:path";
import type { ContractMeta, FilePin, PackagePin } from "./builtin-trust.mts";
import type { TypeTerm } from "./declaration-types.mts";
import {
  arraySpec, functionSpec, interfaceSpec, primitiveKinds, primitiveSpec,
  type PrimitiveKind, type SpecEntry,
} from "./array-prototype.mts";
import { globalsSpec, type GlobalEntry } from "./library-globals.mts";
import { modulesSpec, reviewedTexts, type ModuleEntry } from "./library-modules.mts";
import { typeCompanions, typeRegistry, typesSpec, views, type TypeEntry } from "./library-types.mts";
import { parseForeignContracts, type ForeignContracts } from "./foreign-contracts.mts";
import { orAbsent, present, readBytes, realPath } from "./files.mts";

/** Manifest filename a project may place beside its `tsconfig.json` to adopt
 * audited contracts explicitly. Never read from inside `node_modules/`. */
export const contractsManifestName = "tscert.contracts.json";

/** One adopted contract file resolved from `tscert.contracts.json` or `--adopt`. */
export type AdoptedContractSpec = {
  /** Absolute path to the `.d.ts` contract file. */
  readonly path: string;
  /** Display path reported in diagnostics and `--contracts`. */
  readonly display: string;
  /** Optional pinned SHA-256 digest of the contract `.d.ts` file bytes (required
   * when adopting a contract located inside `node_modules/` or outside the project). */
  readonly sha256?: string;
  /** Where adoption came from (`"manifest"` or `"cli"`). */
  readonly source: "manifest" | "cli";
};

/** Checked pin evidence recorded for one user-adopted contract entry when applied. */
export type CheckedFilePin = {
  readonly path: string;
  readonly sha256: string;
  readonly status: "matched";
};

/** Checked package pin evidence recorded when `@package` matched the declaring package. */
export type CheckedPackagePin = {
  readonly name: string;
  readonly version: string;
  readonly status: "matched";
};

/** Provenance of one user-adopted contract entry applied during declaration collection.
 * Stored alongside `Fragment` in `Parsed` (`pipeline/parse-stage.mts`) so warm stage
 * replays report identical attribution without changing Lean's wire format. */
export type ContractProvenance = {
  readonly kind: "ambient" | "module" | "global" | "prototype" | "interface" | "type";
  /** Exact matching key used by `contractsOf` (`pipeline/verify-source.mts`) to
   * attribute Lean `ContractRead` records unambiguously back to this user contract:
   * value reads match `(specifier, imported, local)` verbatim; member reads match
   * the emitted `DeclarationIdentity` `(declModule, declName)` plus optional `memberKey`. */
  readonly target: {
    readonly specifier?: string;
    readonly imported?: string;
    readonly local?: string;
    readonly declModule?: string;
    readonly declName?: string;
    readonly memberKey?: string;
  };
  readonly file: string;
  readonly line: number;
  readonly spec: string;
  readonly reviewed: readonly string[];
  readonly packagePin: CheckedPackagePin | null;
  readonly filePins: readonly CheckedFilePin[];
  readonly tests: readonly string[];
  readonly overrides: string | null;
};

/** Base set of built-in library contracts (defaulting to TScert's `tools/contracts/`). */
export type BuiltinContractSet = {
  readonly modules: readonly ModuleEntry[];
  readonly globals: readonly GlobalEntry[];
  readonly array: readonly SpecEntry[];
  readonly primitives: Readonly<Record<PrimitiveKind, readonly SpecEntry[]>>;
  readonly interfaces: ReadonlyMap<string, readonly SpecEntry[]>;
  readonly functionProto: readonly SpecEntry[];
  readonly types: readonly TypeEntry[];
};

/** Unified contract set consulted during declaration collection, combining
 * TScert's built-in library specs with any explicitly adopted user contracts. */
export type ActiveContracts = BuiltinContractSet & {
  /** Exact object identities of entries supplied by user-adopted contracts. */
  readonly userEntries: ReadonlySet<object>;
  /** Maps a user entry with `@override` to the built-in file path it replaced. */
  readonly overrides: ReadonlyMap<object, string>;
  /** Canonical list of adopted contract files active for this run. */
  readonly adoptedFiles: readonly string[];
};

/** Default built-in contract set loaded from `tools/contracts/`. */
export function defaultBuiltinContracts(): BuiltinContractSet {
  return {
    modules: modulesSpec,
    globals: globalsSpec,
    array: arraySpec,
    primitives: primitiveSpec,
    interfaces: interfaceSpec,
    functionProto: functionSpec,
    types: typesSpec,
  };
}

/** Default active contracts with no user contracts adopted. */
export function defaultActiveContracts(): ActiveContracts {
  return {
    ...defaultBuiltinContracts(),
    userEntries: new Set<object>(),
    overrides: new Map<object, string>(),
    adoptedFiles: [],
  };
}

const sha256Hex = (bytes: Buffer | string): string =>
  createHash("sha256").update(bytes).digest("hex");

function isPlainObject(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function insideNodeModules(filePath: string): boolean {
  const parts = filePath.split(/[\\/]/);
  return parts.includes("node_modules");
}

function isOutsideRoot(filePath: string, rootDir: string): boolean {
  const rel = relative(rootDir, filePath);
  return rel === ".." || rel.startsWith(`..${sep}`) || isAbsolute(rel);
}

function normalizeDisplayPath(absPath: string, baseDir: string | null): string {
  if (baseDir !== null) {
    const rel = relative(baseDir, absPath).split(sep).join("/");
    if (rel !== ".." && !rel.startsWith("../") && !isAbsolute(rel)) return rel;
  }
  return absPath;
}

/** Whether `filePath` has a TypeScript declaration file extension (`.d.ts`, `.d.mts`, `.d.cts`). */
export function isContractDeclarationFile(filePath: string): boolean {
  return filePath.endsWith(".d.ts") || filePath.endsWith(".d.mts") || filePath.endsWith(".d.cts");
}

function assertContractFileExtension(filePath: string, where: string): void {
  if (!isContractDeclarationFile(filePath)) {
    throw Error(`${where}: adopted contract file must be a declaration file (.d.ts, .d.mts, or .d.cts), got ${JSON.stringify(filePath)}`);
  }
}

/** Read and validate a project's `tscert.contracts.json` manifest if present
 * beside `tsconfigPath`. Never reads manifests located inside `node_modules/`. */
export function readProjectContractManifest(tsconfigPath: string | undefined): AdoptedContractSpec[] {
  if (tsconfigPath === undefined) return [];
  const projectDir = dirname(resolve(tsconfigPath));
  const realProjectDir = orAbsent(realPath, projectDir) ?? projectDir;
  if (insideNodeModules(projectDir) || insideNodeModules(realProjectDir)) return [];
  const manifestPath = join(projectDir, contractsManifestName);
  if (!present(manifestPath)) return [];
  return parseContractManifestFile(manifestPath, projectDir);
}

/** Parse a `tscert.contracts.json` file at `manifestPath` (read through `tools/files.mts`). */
export function parseContractManifestFile(manifestPath: string, projectDir: string = dirname(resolve(manifestPath))): AdoptedContractSpec[] {
  const rawBytes = readBytes(manifestPath);
  let parsed: unknown;
  try {
    parsed = JSON.parse(rawBytes.toString("utf8"));
  } catch (error) {
    const msg = error instanceof Error ? error.message : String(error);
    throw Error(`${manifestPath}: invalid JSON in ${contractsManifestName}: ${msg}`);
  }
  if (!isPlainObject(parsed)) {
    throw Error(`${manifestPath}: ${contractsManifestName} must be a JSON object with a "contracts" array`);
  }
  for (const key of Object.keys(parsed)) {
    if (key !== "contracts") {
      throw Error(`${manifestPath}: unknown field ${JSON.stringify(key)} in ${contractsManifestName} (expected only "contracts")`);
    }
  }
  const list = parsed["contracts"];
  if (!Array.isArray(list)) {
    throw Error(`${manifestPath}: "contracts" in ${contractsManifestName} must be an array`);
  }
  const realProject = orAbsent(realPath, projectDir) ?? resolve(projectDir);
  const out: AdoptedContractSpec[] = [];
  const seen = new Set<string>();
  for (let i = 0; i < list.length; i++) {
    const item: unknown = list[i];
    const where = `${manifestPath}: contracts[${i}]`;
    let rawPath: string;
    let sha256: string | undefined;
    if (typeof item === "string") {
      rawPath = item;
    } else if (isPlainObject(item)) {
      for (const k of Object.keys(item)) {
        if (k !== "path" && k !== "sha256") {
          throw Error(`${where}: unknown field ${JSON.stringify(k)} (expected "path" and optional "sha256")`);
        }
      }
      const p = item["path"];
      const h = item["sha256"];
      if (typeof p !== "string" || p.trim() === "") {
        throw Error(`${where}: "path" must be a non-empty string`);
      }
      if (h !== undefined) {
        if (typeof h !== "string" || !/^[0-9a-f]{64}$/.test(h)) {
          throw Error(`${where}: "sha256" must be a 64-character lowercase hex digest`);
        }
        sha256 = h;
      }
      rawPath = p;
    } else {
      throw Error(`${where}: expected a contract file path string or { "path", "sha256"? } object`);
    }
    const absPath = resolve(projectDir, rawPath);
    assertContractFileExtension(rawPath, where);
    const resolvedReal = orAbsent(realPath, absPath) ?? absPath;
    if (!present(absPath)) {
      throw Error(`${where}: adopted contract file not found: ${rawPath} (resolved to ${absPath})`);
    }
    if ((insideNodeModules(absPath) || insideNodeModules(resolvedReal) || isOutsideRoot(resolvedReal, realProject)) && sha256 === undefined) {
      throw Error(
        `${where}: contract ${rawPath} resolves outside the project or inside node_modules/ and requires a pinned "sha256" digest in ${contractsManifestName}; ` +
        `audit the file and run \`tscert contracts pin --manifest ${contractsManifestName} --write\``,
      );
    }
    if (seen.has(resolvedReal)) {
      throw Error(`${where}: duplicate adopted contract path ${rawPath}`);
    }
    seen.add(resolvedReal);
    out.push({
      path: absPath,
      display: normalizeDisplayPath(absPath, projectDir),
      ...(sha256 === undefined ? {} : { sha256 }),
      source: "manifest",
    });
  }
  return out;
}

/** Combine manifest-adopted contracts with explicit CLI `--adopt` paths. */
export function resolveAdoptedContracts(
  tsconfigPath: string | undefined,
  cliAdopted: readonly string[],
): AdoptedContractSpec[] {
  const projectDir = tsconfigPath !== undefined ? dirname(resolve(tsconfigPath)) : null;
  const manifestEntries = readProjectContractManifest(tsconfigPath);
  const out: AdoptedContractSpec[] = [...manifestEntries];
  const seen = new Set<string>(manifestEntries.map(e => orAbsent(realPath, e.path) ?? e.path));
  for (const raw of cliAdopted) {
    assertContractFileExtension(raw, "--adopt");
    const absPath = resolve(raw);
    if (!present(absPath)) {
      throw Error(`--adopt: contract file not found: ${raw} (resolved to ${absPath})`);
    }
    const real = orAbsent(realPath, absPath) ?? absPath;
    if (seen.has(real)) continue;
    seen.add(real);
    out.push({
      path: absPath,
      display: normalizeDisplayPath(absPath, projectDir),
      source: "cli",
    });
  }
  return out;
}

/** Check whether a built-in GlobalEntry uses language-level lowering or intrinsics. */
function isLanguageLevelGlobal(entry: GlobalEntry): boolean {
  return entry.test !== undefined || entry.freezes === true || entry.receiverApply === true ||
    entry.templateTag !== undefined || entry.intrinsic !== undefined || entry.typeOf !== undefined ||
    entry.serialized !== undefined || entry.privateView !== undefined || entry.filled !== undefined ||
    entry.prototypeTest !== undefined || entry.ownString !== undefined;
}

/** Check whether a built-in ModuleEntry uses language-level lowering or intrinsics. */
function isLanguageLevelModule(entry: ModuleEntry): boolean {
  return entry.lowering !== undefined || entry.serialized !== undefined;
}

function typeTermHasHostTag(term: TypeTerm | null | undefined): boolean {
  if (term === null || term === undefined) return false;
  if (term.k === "object") return term.host !== undefined;
  if (term.k === "intersection" || term.k === "union") return term.parts.some(typeTermHasHostTag);
  return false;
}

/** Check whether a built-in TypeEntry uses language-level view or host tags (including across intersections). */
function isLanguageLevelType(entry: TypeEntry): boolean {
  return entry.view !== undefined || typeTermHasHostTag(entry.definition.expression);
}

/** Validate that a parsed foreign contract file contains no language-level constructs (Scope). */
export function assertUserContractScope(parsed: ForeignContracts, fileDisplay: string): void {
  if (parsed.intrinsics.length > 0) {
    throw Error(
      `${fileDisplay}: user contracts cannot declare \`declare namespace Intrinsics\` or @intrinsic entries (language-level contracts stay with the verifier)`,
    );
  }
  if (parsed.hostGetters.length > 0 || parsed.hostSetters.length > 0) {
    throw Error(
      `${fileDisplay}: user contracts cannot declare host getter/setter @intrinsic accessors (language-level contracts stay with the verifier)`,
    );
  }
  if (parsed.symbolMarks.size > 0) {
    throw Error(
      `${fileDisplay}: user contracts cannot declare @symbolMark entries (language-level contracts stay with the verifier)`,
    );
  }
  if (parsed.prototypeHooks.size > 0) {
    throw Error(
      `${fileDisplay}: user contracts cannot declare @absentHook prototype hooks (language-level contracts stay with the verifier)`,
    );
  }
  if (parsed.openReadKeys.size > 0 || parsed.receiverOpenReadKeys.size > 0) {
    throw Error(
      `${fileDisplay}: user contracts cannot declare @openRead or @openReadReceiver keys (language-level contracts stay with the verifier)`,
    );
  }
  if (parsed.definitions.size > 0 || parsed.templates.size > 0) {
    throw Error(
      `${fileDisplay}: user contracts cannot declare @nominal or @typeModule definitions/templates (language-level contracts stay with the verifier)`,
    );
  }
  const checkMeta = (meta: ContractMeta | undefined, label: string): void => {
    if (meta === undefined) return;
    if (meta.languageTags !== undefined && meta.languageTags.length > 0) {
      const tags = meta.languageTags.map(t => `@${t}`).join(", ");
      throw Error(
        `${meta.file}:${meta.line}: user contract for ${label} cannot use ${tags} (language-level contracts stay with the verifier)`,
      );
    }
  };
  for (const e of parsed.modules) checkMeta(e.meta, `${e.module}.${e.member ?? e.name}`);
  for (const e of parsed.globals) checkMeta(e.meta, e.member ? `${e.global}.${e.member}` : e.global);
  for (const [iface, entries] of parsed.interfaces) {
    for (const e of entries) checkMeta(e.meta, `${iface}.${e.name}`);
  }
  for (const e of parsed.types) {
    checkMeta(e.meta, e.name);
    if (isLanguageLevelType(e)) {
      const loc = e.meta ? `${e.meta.file}:${e.meta.line}` : fileDisplay;
      throw Error(`${loc}: user contract for type ${e.name} cannot use @view or @hostTag (language-level contracts stay with the verifier)`);
    }
  }
}

/** Verify every `@pin <rel-path> sha256:<hex>` declared on an entry by reading
 * the target file through `tools/files.mts` (recorded as stage observations). */
export function verifyFilePins(contractAbsPath: string, meta: ContractMeta | undefined): CheckedFilePin[] {
  if (meta === undefined || meta.filePins === undefined || meta.filePins.length === 0) return [];
  const baseDir = dirname(resolve(contractAbsPath));
  const checked: CheckedFilePin[] = [];
  for (const pin of meta.filePins) {
    const target = resolve(baseDir, pin.path);
    if (!present(target)) {
      throw Error(
        `${meta.file}:${meta.line}: @pin file not found: ${pin.path} (resolved to ${target}); ` +
        `restore the file or re-audit and run \`tscert contracts pin ${meta.file} --write\``,
      );
    }
    const actual = sha256Hex(readBytes(target));
    if (actual !== pin.sha256) {
      throw Error(
        `${meta.file}:${meta.line}: @pin mismatch for ${pin.path}: pinned sha256:${pin.sha256.slice(0, 12)}…, ` +
        `on disk sha256:${actual.slice(0, 12)}…; re-audit the changed file and run \`tscert contracts pin ${meta.file} --write\``,
      );
    }
    checked.push({ path: pin.path, sha256: pin.sha256, status: "matched" });
  }
  return checked;
}

/** Walk up from `declFilePath` through `tools/files.mts` to find its enclosing
 * `package.json` and check that its `name` and `version` match `pin`. */
export function verifyPackagePin(declFilePath: string, pin: PackagePin, meta: ContractMeta): CheckedPackagePin {
  let dir = dirname(resolve(declFilePath));
  while (true) {
    const manifestPath = join(dir, "package.json");
    if (present(manifestPath)) {
      let parsed: unknown;
      try {
        parsed = JSON.parse(readBytes(manifestPath).toString("utf8"));
      } catch {
        throw Error(`${meta.file}:${meta.line}: could not parse ${manifestPath} while checking @package ${pin.name}@${pin.version}`);
      }
      if (isPlainObject(parsed) && typeof parsed["name"] === "string") {
        const installedName = parsed["name"];
        const installedVersion = typeof parsed["version"] === "string" ? parsed["version"] : "<missing>";
        if (installedName !== pin.name || installedVersion !== pin.version) {
          throw Error(
            `${meta.file}:${meta.line}: @package pin mismatch: contract pins ${pin.name}@${pin.version}, ` +
            `but declaration resolves to ${installedName}@${installedVersion} (${manifestPath}); ` +
            `re-audit the package and run \`tscert contracts pin ${meta.file} --write\``,
          );
        }
        return { name: pin.name, version: pin.version, status: "matched" };
      }
    }
    const parent = dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }
  throw Error(
    `${meta.file}:${meta.line}: @package ${pin.name}@${pin.version} could not find an enclosing package.json for ${declFilePath}`,
  );
}

/** Parse one user contract file from disk (through `tools/files.mts`), verifying
 * `.d.ts` extension, manifest `sha256`, syntax, trust fields, bounds, scope,
 * and `@pin` file digests. */
export function loadSingleUserContract(spec: AdoptedContractSpec): ForeignContracts {
  assertContractFileExtension(spec.path, spec.display);
  const bytes = readBytes(spec.path);
  if (spec.sha256 !== undefined) {
    const actual = sha256Hex(bytes);
    if (actual !== spec.sha256) {
      throw Error(
        `${contractsManifestName}: sha256 mismatch for adopted contract ${spec.display}: ` +
        `manifest pins ${spec.sha256.slice(0, 12)}…, on disk ${actual.slice(0, 12)}…; ` +
        `review the contract changes and update ${contractsManifestName} (\`tscert contracts pin --manifest ${contractsManifestName} --write\`)`,
      );
    }
  }
  const parsed = parseForeignContracts(bytes.toString("utf8"), spec.display, {
    definitions: typeRegistry,
    companions: typeCompanions,
    viewsUnion: views,
    recordMeta: true,
    userScope: true,
  });
  assertUserContractScope(parsed, spec.display);
  const allMetas: (ContractMeta | undefined)[] = [
    ...parsed.modules.map(e => e.meta),
    ...parsed.globals.map(e => e.meta),
    ...[...parsed.interfaces.values()].flatMap(list => list.map(e => e.meta)),
    ...parsed.types.map(e => e.meta),
  ];
  const checkedPins = new Set<string>();
  for (const meta of allMetas) {
    if (meta === undefined || meta.filePins === undefined) continue;
    for (const pin of meta.filePins) {
      const k = `${meta.line}\0${pin.path}\0${pin.sha256}`;
      if (checkedPins.has(k)) continue;
      checkedPins.add(k);
      verifyFilePins(spec.path, meta);
    }
  }
  return parsed;
}

const moduleKey = (e: ModuleEntry): string => `${e.module}\0${e.name}\0${e.member ?? ""}\0${e.signature}`;
const globalKey = (e: GlobalEntry): string => `${e.origin ?? "library"}\0${e.global}\0${e.member ?? ""}\0${e.signature}`;
const specKey = (iface: string, e: SpecEntry): string => `${iface}\0${e.name}\0${e.signature}`;

/** Merge `userSpecs` into `base` (defaulting to TScert's built-ins), enforcing
 * fail-closed overlap rules and refusing duplicates across user files. */
export function mergeActiveContracts(
  userSpecs: readonly AdoptedContractSpec[],
  base: BuiltinContractSet = defaultBuiltinContracts(),
  preloaded?: ReadonlyMap<string, ForeignContracts>,
): ActiveContracts {
  if (userSpecs.length === 0) {
    return {
      ...base,
      userEntries: new Set<object>(),
      overrides: new Map<object, string>(),
      adoptedFiles: [],
    };
  }

  const modules: ModuleEntry[] = [...base.modules];
  const globals: GlobalEntry[] = [...base.globals];
  const array: SpecEntry[] = [...base.array];
  const primitives: Record<PrimitiveKind, SpecEntry[]> = {
    string: [...base.primitives.string],
    number: [...base.primitives.number],
    bigint: [...base.primitives.bigint],
    boolean: [...base.primitives.boolean],
  };
  const interfaces = new Map<string, SpecEntry[]>();
  for (const [k, v] of base.interfaces) interfaces.set(k, [...v]);
  const functionProto: SpecEntry[] = [...base.functionProto];
  const types: TypeEntry[] = [...base.types];

  const userEntries = new Set<object>();
  const overrides = new Map<object, string>();
  const seenUserKeys = new Map<string, string>();
  const adoptedFiles: string[] = [];

  const checkUserDuplicate = (key: string, label: string, meta: ContractMeta | undefined): void => {
    const loc = meta ? `${meta.file}:${meta.line}` : "<user contract>";
    const prev = seenUserKeys.get(key);
    if (prev !== undefined) {
      throw Error(`${loc}: duplicate user contract for ${label} (already declared at ${prev})`);
    }
    seenUserKeys.set(key, loc);
  };

  for (const spec of userSpecs) {
    const parsed = preloaded?.get(spec.path) ?? loadSingleUserContract(spec);
    adoptedFiles.push(spec.display);

    // 1. Module entries
    for (const entry of parsed.modules) {
      const k = `module\0${moduleKey(entry)}`;
      const label = `${entry.module}.${entry.member ?? entry.name}`;
      checkUserDuplicate(k, label, entry.meta);
      const sigs = new Set(reviewedTexts(entry));
      const existingIdx = modules.findIndex(m =>
        !userEntries.has(m) &&
        m.module === entry.module && m.name === entry.name && m.member === entry.member &&
        reviewedTexts(m).some(t => sigs.has(t)),
      );
      if (existingIdx >= 0) {
        const existing = modules[existingIdx];
        const loc = entry.meta ? `${entry.meta.file}:${entry.meta.line}` : spec.display;
        if (existing && isLanguageLevelModule(existing)) {
          throw Error(`${loc}: cannot override TScert's language-level contract for ${label} (@lowering entries stay with the verifier)`);
        }
        if (entry.meta?.override !== true) {
          throw Error(
            `${loc}: contract for ${label} overlaps TScert's built-in contract; ` +
            `add @override to replace it explicitly (TScert never silently replaces built-in contracts)`,
          );
        }
        modules.splice(existingIdx, 1, entry);
        overrides.set(entry, "tools/contracts/node-modules.d.ts");
      } else {
        modules.push(entry);
      }
      userEntries.add(entry);
    }

    // 2. Global & ambient entries
    for (const entry of parsed.globals) {
      const k = `global\0${globalKey(entry)}`;
      const label = entry.member ? `${entry.global}.${entry.member}` : entry.global;
      checkUserDuplicate(k, label, entry.meta);
      const existingIdx = globals.findIndex(g =>
        !userEntries.has(g) &&
        (g.origin ?? "library") === (entry.origin ?? "library") &&
        g.global === entry.global && g.member === entry.member && g.signature === entry.signature,
      );
      if (existingIdx >= 0) {
        const existing = globals[existingIdx];
        const loc = entry.meta ? `${entry.meta.file}:${entry.meta.line}` : spec.display;
        if (existing && isLanguageLevelGlobal(existing)) {
          throw Error(`${loc}: cannot override TScert's language-level contract for ${label} (@lowering/@intrinsic entries stay with the verifier)`);
        }
        if (entry.meta?.override !== true) {
          throw Error(
            `${loc}: contract for ${label} overlaps TScert's built-in contract; ` +
            `add @override to replace it explicitly (TScert never silently replaces built-in contracts)`,
          );
        }
        const builtinFile = (existing?.origin ?? "library") === "library"
          ? "tools/contracts/globals.d.ts"
          : "tools/contracts/node-globals.d.ts";
        globals.splice(existingIdx, 1, entry);
        overrides.set(entry, builtinFile);
      } else {
        globals.push(entry);
      }
      userEntries.add(entry);
    }

    // 3. Prototype & interface entries
    for (const [ifaceName, entries] of parsed.interfaces) {
      const primKind: PrimitiveKind | null =
        ifaceName === "String" ? "string"
        : ifaceName === "Number" ? "number"
        : ifaceName === "BigInt" ? "bigint"
        : ifaceName === "Boolean" ? "boolean"
        : null;
      const targetList =
        ifaceName === "Array" ? array
        : ifaceName === "Function" ? functionProto
        : primKind !== null ? primitives[primKind]
        : (interfaces.get(ifaceName) ?? (() => {
            const list: SpecEntry[] = [];
            interfaces.set(ifaceName, list);
            return list;
          })());
      const builtinFile =
        ifaceName === "Array" ? "tools/contracts/arrays.d.ts"
        : primKind !== null ? "tools/contracts/primitives.d.ts"
        : "tools/contracts/collections.d.ts";
      for (const entry of entries) {
        const k = `iface\0${specKey(ifaceName, entry)}`;
        const label = `${ifaceName}.prototype.${entry.name}`;
        checkUserDuplicate(k, label, entry.meta);
        const existingIdx = targetList.findIndex(e =>
          !userEntries.has(e) && e.name === entry.name && e.signature === entry.signature,
        );
        if (existingIdx >= 0) {
          const loc = entry.meta ? `${entry.meta.file}:${entry.meta.line}` : spec.display;
          if (entry.meta?.override !== true) {
            throw Error(
              `${loc}: contract for ${label} overlaps TScert's built-in contract; ` +
              `add @override to replace it explicitly (TScert never silently replaces built-in contracts)`,
            );
          }
          targetList.splice(existingIdx, 1, entry);
          overrides.set(entry, builtinFile);
        } else {
          targetList.push(entry);
        }
        userEntries.add(entry);
      }
    }

    // 4. Stated types
    for (const entry of parsed.types) {
      const k = `type\0${entry.name}`;
      checkUserDuplicate(k, entry.name, entry.meta);
      const existingIdx = types.findIndex(t => !userEntries.has(t) && t.name === entry.name);
      if (existingIdx >= 0) {
        const existing = types[existingIdx];
        const loc = entry.meta ? `${entry.meta.file}:${entry.meta.line}` : spec.display;
        if (existing && isLanguageLevelType(existing)) {
          throw Error(`${loc}: cannot override TScert's language-level type contract for ${entry.name} (@view/@hostTag entries stay with the verifier)`);
        }
        if (entry.meta?.override !== true) {
          throw Error(
            `${loc}: type contract for ${entry.name} overlaps TScert's built-in contract; ` +
            `add @override to replace it explicitly`,
          );
        }
        types.splice(existingIdx, 1, entry);
        overrides.set(entry, "tools/contracts/types.d.ts");
      } else {
        types.push(entry);
      }
      userEntries.add(entry);
    }
  }

  // Verify primitiveKinds coverage stays total.
  for (const kind of primitiveKinds) {
    if (primitives[kind] === undefined) throw Error(`missing primitive contract list for ${kind}`);
  }

  return {
    modules,
    globals,
    array,
    primitives,
    interfaces,
    functionProto,
    types,
    userEntries,
    overrides,
    adoptedFiles,
  };
}

/** Load and merge all explicitly adopted user contracts for a run (project
 * manifest beside `tsconfigPath` + explicit CLI `--adopt` paths). */
export function loadActiveContracts(
  tsconfigPath: string | undefined,
  cliAdopted: readonly string[] = [],
  base: BuiltinContractSet = defaultBuiltinContracts(),
): ActiveContracts {
  const specs = resolveAdoptedContracts(tsconfigPath, cliAdopted);
  return mergeActiveContracts(specs, base);
}

/** Build a `ContractProvenance` record for a user-supplied entry applied during
 * declaration collection, or return `null` for a built-in TScert entry. */
export function provenanceForEntry(
  contracts: ActiveContracts,
  entry: object,
  kind: ContractProvenance["kind"],
  target: ContractProvenance["target"],
  reviewed: readonly string[],
  meta: ContractMeta | undefined,
  packagePin: CheckedPackagePin | null = null,
): ContractProvenance | null {
  if (!contracts.userEntries.has(entry) || meta === undefined) return null;
  const filePins: CheckedFilePin[] = (meta.filePins ?? []).map(p => ({
    path: p.path,
    sha256: p.sha256,
    status: "matched",
  }));
  return {
    kind,
    target,
    file: meta.file,
    line: meta.line,
    spec: meta.spec,
    reviewed: [...reviewed],
    packagePin,
    filePins,
    tests: [...(meta.tests ?? [])],
    overrides: contracts.overrides.get(entry) ?? null,
  };
}
