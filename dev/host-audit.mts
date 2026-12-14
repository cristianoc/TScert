// General host-library contract auditing and lockfile tool
// (HOST-FAMILIES.md, SOURCE-CONTRACTS.md, COMPILER-API.md).
//
// Splits a host library's audited contract into two artifacts:
//   1. A compact, human-authored overlay `.d.ts` (checked by `tsc` against the
//      real upstream package declarations — e.g. `tools/contracts/typescript.d.ts`).
//   2. A machine-generated audit lockfile `.audit.json` pinning the package's
//      declaration digest, guard closure SHA-256s, extracted guard tag sets,
//      upstream declaration texts, and audited runtime JS implementations
//      (e.g. `tools/contracts/typescript.audit.json`).
//
// Usage:
//   node dev/host-audit.mts lock [<overlay.d.ts>] [--out <file.audit.json>] [--write | --check]
//   node dev/host-audit.mts audit [<overlay.d.ts>] [--lock <file.audit.json>]
//   node dev/host-audit.mts scaffold <pkg> --from <dir> --entry <subpath> --root <Interface> --tag <field>:<number|string>:<Enum> [--sync-entry <subpath>] [--marker <Name>] [--out <overlay.d.ts>]
import { createHash } from "node:crypto";
import { readdirSync, readFileSync, realpathSync, writeFileSync } from "node:fs";
import { dirname, join, relative, resolve, sep } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { guardClosure } from "../tools/guard-closure.mts";
import { findPackage, nodeResolve } from "../tools/files.mts";
import {
  combineHostFamily, loadHostFamilyAudit, loadHostFamilyOverlay,
  type HostFamilyAudit, type HostFamilyOverlay,
} from "../tools/foreign-contracts.mts";
import type { FamilyDescription } from "../tools/host-families.mts";
import { syntax as ts } from "../tools/syntax.mts";
import { runDirectory } from "../pipeline/run-directory.mts";
import { guardTable, openAuditParser, type AuditParser } from "./guard-table.mts";

const repository = resolve(import.meta.dirname, "..");

const isRecord = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !Array.isArray(v);

/** Default audit lockfile path beside an overlay `.d.ts` file. */
export function defaultAuditPath(overlayPath: string): string {
  return overlayPath.endsWith(".d.ts")
    ? `${overlayPath.slice(0, -".d.ts".length)}.audit.json`
    : `${overlayPath}.audit.json`;
}

/** Resolve a package root from an overlay's `@installation` directory (relative
 * to the repository root, or relative to `overlayPath` when starting with `.`). */
function resolvePackageRoot(pkgName: string, installationFrom: string, overlayPath: string): string {
  const base = installationFrom.startsWith(".") ? resolve(dirname(overlayPath), installationFrom)
    : resolve(repository, installationFrom);
  const found = findPackage(pkgName, base);
  if (found === null) {
    throw Error(`package ${pkgName} does not resolve from ${installationFrom}`);
  }
  return realpathSync(found);
}

/** Walk the declaration inventory of a package root (matching
 * `family-activation.mts`'s `declarationInventory` and `declarationsDigest`,
 * without importing `compiler-api.mts` so bootstrapping from scratch works). */
function packageDeclarationInventory(root: string): string[] {
  const real = realpathSync(root);
  const files: string[] = [];
  const walk = (dir: string): void => {
    for (const entry of readdirSync(dir, { withFileTypes: true })) {
      const full = join(dir, entry.name);
      if (entry.isSymbolicLink()) continue;
      if (entry.isDirectory()) {
        if (entry.name !== "node_modules") walk(full);
      } else if (/\.d\.[^./]+\.ts$/.test(entry.name)) {
        throw Error(`the package at ${real} holds ${relative(real, full)}, a declaration of an arbitrary extension`);
      } else if (/\.d\.[mc]?ts$/.test(entry.name)) {
        files.push(relative(real, full).split(sep).join("/"));
      }
    }
  };
  walk(real);
  return files.sort();
}

function packageDeclarationsDigest(root: string, inventory: readonly string[]): { version: string; digest: string } {
  const real = realpathSync(root);
  const manifest: unknown = JSON.parse(readFileSync(join(real, "package.json"), "utf8"));
  const version = isRecord(manifest) && typeof manifest["version"] === "string" ? manifest["version"] : "";
  const hash = createHash("sha256");
  hash.update(`${version}\0`);
  for (const file of inventory) {
    hash.update(`${file}\0`);
    hash.update(readFileSync(join(real, file)));
    hash.update("\0");
  }
  return { version, digest: hash.digest("hex") };
}

function resolveEntryModule(root: string, pkgName: string, entryPoint: string): string {
  const realRoot = realpathSync(root);
  const specifier = entryPoint === "." ? pkgName : `${pkgName}${entryPoint.slice(1)}`;
  const resolved = nodeResolve(specifier, join(root, "package.json"));
  if (resolved === null) throw Error(`Node resolves no ${entryPoint} in ${pkgName}`);
  const rel = relative(realRoot, fileURLToPath(resolved)).split(sep).join("/");
  if (rel.startsWith("..")) throw Error(`${entryPoint} resolves outside ${pkgName}: ${rel}`);
  return rel;
}

type DeclEntry = { readonly file: string; readonly text: string };
type MemberEntry = { readonly file: string; readonly name: string; readonly text: string };

type PackageDeclIndex = {
  readonly headers: ReadonlyMap<string, readonly DeclEntry[]>;
  readonly members: ReadonlyMap<string, readonly MemberEntry[]>;
  readonly typeAliases: ReadonlyMap<string, readonly DeclEntry[]>;
  readonly functions: ReadonlyMap<string, readonly DeclEntry[]>;
};

function propertyNameText(node: ts.PropertyName, tree: ts.SourceFile): string | null {
  if (ts.isIdentifier(node)) return node.text;
  if (ts.isStringLiteral(node) || ts.isNumericLiteral(node)) return node.text;
  if (ts.isComputedPropertyName(node)) return node.getText(tree).trim();
  return null;
}

function declarationMemberName(member: ts.Node, tree: ts.SourceFile): string | null {
  if (
    ts.isPropertySignatureDeclaration(member) || ts.isMethodSignatureDeclaration(member) ||
    ts.isPropertyDeclaration(member) || ts.isMethodDeclaration(member) ||
    ts.isGetAccessorDeclaration(member) || ts.isSetAccessorDeclaration(member)
  ) {
    return propertyNameText(member.name, tree);
  }
  return null;
}

function buildDeclIndex(root: string, inventory: readonly string[], scratch: string, parser: AuditParser): PackageDeclIndex {
  const headers = new Map<string, DeclEntry[]>();
  const members = new Map<string, MemberEntry[]>();
  const typeAliases = new Map<string, DeclEntry[]>();
  const functions = new Map<string, DeclEntry[]>();

  const pushMap = <T,>(map: Map<string, T[]>, key: string, value: T): void => {
    const existing = map.get(key);
    if (existing) existing.push(value);
    else map.set(key, [value]);
  };

  for (const rel of inventory) {
    const text = readFileSync(join(root, rel), "utf8");
    const copy = join(scratch, `decl_${rel.replaceAll("/", "_")}`);
    const tree = parser.openText(copy, text);
    for (const stmt of tree.statements) {
      if (ts.isInterfaceDeclaration(stmt) || ts.isClassDeclaration(stmt)) {
        const owner = stmt.name?.text;
        if (!owner) continue;
        const raw = stmt.getText(tree).trim();
        const brace = raw.indexOf("{");
        if (brace >= 0) pushMap(headers, owner, { file: rel, text: raw.slice(0, brace + 1).trim() });
        for (const m of stmt.members) {
          const mName = declarationMemberName(m, tree);
          if (mName !== null) pushMap(members, owner, { file: rel, name: mName, text: m.getText(tree).trim() });
        }
      } else if (ts.isTypeAliasDeclaration(stmt)) {
        pushMap(typeAliases, stmt.name.text, { file: rel, text: stmt.getText(tree).trim() });
      } else if (ts.isFunctionDeclaration(stmt) && stmt.name) {
        pushMap(functions, stmt.name.text, { file: rel, text: stmt.getText(tree).trim() });
      }
    }
  }
  return { headers, members, typeAliases, functions };
}

function preferByDir<T extends { readonly file: string }>(entries: readonly T[], preferredDir: string | null): readonly T[] {
  if (preferredDir === null || entries.length <= 1) return entries;
  const prefix = preferredDir === "." ? "" : `${preferredDir}/`;
  const inDir = entries.filter(e => prefix === "" ? !e.file.includes("/") : e.file.startsWith(prefix));
  return inDir.length > 0 ? inDir : entries;
}

function pickUniqueText(entries: readonly DeclEntry[], preferredDir: string | null, what: string): string {
  const filtered = preferByDir(entries, preferredDir);
  const unique = [...new Set(filtered.map(e => e.text))];
  if (unique.length === 0) throw Error(`audit lock: could not find ${what} in package declarations`);
  if (unique.length > 1) {
    throw Error(`audit lock: ambiguous ${what} in package declarations (${unique.length} distinct texts)`);
  }
  return unique[0] ?? "";
}

function pickOwnerMembers(
    index: PackageDeclIndex,
    owner: string,
    memberName: string,
    preferredDir: string | null,
): string[] {
  const all = (index.members.get(owner) ?? []).filter(m => m.name === memberName);
  const filtered = preferByDir(all, preferredDir);
  return filtered.map(m => m.text);
}

/** Extract a class method's source text from a package's JS closure (used when
 * an `@auditedSync` owner class is internal to the bundle and not exported). */
function extractClassMethodFromJs(
    root: string,
    entryJs: string,
    owner: string,
    methodName: string,
    scratch: string,
    parser: AuditParser,
): string | null {
  const realRoot = realpathSync(root);
  const parsed = new Map<string, ts.SourceFile>();
  const moduleOf = (rel: string): ts.SourceFile => {
    const known = parsed.get(rel);
    if (known) return known;
    const copy = join(scratch, `js_${rel.replaceAll("/", "_")}`);
    const tree = parser.openText(copy, readFileSync(join(root, rel), "utf8"));
    parsed.set(rel, tree);
    return tree;
  };
  const resolveSpec = (from: string, spec: string): string | null => {
    const resolved = nodeResolve(spec, join(root, from));
    if (resolved === null) return null;
    const rel = relative(realRoot, fileURLToPath(resolved)).split(sep).join("/");
    return rel.startsWith("..") ? null : rel;
  };
  const closure = guardClosure(entryJs, p => readFileSync(join(root, p)), moduleOf, resolveSpec);
  const files = closure ? Object.keys(closure.files) : [entryJs];
  for (const rel of files) {
    const tree = moduleOf(rel);
    for (const stmt of tree.statements) {
      if (ts.isClassDeclaration(stmt) && stmt.name?.text === owner) {
        for (const m of stmt.members) {
          if (declarationMemberName(m, tree) === methodName) {
            return m.getText(tree).trim();
          }
        }
      }
    }
  }
  return null;
}

/** Generate a complete `HostFamilyAudit` lockfile from a manual overlay `.d.ts`
 * and the live installed npm package it targets. */
export async function generateHostAudit(
    overlay: HostFamilyOverlay,
    overlayPath: string,
): Promise<HostFamilyAudit> {
  const root = resolvePackageRoot(overlay.hostPackage.name, overlay.installationFrom, overlayPath);
  const inventory = packageDeclarationInventory(root);
  const { version, digest } = packageDeclarationsDigest(root, inventory);
  if (version !== overlay.hostPackage.version) {
    throw Error(`installed ${overlay.hostPackage.name} is version ${version}, overlay declares ${overlay.hostPackage.version}`);
  }

  // Construct a minimal FamilyDescription to drive the generic guard-table extractor.
  const placeholderFamily: FamilyDescription = {
    package: overlay.hostPackage,
    installation: { from: overlay.installationFrom.startsWith(".") ? resolve(dirname(overlayPath), overlay.installationFrom) : overlay.installationFrom, digest },
    marker: overlay.marker,
    root: { name: overlay.root.name, form: overlay.root.form, text: "" },
    tag: overlay.tag,
    table: [],
    corrections: [],
    omitted: [],
    footprints: [],
    stable: { excluded: [] },
    guards: {
      entryPoint: overlay.guardsEntry,
      conditions: [],
      entryModule: "",
      closure: { files: {}, edges: [] },
      helpers: [],
      guards: [],
      excluded: [],
    },
    undefinedInputs: overlay.undefinedInputs,
  };
  const guards = await guardTable(placeholderFamily);

  const scratch = runDirectory("tscert-host-audit-");
  const parser = openAuditParser(scratch);
  try {
  const index = buildDeclIndex(root, inventory, scratch, parser);
  const guardsDir = dirname(guards.entryModule);
  const syncModule = overlay.syncEntry !== null
    ? resolveEntryModule(root, overlay.hostPackage.name, overlay.syncEntry)
    : null;
  const syncDir = syncModule !== null ? dirname(syncModule) : guardsDir;

  const familyRoot = pickUniqueText(index.headers.get(overlay.root.name) ?? [], guardsDir, `@familyRoot ${overlay.root.name}`);

  const branded: Record<string, string> = {};
  for (const name of overlay.brandedTypes) {
    branded[name] = pickUniqueText(index.typeAliases.get(name) ?? [], guardsDir, `@branded ${name}`);
  }

  const omitted: Record<string, string> = {};
  for (const o of overlay.omitted) {
    const texts = pickOwnerMembers(index, o.owner, o.member, guardsDir);
    if (texts.length !== 1 || texts[0] === undefined) {
      throw Error(`audit lock: expected 1 declaration for @omit ${o.owner}.${o.member}, found ${texts.length}`);
    }
    omitted[`${o.owner}.${o.member}`] = texts[0];
  }

  const nodeMethods: Record<string, string> = {};
  for (const f of overlay.footprints) {
    const texts = pickOwnerMembers(index, f.owner, f.member, guardsDir);
    if (texts.length !== 1 || texts[0] === undefined) {
      throw Error(`audit lock: expected 1 declaration for node method ${f.owner}.${f.member}, found ${texts.length}`);
    }
    nodeMethods[`${f.owner}.${f.member}`] = texts[0];
  }

  const stableExcluded: Record<string, string> = {};
  for (const s of overlay.stableExcluded) {
    const texts = pickOwnerMembers(index, s.owner, s.member, guardsDir);
    if (texts.length !== 1 || texts[0] === undefined) {
      throw Error(`audit lock: expected 1 declaration for @stableExcluded ${s.owner}.${s.member}, found ${texts.length}`);
    }
    stableExcluded[`${s.owner}.${s.member}`] = texts[0];
  }

  const auditedShapes: Record<string, string> = {};
  for (const shape of overlay.auditedShapes) {
    for (const m of shape.members) {
      const texts = pickOwnerMembers(index, m.owner, m.member, guardsDir);
      if (texts.length !== 1 || texts[0] === undefined) {
        throw Error(`audit lock: expected 1 declaration for @auditedShape ${shape.kind}.${m.member} (@from ${m.owner}), found ${texts.length}`);
      }
      auditedShapes[`${shape.kind}.${m.member}`] = texts[0];
    }
  }

  const corrections: Record<string, string> = {};
  for (const c of overlay.corrections) {
    const texts = pickOwnerMembers(index, c.owner, c.member, guardsDir);
    if (texts.length !== 1 || texts[0] === undefined) {
      throw Error(`audit lock: expected 1 declaration for @corrections ${c.kind}.${c.member} (@from ${c.owner}), found ${texts.length}`);
    }
    corrections[`${c.kind}.${c.member}`] = texts[0];
  }

  const nodeListMembers: Record<string, string> = {};
  for (const m of overlay.hostNodeListMembers) {
    const texts = pickOwnerMembers(index, m.owner, m.name, guardsDir);
    if (texts.length !== 1 || texts[0] === undefined) {
      throw Error(`audit lock: expected 1 declaration for @nodeListMembers ${m.name} (@from ${m.owner}), found ${texts.length}`);
    }
    nodeListMembers[m.name] = texts[0];
  }

  const extractParamNames = (sig: string): string => {
    const open = sig.indexOf("(");
    const close = sig.indexOf(")", open + 1);
    if (open < 0 || close < 0) return "";
    return sig.slice(open + 1, close)
      .split(",")
      .map(p => p.trim().split(/[:?]/)[0]?.trim() ?? "")
      .filter(Boolean)
      .join(",");
  };

  const hostViews: Record<string, string | readonly string[]> = {};
  for (const view of overlay.hostViews) {
    const byName = new Map<string, (typeof view.members)[number][]>();
    for (const m of view.members) {
      const list = byName.get(m.name);
      if (list) list.push(m);
      else byName.set(m.name, [m]);
    }
    for (const [memberName, decls] of byName) {
      const texts = pickOwnerMembers(index, view.owner, memberName, syncDir);
      const key = `${view.owner}.${memberName}`;
      if (texts.length === 0) {
        throw Error(`audit lock: @hostView ${key} not found in package declarations`);
      }
      if (texts.length === 1 && decls.length === 1) {
        hostViews[key] = texts[0] ?? "";
        continue;
      }
      // Upstream is overloaded: require explicit inline signatures to pick
      // the exact trusted overload(s) unambiguously by parameter names.
      const matched: string[] = [];
      for (const d of decls) {
        if (d.signatureText === undefined) {
          throw Error(`audit lock: @hostView ${key} has ${texts.length} overloads upstream; list the trusted overload signature(s) explicitly in an inline { ... } block`);
        }
        const wantParams = extractParamNames(d.signatureText);
        const hits = texts.filter(t => extractParamNames(t) === wantParams);
        if (hits.length !== 1 || hits[0] === undefined) {
          throw Error(`audit lock: @hostView ${key}(${wantParams}) matched ${hits.length} upstream overloads (candidates: ${texts.join(" | ")})`);
        }
        matched.push(hits[0]);
      }
      hostViews[key] = matched.length === 1 ? (matched[0] ?? "") : matched;
    }
  }

  // Runtime JS extraction for `@statedGuard` and `@auditedSync`.
  const statedGuards: Record<string, { readonly text: string; readonly implementation: string }> = {};
  const auditedSyncMethods: Record<string, string> = {};
  const runtimeEntryJs = syncModule ?? guards.entryModule;
  if (overlay.statedGuards.length > 0 || overlay.auditedSyncMethods.length > 0) {
    const runtimeMod: unknown = await import(pathToFileURL(join(root, runtimeEntryJs)).href);
    if (!isRecord(runtimeMod)) throw Error(`audit lock: ${runtimeEntryJs} did not load as a module object`);

    for (const name of overlay.statedGuards) {
      const declText = pickUniqueText(index.functions.get(name) ?? [], syncDir, `@statedGuard ${name}`);
      const fn = runtimeMod[name];
      if (typeof fn !== "function") {
        throw Error(`audit lock: @statedGuard ${name} is not an exported function of ${runtimeEntryJs}`);
      }
      statedGuards[name] = { text: declText, implementation: String(fn) };
    }

    for (const m of overlay.auditedSyncMethods) {
      const exported = runtimeMod[m.owner];
      let impl: string | null = null;
      if (typeof exported === "function" && isRecord(exported.prototype)) {
        const fn = exported.prototype[m.name];
        if (typeof fn === "function") impl = String(fn);
      }
      if (impl === null) {
        impl = extractClassMethodFromJs(root, runtimeEntryJs, m.owner, m.name, scratch, parser);
      }
      if (impl === null) {
        throw Error(`audit lock: could not extract @auditedSync ${m.owner}.${m.name} from ${runtimeEntryJs}`);
      }
      auditedSyncMethods[`${m.owner}.${m.name}`] = impl;
    }
  }

  return {
    package: overlay.hostPackage,
    installation: { from: overlay.installationFrom, digest },
    guards,
    reviewed: {
      familyRoot,
      branded,
      omitted,
      nodeMethods,
      stableExcluded,
      auditedShapes,
      corrections,
      nodeListMembers,
      hostViews,
      statedGuards,
      auditedSyncMethods,
    },
  };
  } finally {
    parser.close();
  }
}

/** Canonical deterministic JSON representation of a `HostFamilyAudit`. */
export function formatHostAudit(audit: HostFamilyAudit): string {
  return `${JSON.stringify(audit, null, 2)}\n`;
}

/** Compute human-readable differences between a committed lockfile and a
 * freshly generated one so auditors see exactly what changed upstream. */
export function diffHostAudit(committed: HostFamilyAudit, fresh: HostFamilyAudit): string[] {
  const diffs: string[] = [];
  if (committed.package.name !== fresh.package.name || committed.package.version !== fresh.package.version) {
    diffs.push(`package: ${committed.package.name}@${committed.package.version} -> ${fresh.package.name}@${fresh.package.version}`);
  }
  if (committed.installation.digest !== fresh.installation.digest) {
    diffs.push(`installation.digest: ${committed.installation.digest} -> ${fresh.installation.digest}`);
  }
  const oldFiles = committed.guards.closure.files;
  const newFiles = fresh.guards.closure.files;
  for (const f of new Set([...Object.keys(oldFiles), ...Object.keys(newFiles)])) {
    if (oldFiles[f] !== newFiles[f]) diffs.push(`guards.closure.files[${f}]: ${oldFiles[f] ?? "<missing>"} -> ${newFiles[f] ?? "<removed>"}`);
  }
  const oldGuards = new Map(committed.guards.guards.map(g => [g.name, g]));
  const newGuards = new Map(fresh.guards.guards.map(g => [g.name, g]));
  for (const name of new Set([...oldGuards.keys(), ...newGuards.keys()])) {
    const a = oldGuards.get(name), b = newGuards.get(name);
    if (!a) diffs.push(`guards: added ${name}`);
    else if (!b) diffs.push(`guards: removed ${name}`);
    else if (JSON.stringify(a) !== JSON.stringify(b)) diffs.push(`guards: changed ${name}`);
  }
  if (committed.reviewed.familyRoot !== fresh.reviewed.familyRoot) {
    diffs.push(`reviewed.familyRoot changed`);
  }
  const diffRecord = (section: string, a: Readonly<Record<string, unknown>>, b: Readonly<Record<string, unknown>>): void => {
    for (const k of new Set([...Object.keys(a), ...Object.keys(b)])) {
      if (!(k in a)) diffs.push(`reviewed.${section}: added ${k}`);
      else if (!(k in b)) diffs.push(`reviewed.${section}: removed ${k}`);
      else if (JSON.stringify(a[k]) !== JSON.stringify(b[k])) diffs.push(`reviewed.${section}: changed ${k}`);
    }
  };
  diffRecord("branded", committed.reviewed.branded, fresh.reviewed.branded);
  diffRecord("omitted", committed.reviewed.omitted, fresh.reviewed.omitted);
  diffRecord("nodeMethods", committed.reviewed.nodeMethods, fresh.reviewed.nodeMethods);
  diffRecord("stableExcluded", committed.reviewed.stableExcluded, fresh.reviewed.stableExcluded);
  diffRecord("auditedShapes", committed.reviewed.auditedShapes, fresh.reviewed.auditedShapes);
  diffRecord("corrections", committed.reviewed.corrections, fresh.reviewed.corrections);
  diffRecord("nodeListMembers", committed.reviewed.nodeListMembers, fresh.reviewed.nodeListMembers);
  diffRecord("hostViews", committed.reviewed.hostViews, fresh.reviewed.hostViews);
  diffRecord("statedGuards", committed.reviewed.statedGuards, fresh.reviewed.statedGuards);
  diffRecord("auditedSyncMethods", committed.reviewed.auditedSyncMethods, fresh.reviewed.auditedSyncMethods);
  if (diffs.length === 0 && formatHostAudit(committed) !== formatHostAudit(fresh)) {
    diffs.push("formatting or metadata ordering differs");
  }
  return diffs;
}

/** Produce a concise, human-readable audit report summarizing the trust surface
 * implied by an overlay `.d.ts` and its `.audit.json` lockfile. */
export function summarizeHostAudit(overlay: HostFamilyOverlay, audit: HostFamilyAudit): string {
  const contract = combineHostFamily(overlay, audit, overlay.marker);
  const viewMemberCount = contract.hostViews.reduce((acc, v) => acc + v.members.length, 0);
  const requestCount = contract.hostViews.reduce((acc, v) => acc + v.members.filter(m => m.request).length, 0);
  const freshCount = contract.hostViews.reduce((acc, v) => acc + v.members.filter(m => m.fresh).length, 0);
  const tableCount = contract.hostViews.reduce((acc, v) => acc + v.members.filter(m => m.table).length, 0);
  const lines = [
    `Host family audit: ${contract.family.marker} (${contract.hostPackage.name}@${contract.hostPackage.version})`,
    `  installation:   ${audit.installation.from} (digest ${audit.installation.digest.slice(0, 16)}...)`,
    `  family root:    ${contract.family.root.name} (${contract.family.root.form}) · tag ${contract.family.tag.field}: ${contract.family.tag.constants.enum}`,
    `  host enums:     ${contract.hostEnums.length} (${contract.hostEnums.map(e => e.name).join(", ")})`,
    `  branded types:  ${contract.brandedTypes.length} (${contract.brandedTypes.map(b => b.name).join(", ")})`,
    `  omitted:        ${contract.family.omitted.length} (${contract.family.omitted.map(o => `${o.owner}.${o.member} [${o.why}]`).join(", ") || "none"})`,
    `  corrections:    ${contract.family.corrections.length} optionality fixes`,
    `  node methods:   ${contract.family.footprints.length} (${contract.family.footprints.map(f => `${f.owner}.${f.member} [${f.kind}]`).join(", ") || "none"})`,
    `  host views:     ${contract.hostViews.length} views, ${viewMemberCount} members (${requestCount} @request, ${freshCount} @fresh, ${tableCount} @table)`,
    `  guards:         ${audit.guards.guards.length} accepted, ${audit.guards.excluded.length} excluded, ${audit.guards.helpers.length} helpers, ${Object.keys(audit.guards.closure.files).length} closure JS files`,
    `  stated guards:  ${contract.statedGuards.length} (${contract.statedGuards.map(g => g.name).join(", ") || "none"})`,
    `  audited sync:   ${contract.auditedSyncMethods.length} (${contract.auditedSyncMethods.map(m => `${m.owner}.${m.name}`).join(", ") || "none"})`,
    `  open-read keys: ${contract.openReadKeys.size} audited, ${contract.receiverOpenReadKeys.size} receiver`,
  ];
  return `${lines.join("\n")}\n`;
}

/** Generate a starter manual overlay `.d.ts` for any installed npm library. */
export async function scaffoldOverlay(options: {
  readonly pkg: string;
  readonly from: string;
  readonly entry: string;
  readonly syncEntry?: string;
  readonly root: string;
  readonly tag: string;
  readonly marker?: string;
}): Promise<string> {
  const pkgRoot = resolvePackageRoot(options.pkg, options.from, resolve(repository, "overlay.d.ts"));
  const manifest: unknown = JSON.parse(readFileSync(join(pkgRoot, "package.json"), "utf8"));
  const version = isRecord(manifest) && typeof manifest["version"] === "string" ? manifest["version"] : "0.0.0";
  const [tagField, tagPrim, tagEnum] = options.tag.split(":");
  if (!tagField || (tagPrim !== "number" && tagPrim !== "string") || !tagEnum) {
    throw Error(`--tag must be '<field>:<number|string>:<EnumName>', got '${options.tag}'`);
  }
  const marker = options.marker ?? `${options.root}Host`;
  const importSpec = options.entry === "." ? options.pkg : `${options.pkg}${options.entry.slice(1)}`;
  const syncImportSpec = options.syncEntry
    ? (options.syncEntry === "." ? options.pkg : `${options.pkg}${options.syncEntry.slice(1)}`)
    : null;
  const lines = [
    `// Human-authored host-family overlay for \`${options.pkg}@${version}\`.`,
    `// Edit the trusted views, omissions, corrections, and method footprints below,`,
    `// then generate and verify the lockfile with:`,
    `//   node dev/host-audit.mts lock <this-file.d.ts> --write`,
    `//   node dev/host-audit.mts audit <this-file.d.ts>`,
    ``,
    `import type * as lib from "${importSpec}";`,
    ...(syncImportSpec ? [`import type * as libSync from "${syncImportSpec}";`] : []),
    ``,
    `/**`,
    ` * @hostPackage ${options.pkg}@${version}`,
    ` * @installation ${options.from}`,
    ` * @marker ${marker}`,
    ` * @tag ${tagField}:${tagPrim}:${tagEnum}`,
    ` * @tableRules literal`,
    ` * @undefinedInputs node`,
    ` * @hostTypeRoots ${options.root}`,
    ` * @guardsEntry ${options.entry}`,
    ...(options.syncEntry ? [` * @syncEntry ${options.syncEntry}`] : []),
    ` */`,
    `export {};`,
    ``,
    `/** @familyRoot inheritance */`,
    `interface ${options.root} {`,
    `  // Add @omit <allocates|assigned> members and node method footprints here.`,
    `}`,
    ``,
    `// Add @hostView Pick<lib.SomeClass, "member1" | "member2"> views,`,
    `// @corrections optionality fixes, @branded string aliases, and @statedGuard`,
    `// declarations below, then run \`node dev/host-audit.mts lock <file> --write\`.`,
    ``,
  ];
  return lines.join("\n");
}

function argValue(args: readonly string[], flag: string): string | undefined {
  const idx = args.indexOf(flag);
  return idx >= 0 ? args[idx + 1] : undefined;
}

if (import.meta.filename === resolve(process.argv[1] ?? "")) {
  const args = process.argv.slice(2);
  const defaultOverlay = join(repository, "tools", "contracts", "typescript.d.ts");
  const cmd = args[0];

  if (!cmd || cmd === "--help" || cmd === "-h") {
    process.stdout.write([
      "Usage:",
      "  node dev/host-audit.mts lock [<overlay.d.ts>] [--out <file.audit.json>] [--write | --check]",
      "  node dev/host-audit.mts audit [<overlay.d.ts>] [--lock <file.audit.json>]",
      "  node dev/host-audit.mts scaffold <pkg> --from <dir> --entry <subpath> --root <Interface> --tag <field>:<number|string>:<Enum> [--sync-entry <subpath>] [--marker <Name>] [--out <overlay.d.ts>]",
      "",
    ].join("\n"));
  } else if (cmd === "scaffold") {
    const pkg = args[1];
    const from = argValue(args, "--from");
    const entry = argValue(args, "--entry") ?? ".";
    const syncEntry = argValue(args, "--sync-entry");
    const rootName = argValue(args, "--root");
    const tag = argValue(args, "--tag");
    const marker = argValue(args, "--marker");
    const out = argValue(args, "--out");
    if (!pkg || !from || !rootName || !tag) {
      throw Error("scaffold requires <pkg> --from <dir> --root <Interface> --tag <field>:<number|string>:<Enum>");
    }
    const text = await scaffoldOverlay({
      pkg,
      from,
      entry,
      ...(syncEntry ? { syncEntry } : {}),
      root: rootName,
      tag,
      ...(marker ? { marker } : {}),
    });
    if (out) {
      writeFileSync(resolve(out), text);
      console.log(`wrote starter overlay ${out}`);
    } else {
      process.stdout.write(text);
    }
  } else if (cmd === "audit") {
    const positional = args[1] && !args[1].startsWith("-") ? resolve(args[1]) : defaultOverlay;
    const lockPath = argValue(args, "--lock") ? resolve(argValue(args, "--lock") ?? "") : defaultAuditPath(positional);
    const overlay = loadHostFamilyOverlay(positional);
    const committed = loadHostFamilyAudit(lockPath);
    const fresh = await generateHostAudit(overlay, positional);
    const diffs = diffHostAudit(committed, fresh);
    process.stdout.write(summarizeHostAudit(overlay, committed));
    if (diffs.length > 0) {
      process.stderr.write(`DRIFT DETECTED (${diffs.length}):\n${diffs.map(d => `  - ${d}`).join("\n")}\n`);
      process.exitCode = 1;
    } else {
      process.stdout.write("status: lockfile matches installed package\n");
    }
  } else if (cmd === "lock" || cmd === "--write" || cmd === "--check") {
    const rest = cmd === "lock" ? args.slice(1) : args;
    const positional = rest[0] && !rest[0].startsWith("-") ? resolve(rest[0]) : defaultOverlay;
    const outPath = argValue(rest, "--out") ? resolve(argValue(rest, "--out") ?? "") : defaultAuditPath(positional);
    const overlay = loadHostFamilyOverlay(positional);
    const fresh = await generateHostAudit(overlay, positional);
    // Validate the freshly generated lockfile combines cleanly with the overlay.
    combineHostFamily(overlay, fresh, positional);
    const text = formatHostAudit(fresh);
    if (rest.includes("--check")) {
      let currentText = "";
      try { currentText = readFileSync(outPath, "utf8"); } catch { /* missing */ }
      if (currentText !== text) {
        if (currentText.length > 0) {
          const committed = loadHostFamilyAudit(outPath);
          const diffs = diffHostAudit(committed, fresh);
          process.stderr.write(`audit lockfile differs (${diffs.length} change(s)):\n${diffs.map(d => `  - ${d}`).join("\n")}\n`);
        } else {
          process.stderr.write(`audit lockfile missing: ${outPath}\n`);
        }
        process.stderr.write(`run: node dev/host-audit.mts lock ${relative(repository, positional)} --write\n`);
        process.exitCode = 1;
      } else {
        console.log(`host audit: ${fresh.package.name}@${fresh.package.version} lockfile up to date (${fresh.guards.guards.length} guards, ${fresh.guards.excluded.length} excluded, ${Object.keys(fresh.reviewed.hostViews).length} view members)`);
      }
    } else if (rest.includes("--write")) {
      writeFileSync(outPath, text);
      console.log(`wrote ${outPath} (${fresh.guards.guards.length} guards, ${fresh.guards.excluded.length} excluded, ${Object.keys(fresh.reviewed.hostViews).length} view members)`);
    } else {
      process.stdout.write(text);
    }
  } else {
    throw Error(`unknown host-audit command '${cmd}' (expected: lock, audit, scaffold)`);
  }
}
