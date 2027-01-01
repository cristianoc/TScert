// The observed stages of the entry point (STAGE-STORE.md, "Observed stages"): the
// parse and TypeScript's diagnostics, each run in this process with a fresh
// parser and declaration compilers fresh or retained (STAGE-STORE.md,
// "Retained declaration sessions"), their values stored as text and decoded
// field by field.
// ../tools/fragment-parse.mts is the trusted parser and syntactic gate: without it no source becomes the Fragment Lean reads.
import { close as closeParser, lowerModuleText, lowerModuleTextWithContracts, parseFragment, selectionMarker,
  type ImportedModule, type LoweredModule, type ModuleRequest, type ModuleText } from "../tools/fragment-parse.mts";
import type { TagValue } from "../tools/host-families.mts";
import { clientErrors, type SeenDiagnostic } from "../tools/declaration-graph.mts";
import { inDeclarationAttempt } from "../tools/declaration-session.mts";
import { classificationOf, readClassification, type UnsupportedClassification } from "../tools/refusal-classification.mts";
import { messageOf, passToolFailure } from "../tools/thrown.mts";
import { activeFamilies } from "../tools/family-activation.mts";
import { compilerImplementation } from "../tools/compiler-channel.mts";
import type { ActiveContracts, CheckedFilePin, CheckedPackagePin, ContractProvenance } from "../tools/user-contracts.mts";
import type { InProcessCall } from "./in-process-execution.mts";
import { invokeNested } from "./stages.mts";

/** The parse stage of the snapshot `file` of the source `bytes`, read in the
 * project `tsconfigPath` (or its own) with imports resolved as `resolution`'s,
 * under the active family descriptions: an observed stage. Each imported
 * module is lowered by a stage of its own (`moduleCall`), nested in the
 * parse. */
export function parseCall(bytes: Buffer, file: string, tsconfigPath: string | undefined, resolution: string,
    omitted: readonly string[] = [], selection?: ReadonlyMap<string, readonly TagValue[]>,
    adopted: readonly string[] = []): InProcessCall<Parsed> {
  return {
    stage: "parse",
    inputs: [{ role: "source", bytes }, { role: "file", bytes: file }, { role: "resolution", bytes: resolution },
      { role: "project", bytes: tsconfigPath ?? "" }, { role: "families", bytes: JSON.stringify(activeFamilies()) },
      { role: "omitted", bytes: JSON.stringify([...omitted].sort()) },
      ...(adopted.length > 0 ? [{ role: "adopted", bytes: JSON.stringify([...adopted].sort()) }] : []),
      ...(selection ? [{ role: "selection", bytes: "given" }] : [])],
    run: () => inDeclarationAttempt(() => parseStage(file, tsconfigPath, resolution, omitted, selection, adopted)),
    codec: parsedCodec,
    observed: selection ? { compiler: compilerImplementation, inputs: (name) => {
      const marker = selectionMarker(name);
      return marker === null ? null : JSON.stringify(selection.get(marker) ?? null) ?? null;
    } } : { compiler: compilerImplementation },
  };
}

/** The TypeScript diagnostics stage: the errors TypeScript reports for
 * `file` in its project, an observed stage. The active family descriptions
 * are an input: a retained session is compatible with them alone. */
export function diagnosticsCall(file: string, tsconfigPath: string | undefined): InProcessCall<SeenDiagnostic[]> {
  return {
    stage: "diagnostics",
    inputs: [{ role: "file", bytes: file }, { role: "project", bytes: tsconfigPath ?? "" },
      { role: "families", bytes: JSON.stringify(activeFamilies()) }],
    run: () => inDeclarationAttempt(() => diagnosticsStage(file, tsconfigPath)),
    codec: diagnosticsCodec,
    observed: { compiler: compilerImplementation },
  };
}

/** The module stage (STAGE-STORE.md, "Shared work"): an imported module's
 * lowering as a run of that module alone lowers it (`lowerModule`), under
 * the run's tag selection of each host family and the active family
 * descriptions: an observed stage, nested in the parse that reaches it. */
export function moduleCall(request: ModuleRequest): InProcessCall<LoweredModule<ModuleText>> {
  const adopted = request.adopted ?? [];
  return {
    stage: "module",
    inputs: [{ role: "module", bytes: request.absolute }, { role: "location", bytes: request.location },
      { role: "project", bytes: request.tsconfigPath ?? "" }, { role: "families", bytes: JSON.stringify(activeFamilies()) },
      ...(adopted.length > 0 ? [{ role: "adopted", bytes: JSON.stringify([...adopted].sort()) }] : []),
      // Whether the run gives a selection; its contents are read by family.
      { role: "selection", bytes: request.selection ? "given" : "" }],
    run: () => inDeclarationAttempt(() => lowerModuleText(request)),
    codec: moduleCodec,
    // Its reads of the run's selection, by family (`selectionRead`).
    observed: { compiler: compilerImplementation, inputs: (name) => {
      const marker = selectionMarker(name);
      return marker === null ? null : JSON.stringify(request.selection?.get(marker) ?? null) ?? null;
    } },
  };
}

/** A parse's value: its Fragment as text, or its refusal, the TypeScript
 * errors its gate read, and provenance for any user-adopted contracts applied. */
export type Parsed = {
  code: number;
  out: string;
  detail: string;
  seen: SeenDiagnostic[];
  classification?: UnsupportedClassification;
  provenance?: ContractProvenance[];
};

function dedupProvenance(list: readonly ContractProvenance[]): ContractProvenance[] {
  const out: ContractProvenance[] = [];
  const seen = new Set<string>();
  for (const item of list) {
    const key = JSON.stringify(item);
    if (!seen.has(key)) {
      seen.add(key);
      out.push(item);
    }
  }
  return out;
}

/** The parser run on `file`, read in the project `tsconfigPath` (or its own)
 * with imports resolved as `resolution`'s, by a compiler opened for it and
 * released after it, each imported module lowered by its stage, the
 * `omitted` functions read at their declared signatures. */
function parseStage(file: string, tsconfigPath: string | undefined, resolution: string,
    omitted: readonly string[], selection?: ReadonlyMap<string, readonly TagValue[]>,
    adopted: readonly string[] = []): Parsed {
  return runParseStage(file, tsconfigPath, resolution, omitted, selection, adopted,
    (request) => invokeNested(moduleCall(request)).value, undefined);
}

/** Direct, uncached parse run with a programmatic `ActiveContracts` override
 * (used only by movable-contract tests; bypasses the stage store completely so
 * no synthetic contract override is ever published or replayed). */
export function parseStageDirect(file: string, tsconfigPath: string | undefined, resolution: string,
    omitted: readonly string[], selection: ReadonlyMap<string, readonly TagValue[]> | undefined,
    adopted: readonly string[], activeContracts: ActiveContracts): Parsed {
  return inDeclarationAttempt(() =>
    runParseStage(file, tsconfigPath, resolution, omitted, selection, adopted,
      (request) => lowerModuleTextWithContracts(request, activeContracts), activeContracts));
}

function runParseStage(file: string, tsconfigPath: string | undefined, resolution: string,
    omitted: readonly string[], selection: ReadonlyMap<string, readonly TagValue[]> | undefined,
    adopted: readonly string[],
    lower: (request: ModuleRequest) => LoweredModule<ModuleText>,
    activeContracts: ActiveContracts | undefined): Parsed {
  const seen: SeenDiagnostic[] = [];
  const provenanceRaw: ContractProvenance[] = [];
  closeParser();
  try {
    const out = parseFragment(file, tsconfigPath, resolution, (d) => seen.push(d),
      lower, new Set(omitted), selection, adopted, (p) => provenanceRaw.push(p), activeContracts);
    const provenance = dedupProvenance(provenanceRaw);
    return { code: 0, out, detail: "", seen, ...(provenance.length > 0 ? { provenance } : {}) };
  } catch (error) {
    // A tool failure is no result: the stage fails, and nothing is stored.
    passToolFailure(error);
    if (messageOf(error).startsWith("tool failure:")) throw error;
    const detail = messageOf(error);
    const classification = detail.startsWith("gate:") ? classificationOf(error) : undefined;
    return { code: 1, out: "", detail, seen, ...(classification ? { classification } : {}) };
  } finally {
    closeParser();
  }
}

/** The errors TypeScript reports for `file` in its project; none where its
 * project does not load. */
function diagnosticsStage(file: string, tsconfigPath: string | undefined): SeenDiagnostic[] {
  try {
    return clientErrors(file, tsconfigPath);
  } catch (error) {
    passToolFailure(error);
    return [];
  }
}

/** A JSON value's field. */
const field = (value: unknown, key: string): unknown =>
  typeof value === "object" && value !== null && Object.hasOwn(value, key) ? Object.getOwnPropertyDescriptor(value, key)?.value
    : undefined;
const exactly = (value: unknown, keys: readonly string[]): boolean =>
  typeof value === "object" && value !== null && !Array.isArray(value) &&
  Object.keys(value).sort().join() === [...keys].sort().join();
const position = (value: unknown): { line: number; character: number } | null => {
  const line = field(value, "line"), character = field(value, "character");
  return exactly(value, ["line", "character"]) && typeof line === "number" && typeof character === "number"
    ? { line, character } : null;
};
/** A stored diagnostic, field by field. */
function readSeen(value: unknown): SeenDiagnostic {
  const file = field(value, "file"), client = field(value, "client"), pos = field(value, "pos"), text = field(value, "text");
  const start = position(field(value, "start")), end = position(field(value, "end"));
  if (!exactly(value, ["file", "client", "pos", "start", "end", "text"]) || typeof file !== "string" ||
      typeof client !== "boolean" || !Array.isArray(pos) || pos.length !== 2 || typeof pos[0] !== "number" ||
      typeof pos[1] !== "number" || !start || !end || typeof text !== "string")
    throw Error("a stored diagnostic is malformed");
  return { file, client, pos: [pos[0], pos[1]], start, end, text };
}
const readSeenList = (value: unknown): SeenDiagnostic[] => {
  if (!Array.isArray(value)) throw Error("stored diagnostics are no list");
  return value.map(readSeen);
};

function readStringArray(value: unknown, what: string): string[] {
  if (!Array.isArray(value) || value.some((v) => typeof v !== "string")) throw Error(`${what} is malformed`);
  return value.map((v) => String(v));
}

function readPackagePin(value: unknown): CheckedPackagePin | null {
  if (value === null) return null;
  const name = field(value, "name"), version = field(value, "version"), status = field(value, "status");
  if (!exactly(value, ["name", "version", "status"]) || typeof name !== "string" || typeof version !== "string" || status !== "matched")
    throw Error("a stored contract package pin is malformed");
  return { name, version, status };
}

function readFilePin(value: unknown): CheckedFilePin {
  const path = field(value, "path"), sha256 = field(value, "sha256"), status = field(value, "status");
  if (!exactly(value, ["path", "sha256", "status"]) || typeof path !== "string" || typeof sha256 !== "string" || status !== "matched")
    throw Error("a stored contract file pin is malformed");
  return { path, sha256, status };
}

function readProvenanceTarget(value: unknown): ContractProvenance["target"] {
  if (typeof value !== "object" || value === null || Array.isArray(value))
    throw Error("a stored contract provenance target is malformed");
  const allowed = new Set(["specifier", "imported", "local", "declModule", "declName", "memberKey"]);
  for (const k of Object.keys(value)) {
    if (!allowed.has(k)) throw Error(`a stored contract provenance target has unknown field ${k}`);
  }
  const optStr = (k: string): string | undefined => {
    const v = field(value, k);
    if (v === undefined) return undefined;
    if (typeof v !== "string") throw Error(`stored contract provenance target.${k} is malformed`);
    return v;
  };
  const specifier = optStr("specifier"), imported = optStr("imported"), local = optStr("local");
  const declModule = optStr("declModule"), declName = optStr("declName"), memberKey = optStr("memberKey");
  return {
    ...(specifier === undefined ? {} : { specifier }),
    ...(imported === undefined ? {} : { imported }),
    ...(local === undefined ? {} : { local }),
    ...(declModule === undefined ? {} : { declModule }),
    ...(declName === undefined ? {} : { declName }),
    ...(memberKey === undefined ? {} : { memberKey }),
  };
}

function readProvenance(value: unknown): ContractProvenance {
  const kind = field(value, "kind"), target = field(value, "target"), file = field(value, "file");
  const line = field(value, "line"), spec = field(value, "spec"), reviewed = field(value, "reviewed");
  const packagePin = field(value, "packagePin"), filePins = field(value, "filePins");
  const tests = field(value, "tests"), overrides = field(value, "overrides");
  const keys = ["kind", "target", "file", "line", "spec", "reviewed", "packagePin", "filePins", "tests", "overrides"];
  if (!exactly(value, keys) ||
      (kind !== "ambient" && kind !== "module" && kind !== "global" && kind !== "prototype" && kind !== "interface" && kind !== "type") ||
      typeof file !== "string" || typeof line !== "number" || typeof spec !== "string" ||
      !Array.isArray(filePins) || !(overrides === null || typeof overrides === "string"))
    throw Error("a stored contract provenance record is malformed");
  return {
    kind,
    target: readProvenanceTarget(target),
    file,
    line,
    spec,
    reviewed: readStringArray(reviewed, "stored contract provenance reviewed"),
    packagePin: readPackagePin(packagePin),
    filePins: filePins.map(readFilePin),
    tests: readStringArray(tests, "stored contract provenance tests"),
    overrides,
  };
}

function readProvenanceList(value: unknown): ContractProvenance[] {
  if (!Array.isArray(value)) throw Error("stored contract provenance is no list");
  return value.map(readProvenance);
}

/** An imported module of a stored module value, field by field. */
function readImported(value: unknown): ImportedModule {
  const absolute = field(value, "absolute"), location = field(value, "location");
  if (!exactly(value, ["absolute", "location"]) || typeof absolute !== "string" || typeof location !== "string")
    throw Error("a stored imported module is malformed");
  return { absolute, location };
}
/** The module stage's value as stored, and back: the gate's refusal, or the
 * module's entry as text with its well-formedness and its imports. */
export const moduleCodec: { encode: (value: LoweredModule<ModuleText>) => Buffer; decode: (bytes: Buffer) => LoweredModule<ModuleText> } = {
  encode: (value: LoweredModule<ModuleText>): Buffer => Buffer.from(JSON.stringify(value), "utf8"),
  decode: (bytes: Buffer): LoweredModule<ModuleText> => {
    const value: unknown = JSON.parse(bytes.toString("utf8"));
    const refused = field(value, "refused");
    if (exactly(value, ["refused"]) && typeof refused === "string") return { refused };
    const module = field(value, "module"), imported = field(value, "imported"), provenance = field(value, "provenance");
    const text = field(module, "text"), illFormed = field(module, "illFormed");
    const keys = provenance === undefined ? ["module", "imported"] : ["module", "imported", "provenance"];
    if (!exactly(value, keys) || !exactly(module, ["text", "illFormed"]) || typeof text !== "string" ||
        !(illFormed === null || typeof illFormed === "string") || !Array.isArray(imported))
      throw Error("a stored module is malformed");
    return {
      module: { text, illFormed },
      imported: imported.map(readImported),
      ...(provenance === undefined ? {} : { provenance: readProvenanceList(provenance) }),
    };
  },
};

/** The parse's value as stored, and back. */
export const parsedCodec: { encode: (value: Parsed) => Buffer; decode: (bytes: Buffer) => Parsed } = {
  encode: (value: Parsed): Buffer => Buffer.from(JSON.stringify(value), "utf8"),
  decode: (bytes: Buffer): Parsed => {
    const value: unknown = JSON.parse(bytes.toString("utf8"));
    const code = field(value, "code"), out = field(value, "out"), detail = field(value, "detail");
    const classification = field(value, "classification"), provenance = field(value, "provenance");
    const keys = ["code", "out", "detail", "seen",
      ...(classification === undefined ? [] : ["classification"]),
      ...(provenance === undefined ? [] : ["provenance"])];
    if (!exactly(value, keys) || typeof code !== "number" || typeof out !== "string" ||
        typeof detail !== "string" || (code === 0 && classification !== undefined))
      throw Error("a stored parse is malformed");
    return {
      code,
      out,
      detail,
      seen: readSeenList(field(value, "seen")),
      ...(classification === undefined ? {} : { classification: readClassification(classification) }),
      ...(provenance === undefined ? {} : { provenance: readProvenanceList(provenance) }),
    };
  },
};
/** The diagnostics' value as stored, and back. */
export const diagnosticsCodec: { encode: (value: SeenDiagnostic[]) => Buffer; decode: (bytes: Buffer) => SeenDiagnostic[] } = {
  encode: (value: SeenDiagnostic[]): Buffer => Buffer.from(JSON.stringify(value), "utf8"),
  decode: (bytes: Buffer): SeenDiagnostic[] => readSeenList(JSON.parse(bytes.toString("utf8"))),
};
