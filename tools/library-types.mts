/** Node's and the standard library's stated types, loaded from the declarative
 * `.d.ts` contract file `tools/contracts/types.d.ts` (SOURCE-CONTRACTS.md,
 * "Stated library types").
 *
 * Each reviewed type pins its upstream declaration headings via `@reviewed`
 * and states the members, host markers, byte-view formats, host accessors, and
 * trust fields the host meets. */
import { join } from "node:path";
import type { ExactElementWrite, TypeDefinition, TypeTerm } from "./declaration-types.mts";
import { checkStatedTrust, type BuiltinTrust, type ContractMeta } from "./builtin-trust.mts";
import { collectDefinitions, loadTypeContracts } from "./foreign-contracts.mts";
import { moduleLocation } from "./url-strings.mts";

export type TypeEntry = {
  /** The type's name, as a client writes it: `Buffer`. */
  name: string;
  /** Every declaration part TypeScript binds the name to as a type, merged
   * ones included: where it comes from (`library`, `@types/node`), and its
   * heading with white space collapsed, exactly as reviewed. */
  parts: { origin: string; heading: string }[];
  /** The type the host's values of the name meet. */
  definition: TypeDefinition;
  /** A view of bytes: an element read at a number and a read of `length` of
   * a value TypeScript types at the name are `%ByteAt%` and `%ByteLength%`. */
  view?: "bytes";
  /** The type arguments TypeScript must give the name, where its
   * declaration takes any, when it types a value from its context. */
  arguments?: TypeTerm[];
  /** Source file, line, pin, and audit metadata parsed from the `.d.ts` contract. */
  meta?: ContractMeta;
};

const at: [number, number] = [0, 0];
const typesFile = join(moduleLocation(import.meta.dirname), "contracts", "types.d.ts");
const loaded = loadTypeContracts(typesFile);

function requireDef(name: string): TypeDefinition {
  const def = loaded.definitions.get(name);
  if (def === undefined) throw Error(`${typesFile}: missing stated type ${name}`);
  return def;
}

function refOf(def: TypeDefinition): TypeTerm {
  return {
    k: "reference",
    args: [],
    span: at,
    reference: { name: def.declaration.name, span: at, arguments: [], target: def.declaration },
  };
}

/** All stated type definitions indexed by name, for cross-contract resolution. */
export const typeRegistry: ReadonlyMap<string, TypeDefinition> = loaded.definitions;
/** Implicit companion definitions (`@also`, e.g. `Segments` → `SegmentData`). */
export const typeCompanions: ReadonlyMap<string, readonly string[]> = loaded.companions;

const bytesDefinition = requireDef("Uint8Array");
const uint16Definition = requireDef("Uint16Array");
const int32Definition = requireDef("Int32Array");
const float64Definition = requireDef("Float64Array");
export const bufferDefinition: TypeDefinition = requireDef("Buffer");
const arrayBufferDefinition = requireDef("ArrayBuffer");
const privateArrayBufferDefinition = requireDef("PrivateArrayBuffer");
const dataViewDefinition = requireDef("DataView");
const privateDataViewDefinition = requireDef("PrivateDataView");
const bigIntStatsDefinition = requireDef("BigIntStats");
const direntDefinition = requireDef("Dirent");
export const textDecoderDefinition: TypeDefinition = requireDef("TextDecoder");
const urlDefinition = requireDef("URL");
const segmentDataDefinition = requireDef("SegmentData");
export const segmentsDefinition: TypeDefinition = requireDef("Segments");
export const segmenterDefinition: TypeDefinition = requireDef("Segmenter");
const dateTimeFormatDefinition = requireDef("DateTimeFormat");
const textMetricsDefinition = requireDef("TextMetrics");
const canvasContextDefinition = requireDef("CanvasRenderingContext2D");
const canvasDefinition = requireDef("OffscreenCanvas");
const elementDefinition = requireDef("Element");
const inlineStyleDefinition = requireDef("InlineStyle");
const htmlElementDefinition = requireDef("HTMLElement");
const computedStyleDefinition = requireDef("CSSStyleDeclaration");
const documentDefinition = requireDef("Document");
const navigatorDefinition = requireDef("Navigator");

export const bytes: TypeTerm = refOf(bytesDefinition);
export const uint16: TypeTerm = refOf(uint16Definition);
export const int32: TypeTerm = refOf(int32Definition);
export const float64: TypeTerm = refOf(float64Definition);
export const views: TypeTerm = { k: "union", parts: [bytes, uint16, int32, float64], span: at };
export const viewDefinitions: readonly TypeDefinition[] = [bytesDefinition, uint16Definition, int32Definition, float64Definition];
export const viewKinds: readonly { name: string; type: TypeTerm; range: [number, number] | null; write: ExactElementWrite }[] = [
  { name: "Uint8Array", type: bytes, range: [0, 255], write: "exactUint8" },
  { name: "Uint16Array", type: uint16, range: [0, 65535], write: "exactUint16" },
  { name: "Int32Array", type: int32, range: [-2147483648, 2147483647], write: "exactInt32" },
  { name: "Float64Array", type: float64, range: null, write: "exactFloat64" },
];

export const buffer: TypeTerm = refOf(bufferDefinition);
export const arrayBuffer: TypeTerm = refOf(arrayBufferDefinition);
export const privateArrayBuffer: TypeTerm = refOf(privateArrayBufferDefinition);
export const dataView: TypeTerm = refOf(dataViewDefinition);
export const privateDataView: TypeTerm = refOf(privateDataViewDefinition);
export const bigIntStats: TypeTerm = refOf(bigIntStatsDefinition);
export const dirent: TypeTerm = refOf(direntDefinition);
export const textDecoder: TypeTerm = refOf(textDecoderDefinition);
export const url: TypeTerm = refOf(urlDefinition);
export const segmentData: TypeTerm = refOf(segmentDataDefinition);
export const segments: TypeTerm = refOf(segmentsDefinition);
export const segmenter: TypeTerm = refOf(segmenterDefinition);
export const dateTimeFormat: TypeTerm = refOf(dateTimeFormatDefinition);
export const textMetrics: TypeTerm = refOf(textMetricsDefinition);
export const canvasContext: TypeTerm = refOf(canvasContextDefinition);
export const canvas: TypeTerm = refOf(canvasDefinition);
export const element: TypeTerm = refOf(elementDefinition);
export const inlineStyle: TypeTerm = refOf(inlineStyleDefinition);
export const htmlElement: TypeTerm = refOf(htmlElementDefinition);
export const computedStyle: TypeTerm = refOf(computedStyleDefinition);
export const documentType: TypeTerm = refOf(documentDefinition);
export const navigatorType: TypeTerm = refOf(navigatorDefinition);

export const urlMarker = "node:url";
export const segmentsMarker = "intl:segments";
export const segmenterMarker = "intl:segmenter";
export const textMetricsMarker = "dom:text-metrics";
export const canvasContextMarker = "dom:canvas-2d";
export const canvasMarker = "dom:canvas";
export const elementMarker = "dom:element";
export const computedStyleMarker = "dom:computed-style";
export const documentMarker = "dom:document";
export const navigatorMarker = "dom:navigator";

/** DataView method and property names read directly from the stated `DataView`
 * definition in `tools/contracts/types.d.ts`. */
export const dataViewMethodNames: readonly string[] = dataViewDefinition.expression?.k === "object"
  ? dataViewDefinition.expression.fields
      .filter(f => typeof f.name === "string" && f.type.k === "function")
      .map(f => typeof f.name === "string" ? f.name : "")
  : [];
export const dataViewPropertyNames: readonly string[] = ["byteLength", "byteOffset"];

/** Host getters and setters declared on `CanvasRenderingContext2D`,
 * `InlineStyle`, and `Element` in `tools/contracts/types.d.ts`. */
export const canvasGetters: readonly { member: string; type: TypeTerm; intrinsic: string; trust: BuiltinTrust }[] =
  loaded.hostGetters.filter(g => g.owner === "CanvasRenderingContext2D")
    .map(g => ({ member: g.member, type: g.type, intrinsic: g.intrinsic, trust: g.trust }));
export const canvasSetters: readonly { member: string; value: TypeTerm; intrinsic: string; trust: BuiltinTrust }[] =
  loaded.hostSetters.filter(s => s.owner === "CanvasRenderingContext2D")
    .map(s => ({ member: s.member, value: s.value, intrinsic: s.intrinsic, trust: s.trust }));
export const domSetters: readonly { member: string; value: TypeTerm; receiver: TypeTerm; intrinsic: string; trust: BuiltinTrust }[] =
  loaded.hostSetters.filter(s => s.owner !== "CanvasRenderingContext2D")
    .map(s => ({ member: s.member, value: s.value, receiver: s.receiver, intrinsic: s.intrinsic, trust: s.trust }));

export const definitions: {
  bytes: TypeDefinition; buffer: TypeDefinition; arrayBuffer: TypeDefinition;
  privateArrayBuffer: TypeDefinition; dataView: TypeDefinition; privateDataView: TypeDefinition;
  bigIntStats: TypeDefinition; dirent: TypeDefinition; textDecoder: TypeDefinition; url: TypeDefinition;
  segmenter: TypeDefinition; segments: TypeDefinition; textMetrics: TypeDefinition;
  canvasContext: TypeDefinition; canvas: TypeDefinition; element: TypeDefinition;
  document: TypeDefinition; navigator: TypeDefinition; computedStyle: TypeDefinition;
  inlineStyle: TypeDefinition; htmlElement: TypeDefinition; dateTimeFormat: TypeDefinition;
} = {
  bytes: bytesDefinition, buffer: bufferDefinition, arrayBuffer: arrayBufferDefinition,
  privateArrayBuffer: privateArrayBufferDefinition, dataView: dataViewDefinition,
  privateDataView: privateDataViewDefinition, bigIntStats: bigIntStatsDefinition,
  dirent: direntDefinition, textDecoder: textDecoderDefinition, url: urlDefinition,
  segmenter: segmenterDefinition, segments: segmentsDefinition, textMetrics: textMetricsDefinition,
  canvasContext: canvasContextDefinition, canvas: canvasDefinition, element: elementDefinition,
  document: documentDefinition, navigator: navigatorDefinition, computedStyle: computedStyleDefinition,
  inlineStyle: inlineStyleDefinition, htmlElement: htmlElementDefinition,
  dateTimeFormat: dateTimeFormatDefinition,
};

/** The stated definitions referenced (directly or via `@also`) by `definition`. */
export function namedDefinitions(definition: TypeDefinition): TypeDefinition[] {
  const direct = collectDefinitions([refOf(definition)], loaded.definitions, loaded.companions);
  return direct.filter(d => d !== definition);
}

/** The stated types' trust fields (`builtin-trust.mts`), loaded from
 * `tools/contracts/types.d.ts` and checked at load time (`checkStatedTrust`). */
export const typeMemberTrust: ReadonlyMap<string, BuiltinTrust> = loaded.typeMemberTrust;

/** Every definition stated in `tools/contracts/types.d.ts`. */
export const statedDefinitions: readonly TypeDefinition[] = [...loaded.definitions.values()];
const typesTrust: void = checkStatedTrust(statedDefinitions, typeMemberTrust);

/** Every reviewed library type entry loaded from `tools/contracts/types.d.ts`. */
export const typesSpec: readonly TypeEntry[] = loaded.types;

/** Whether a type term names a view of bytes: a reference to a `@view`
 * definition in `tools/contracts/types.d.ts`, or a non-empty union of such. */
export function namesView(t: TypeTerm): Effects<{ values: "any"; spines: "grow" }, boolean> {
  if (t.k === "union") return t.parts.length > 0 && t.parts.every(namesView);
  if (t.k !== "reference") return false;
  const target = t.reference.target;
  for (const e of typesSpec) {
    if (e.view === "bytes" &&
      e.definition.declaration.module === target.module && e.definition.declaration.name === target.name)
      return true;
  }
  return false;
}

/** The entry stating `name`, where every part TypeScript binds it to as a
 * type is one of the entry's, exactly as reviewed; null where no entry names
 * it or none of the parts is one it reviews. */
export function typeEntry(
  name: string,
  parts: readonly { origin: string; heading: string }[],
  spec: readonly TypeEntry[] = typesSpec,
): TypeEntry | null {
  const entry = spec.find(e => e.name === name);
  const reviewed = (p: { origin: string; heading: string }): boolean =>
    !!entry?.parts.some(r => r.origin === p.origin && r.heading === p.heading);
  if (!entry || !parts.some(reviewed)) return null;
  const unreviewed = parts.find(p => !reviewed(p));
  if (unreviewed)
    throw Error(`${name} is stated by the library-types spec, which does not review its declaration ${unreviewed.heading} (${unreviewed.origin})`);
  return entry;
}
