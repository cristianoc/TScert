/** Declarative `.d.ts` foreign contract loader (SOURCE-CONTRACTS.md,
 * "Declarative foreign contracts", "Prototype contracts", "Library globals",
 * "Library modules", "Stated library types").
 *
 * Reads standard `.d.ts` files in `tools/contracts/` (checked by
 * `tools/contracts/tsconfig.json` against `tools/resolvable.d.ts` and
 * `tools/contracts/helpers.d.ts`) containing `interface`, `type`, `declare
 * namespace`, `declare const`, `declare function`, and `declare module`
 * declarations annotated with TScert's type wrappers (`Effects<P, T>`,
 * `AtMost<P>`, `Fresh<T>`, `FreshRegion<T>`, `FreshObject<T>`,
 * `FreshBuffer<T>`, `Dense<T>`, `Sparse<T>`, `SafeInt`, `NonHost`,
 * `NonHostObject`, `Guards<i, T>`, `Asserts<i, T>`) and JSDoc tags.
 *
 * Uses TypeScript 7's official lexical scanner (`typescript/unstable/ast/scanner`)
 * synchronously so loading static contract files never spawns a `tsgo` process
 * or perturbs compiler telemetry, while delegating clause elaboration to
 * `nativeBounds` (`tools/named-record.mts`), effect attachment to
 * `withConditions` / `footprintEffect` / `frameEffect` (`tools/type-graph.mts`),
 * and trust checks to `checkTrust` (`tools/builtin-trust.mts`). */
import { SyntaxKind } from "typescript/unstable/ast";
import { createScanner, type Scanner } from "typescript/unstable/ast/scanner";
import { readBytes } from "./files.mts";
import type {
  CallEffect, CallPromise, ClosedFootprint, DeclarationIdentity, ElementKind, ElementWrite,
  Frame, IndexFact, LinearTerm, SourceTypeParameter, TypeDefinition, TypeTerm,
} from "./declaration-types.mts";
import {
  closedFootprints, effect as makeEffect, emptyEffect, emptyFootprint, footprintEffect, frameEffect, ordinaryEffect,
  receiverExtendFrame, topFootprint, viewBufferWriteFrame, viewWriteFrame, withConditions,
  type ArrayPresence, type EffectOptions, type ViewFormat,
} from "./type-graph.mts";
import {
  elaborateRequires, ensuresTags, requiresTags, type ClauseParameter, type PathType,
} from "./bound-annotations.mts";
import { checkTrust, signatureEffects, throwBound, type BuiltinTrust, type ContractMeta, type FilePin, type PackagePin } from "./builtin-trust.mts";
import type { HostClass } from "./host-operations.mts";
import type { PrimitiveKind, SpecEntry } from "./array-prototype.mts";
import type { GlobalEntry, Stated } from "./library-globals.mts";
import type { ModuleEntry } from "./library-modules.mts";
import type { TypeEntry } from "./library-types.mts";
import type {
  AuditedShape, FamilyCorrection, FamilyDescription, FamilyRule, FootprintMember,
  GuardEntry, GuardTable, GuardUndefined, OmittedMember, StableExclusion,
} from "./host-families.mts";
import type { GuardClosure } from "./guard-closure.mts";

type AtomName = Extract<TypeTerm, { k: "atom" }>["name"];
type Field = Extract<TypeTerm, { k: "object" }>["fields"][number];
type FunctionTerm = Extract<TypeTerm, { k: "function" }>;
type FrameEntry = Frame[number];
type Change = "keep" | "init" | "scalar" | "extend" | "grow" | "any";
type ResultAs = NonNullable<SpecEntry["resultAs"]>;
type SpineChange = ClosedFootprint["spine"];

const spanZero: [number, number] = [0, 0];
const transparentHost = (why: string): HostClass => ({ k: "transparent", why });
const obligatedHost = (operands: string, why: string): HostClass => ({ k: "obligated", operands, why });
const contractHost: HostClass = transparentHost("its contract holds of any value of its parameter types");
const atom = (name: AtomName): TypeTerm => ({ k: "atom", name, span: spanZero });
const optionalTerm = (type: TypeTerm): TypeTerm =>
  type.k === "atom" && type.name === "undefined" ? type
  : type.k === "union" && type.parts.some(p => p.k === "atom" && p.name === "undefined") ? type
  : type.k === "union" ? { k: "union", parts: [...type.parts, atom("undefined")], span: spanZero }
  : { k: "union", parts: [type, atom("undefined")], span: spanZero };

const changeOrder: Readonly<Record<Change, number>> = {
  keep: 0, init: 1, scalar: 2, extend: 3, grow: 4, any: 5,
};
const spineOrder: Readonly<Record<SpineChange, number>> = { keep: 0, extend: 1, grow: 2, any: 3 };

const parseChange = (text: string): Change | null =>
  text === "keep" || text === "init" || text === "scalar" || text === "extend" || text === "grow" || text === "any" ? text : null;
const onValue = (c: Change): ClosedFootprint["value"] => c === "extend" || c === "grow" ? "scalar" : c;
const onSpine = (c: Change): SpineChange => c === "init" || c === "scalar" ? "keep" : c;

const knownTags = new Set([
  // Trust metadata
  "spec", "onThrow", "stores", "callsArgs", "passesOwnAllocations",
  // Upstream pinning, adoption, and declaration metadata
  "reviewed", "origin", "package", "pin", "override", "tests",
  "from", "drop", "unbound", "binders", "bound", "typeArgs",
  "value", "constructs", "construct", "constant",
  // Nominal / stated type / host / intrinsic metadata
  "nominal", "typeModule", "symbolMark", "absentHook", "requiredBy",
  "view", "hostTag", "prototype", "intrinsic", "also",
  "lowering", "host", "globalName", "memberName",
  // Open-read key allowlist metadata
  "openRead", "openReadReceiver",
  // Bounds
  "requires", "ensures", "viewLengthPre", "seedViewSpine",
  // Explicit internal effect options
  "preservesPublic", "preservesPublicHeap", "publicResult", "noPrivLeak",
  "shallowCopy", "receiverGrows", "returnsReceiver", "elementWrite",
  "elements", "requiresElements", "minSpine", "resultElementsFrom",
]);

/** Language-level tags that stay with the verifier and are refused in user-adopted contracts. */
const languageLevelTagNames: readonly string[] = [
  "lowering", "intrinsic", "absentHook", "requiredBy", "symbolMark",
  "openRead", "openReadReceiver", "view", "hostTag", "prototype",
  "nominal", "typeModule",
];
const languageLevelTagSet: ReadonlySet<string> = new Set(languageLevelTagNames);

/** Library placeholder module names rewritten when a GlobalEntry or Intrinsic
 * resolves standard library / collection view / Promise references. */
const libPlaceholderModule = "tscert/$lib";
const viewPlaceholderModule = "tscert/$view";
const iteratorPlaceholderModule = "tscert/$iterator";
const promisePlaceholderModule = "tscert/$promise";

const libraryTypeNames = new Set([
  "Set", "Map", "WeakMap", "ReadonlySet", "ReadonlyMap", "Date", "RegExp",
  "Iterator", "IterableIterator",
]);

type ParsedJsDoc = {
  readonly tags: Map<string, string[]>;
  readonly requires: string[];
  readonly ensures: string[];
};

/** Parse all `@tag` entries from the last JSDoc comment in `trivia`, refusing
 * any unrecognised tag so typos (`@ensure`, `@require`) fail at load time. When
 * `userScope` is true, language-level tags are rejected immediately on every
 * declaration, member, overload, and type alias. */
function parseJsDoc(trivia: string, where: string, userScope: boolean = false): ParsedJsDoc {
  const tags = new Map<string, string[]>();
  const open = trivia.lastIndexOf("/**");
  const close = open < 0 ? -1 : trivia.indexOf("*/", open + 3);
  if (open >= 0 && close >= 0) {
    const lines = trivia.slice(open + 3, close).split("\n").map(l => l.replace(/^\s*\*?\s?/, ""));
    let currentName: string | null = null;
    let currentLines: string[] = [];
    const flush = (): void => {
      if (currentName === null) return;
      const list = tags.get(currentName) ?? [];
      list.push(currentLines.join("\n").trim());
      tags.set(currentName, list);
      currentName = null;
      currentLines = [];
    };
    for (const line of lines) {
      const m = /^@(\w+)\b(.*)$/.exec(line.trim());
      if (m !== null) {
        flush();
        const name = m[1] ?? "";
        if (!knownTags.has(name)) throw Error(`${where}: unknown foreign-contract tag @${name}`);
        if (userScope && languageLevelTagSet.has(name)) {
          throw Error(`${where}: user contract cannot use @${name} (language-level contracts stay with the verifier)`);
        }
        currentName = name;
        currentLines = [(m[2] ?? "").trim()];
      } else if (currentName !== null) {
        currentLines.push(line);
      }
    }
    flush();
  }
  return { tags, requires: requiresTags(trivia), ensures: ensuresTags(trivia) };
}

function singleTag(doc: ParsedJsDoc, name: string, where: string): string | undefined {
  const values = doc.tags.get(name);
  if (values === undefined || values.length === 0) return undefined;
  if (values.length > 1) throw Error(`${where}: duplicate @${name} tag`);
  return values[0];
}

function multiTag(doc: ParsedJsDoc, name: string): readonly string[] {
  return doc.tags.get(name) ?? [];
}

/** Parse `@package <name>@<version>` (supports scoped names such as `@acme/math@1.2.3`). */
export function parsePackagePin(raw: string, where: string): PackagePin {
  const trimmed = raw.trim();
  const at = trimmed.lastIndexOf("@");
  if (at <= 0 || at === trimmed.length - 1) {
    throw Error(`${where}: @package must be '<name>@<version>', got ${JSON.stringify(raw)}`);
  }
  const name = trimmed.slice(0, at).trim();
  const version = trimmed.slice(at + 1).trim();
  if (!name || !version || /\s/.test(name) || /\s/.test(version)) {
    throw Error(`${where}: @package must be '<name>@<version>', got ${JSON.stringify(raw)}`);
  }
  return { name, version };
}

/** Parse `@pin <relative-path> sha256:<64-lowercase-hex>`. Rejects absolute paths. */
export function parseFilePin(raw: string, where: string): FilePin {
  const match = /^(\S+)\s+sha256:([0-9a-f]{64})$/.exec(raw.trim());
  if (match === null || !match[1] || !match[2]) {
    throw Error(`${where}: @pin must be '<relative-path> sha256:<64-hex>', got ${JSON.stringify(raw)}`);
  }
  const pinPath = match[1];
  if (pinPath.startsWith("/") || pinPath.startsWith("\\") || /^[A-Za-z]:[\\/]/.test(pinPath)) {
    throw Error(`${where}: @pin path must be relative to the contract file, got ${JSON.stringify(pinPath)}`);
  }
  return { path: pinPath, sha256: match[2] };
}

function collectLanguageTags(doc: ParsedJsDoc, outerDoc?: ParsedJsDoc): string[] {
  const found: string[] = [];
  for (const tag of languageLevelTagNames) {
    if (doc.tags.has(tag) || outerDoc?.tags.has(tag)) found.push(tag);
  }
  return found;
}

function metaFromDoc(
  doc: ParsedJsDoc,
  fileName: string,
  line: number,
  where: string,
  spec: string,
  outerDoc?: ParsedJsDoc,
): ContractMeta {
  const pkgRaw = singleTag(doc, "package", where) ?? (outerDoc ? singleTag(outerDoc, "package", where) : undefined);
  const packagePin = pkgRaw === undefined ? undefined : parsePackagePin(pkgRaw, where);
  const pinRaws = [...(outerDoc ? multiTag(outerDoc, "pin") : []), ...multiTag(doc, "pin")];
  const filePins = pinRaws.map(r => parseFilePin(r, where));
  const tests = [...(outerDoc ? multiTag(outerDoc, "tests") : []), ...multiTag(doc, "tests")]
    .map(t => t.trim()).filter(Boolean);
  const override = doc.tags.has("override") || outerDoc?.tags.has("override") === true;
  const languageTags = collectLanguageTags(doc, outerDoc);
  return {
    file: fileName,
    line,
    spec,
    ...(packagePin === undefined ? {} : { packagePin }),
    ...(filePins.length === 0 ? {} : { filePins }),
    ...(tests.length === 0 ? {} : { tests }),
    ...(override ? { override: true } : {}),
    ...(languageTags.length === 0 ? {} : { languageTags }),
  };
}

function hostFromDoc(doc: ParsedJsDoc, where: string): HostClass {
  const raw = singleTag(doc, "host", where);
  if (raw === undefined) return contractHost;
  if (raw.startsWith("obligated ")) {
    const rest = raw.slice("obligated ".length);
    const colon = rest.indexOf(":");
    if (colon < 0) throw Error(`${where}: @host obligated requires '<operands>: <reason>'`);
    return obligatedHost(rest.slice(0, colon).trim(), rest.slice(colon + 1).trim());
  }
  return transparentHost(raw);
}

function trustFromDoc(doc: ParsedJsDoc, where: string, effects: readonly (CallEffect | undefined)[]): BuiltinTrust {
  const spec = singleTag(doc, "spec", where);
  const onThrowRaw = singleTag(doc, "onThrow", where) ?? "top";
  const storesRaw = singleTag(doc, "stores", where) ?? "operands";
  const callsArgsRaw = singleTag(doc, "callsArgs", where) ?? "during";
  const passesOwnAllocations = doc.tags.has("passesOwnAllocations");
  return checkTrust(where, { onThrow: onThrowRaw, stores: storesRaw, callsArgs: callsArgsRaw, passesOwnAllocations, spec }, effects);
}

const primitiveReceivers: ReadonlyMap<string, TypeTerm> = new Map<string, TypeTerm>([
  ["String", atom("string")],
  ["Number", atom("number")],
  ["BigInt", atom("bigint")],
  ["Boolean", atom("boolean")],
  ["Function", { k: "callable", span: spanZero }],
]);

type ParsedFrame =
  | { readonly kind: "closed"; readonly footprint: ClosedFootprint; readonly onThrow: boolean }
  | { readonly kind: "frame"; readonly entries: Frame; readonly onThrow: boolean; readonly receiverSpine: boolean }
  | { readonly kind: "var"; readonly name: string; readonly onThrow: boolean };

type ParsedPromise = {
  readonly kind: "guards" | "asserts";
  readonly param: number;
  readonly type: TypeTerm;
};

type ParsedReturn = {
  readonly result: TypeTerm;
  readonly frame: ParsedFrame | null;
  readonly fresh: boolean;
  readonly freshRegion: boolean;
  readonly freshObject: boolean;
  readonly freshBuffer: boolean;
  readonly promise: ParsedPromise | null;
  readonly resultAs: ResultAs | null;
  readonly resultAsExtraArgs?: readonly TypeTerm[];
  readonly resultIsReceiver: boolean;
  readonly hasWrapper: boolean;
};

type ParsedTypeParam =
  | { readonly kind: "type"; readonly name: string; readonly bound: TypeTerm | null }
  | { readonly kind: "effect"; readonly name: string; readonly max: ClosedFootprint };

type ParsedCallable = {
  readonly name: string;
  readonly isConstruct: boolean;
  readonly isCall: boolean;
  readonly isProperty: boolean;
  readonly typeParams: ParsedTypeParam[];
  readonly explicitReceiver: TypeTerm | null;
  readonly paramNames: string[];
  readonly params: TypeTerm[];
  readonly rest: TypeTerm | null;
  readonly ret: ParsedReturn;
  readonly doc: ParsedJsDoc;
  readonly rawText: string;
  readonly line: number;
};

type EffectVarBinding = {
  readonly name: string;
  readonly footprint: ClosedFootprint;
};

type LoweringSpec = {
  readonly test?: "isArray";
  readonly freezes?: true;
  readonly receiverApply?: true;
  readonly templateTag?: "raw";
  readonly lowering?: "test";
  readonly intrinsic?: string;
  readonly typeOf?: string;
  readonly serialized?: string;
  readonly prototypeTest?: string;
  readonly ownString?: string;
  readonly filled?: { length: string; fill: string };
  readonly privateView?: { buffer: string; view: string };
};

function parseLoweringTag(raw: string | undefined, where: string): LoweringSpec {
  if (raw === undefined) return {};
  if (raw === "isArray") return { test: "isArray" };
  if (raw === "freezes") return { freezes: true };
  if (raw === "receiverApply") return { receiverApply: true };
  if (raw === "templateTag:raw") return { templateTag: "raw" };
  if (raw === "test") return { lowering: "test" };
  const colon = raw.indexOf(":");
  if (colon < 0) throw Error(`${where}: unsupported @lowering ${raw}`);
  const kind = raw.slice(0, colon);
  const arg = raw.slice(colon + 1);
  if (kind === "intrinsic") return { intrinsic: arg };
  if (kind === "typeOf") return { typeOf: arg };
  if (kind === "serialized") return { serialized: arg };
  if (kind === "prototypeTest") return { prototypeTest: arg };
  if (kind === "ownString") return { ownString: arg };
  if (kind === "filled") {
    const [length, fill] = arg.split(",");
    if (!length || !fill) throw Error(`${where}: @lowering filled requires length,fill`);
    return { filled: { length, fill } };
  }
  if (kind === "privateView") {
    const [buffer, view] = arg.split(",");
    if (!buffer || !view) throw Error(`${where}: @lowering privateView requires buffer,view`);
    return { privateView: { buffer, view } };
  }
  throw Error(`${where}: unsupported @lowering ${raw}`);
}

function parseElementKind(raw: string, where: string): ElementKind {
  if (raw === "string" || raw === "number" || raw === "boolean") return raw;
  throw Error(`${where}: unsupported element kind ${raw}`);
}

function parseElementWrite(raw: string, where: string): ElementWrite {
  if (raw === "spines" || raw === "assign" || raw === "exactUint8" || raw === "exactUint16" ||
      raw === "exactInt32" || raw === "exactFloat64") return raw;
  throw Error(`${where}: unsupported @elementWrite ${raw}`);
}

function parseViewFormat(raw: string, where: string): ViewFormat {
  if (raw === "uint8" || raw === "uint16" || raw === "int32" || raw === "float64") return raw;
  throw Error(`${where}: unsupported @view format ${raw}`);
}

/** Check whether `term` contains any placeholder reference (`tscert/$lib`,
 * `tscert/$view`, `tscert/$iterator`, or `tscert/$promise`). */
function hasPlaceholder(term: TypeTerm): boolean {
  switch (term.k) {
    case "reference":
      return term.reference.target.module === libPlaceholderModule ||
        term.reference.target.module === viewPlaceholderModule ||
        term.reference.target.module === iteratorPlaceholderModule ||
        term.reference.target.module === promisePlaceholderModule ||
        term.args.some(hasPlaceholder);
    case "array": return hasPlaceholder(term.element);
    case "union":
    case "intersection": return term.parts.some(hasPlaceholder);
    case "tuple":
      return term.required.some(hasPlaceholder) || term.optional.some(hasPlaceholder) ||
        (term.rest !== null && hasPlaceholder(term.rest));
    case "object":
      return term.fields.some(f => hasPlaceholder(f.type)) ||
        (term.stringIndex !== null && hasPlaceholder(term.stringIndex.value)) ||
        term.calls.some(hasPlaceholder) ||
        (term.prototype !== undefined && hasPlaceholder(term.prototype));
    case "function":
      return (term.receiver !== null && hasPlaceholder(term.receiver)) ||
        term.params.some(hasPlaceholder) ||
        (term.rest !== null && hasPlaceholder(term.rest)) ||
        hasPlaceholder(term.result);
    case "constructor":
      return term.params.some(hasPlaceholder) ||
        (term.rest !== null && hasPlaceholder(term.rest)) ||
        hasPlaceholder(term.result);
    case "scheme":
      return term.binders.some(b => b.bound !== null && hasPlaceholder(b.bound)) ||
        term.signatures.some(hasPlaceholder);
    default: return false;
  }
}

/** Rewrite placeholder references to standard library interfaces, collection
 * views, collection iterators, and `Promise` using the caller's resolver callbacks. */
function resolvePlaceholders(
    term: TypeTerm,
    library?: (name: string, args: TypeTerm[]) => TypeTerm,
    view?: (kind: "Set" | "Map" | "SyncIterable", args: TypeTerm[]) => TypeTerm,
    promise?: (arg: TypeTerm) => TypeTerm,
    iterator?: (element: TypeTerm) => TypeTerm,
): TypeTerm {
  const go = (t: TypeTerm): TypeTerm => resolvePlaceholders(t, library, view, promise, iterator);
  switch (term.k) {
    case "reference": {
      const args = term.args.map(go);
      const mod = term.reference.target.module;
      const name = term.reference.target.name;
      if (mod === libPlaceholderModule) {
        if (!library) throw Error(`unresolved library reference ${name}`);
        return library(name, args);
      }
      if (mod === viewPlaceholderModule) {
        if (!view) throw Error(`unresolved collection view reference ${name}`);
        const kind = name === "NativeSetView" ? "Set" : name === "NativeMapView" ? "Map" : "SyncIterable";
        return view(kind, args);
      }
      if (mod === iteratorPlaceholderModule) {
        if (!iterator) throw Error(`unresolved collection iterator reference ${name}`);
        const [element] = args;
        if (!element || args.length !== 1) throw Error("NativeIterator requires one type argument");
        return iterator(element);
      }
      if (mod === promisePlaceholderModule) {
        if (!promise) throw Error("unresolved Promise reference");
        const [arg] = args;
        if (!arg) throw Error("Promise requires one type argument");
        return promise(arg);
      }
      return args.some((a, i) => a !== term.args[i]) ? { ...term, args } : term;
    }
    case "array": return { ...term, element: go(term.element) };
    case "union": return { ...term, parts: term.parts.map(go) };
    case "intersection": return { ...term, parts: term.parts.map(go) };
    case "tuple":
      return {
        ...term,
        required: term.required.map(go),
        optional: term.optional.map(go),
        rest: term.rest === null ? null : go(term.rest),
      };
    case "object":
      return {
        ...term,
        fields: term.fields.map(f => ({ ...f, type: go(f.type) })),
        stringIndex: term.stringIndex === null ? null : { ...term.stringIndex, value: go(term.stringIndex.value) },
        calls: term.calls.map(c => {
          const r = go(c);
          if (r.k !== "function") throw Error("call signature resolved to non-function");
          return r;
        }),
        ...(term.prototype === undefined ? {} : { prototype: go(term.prototype) }),
      };
    case "function":
      return {
        ...term,
        receiver: term.receiver === null ? null : go(term.receiver),
        params: term.params.map(go),
        rest: term.rest === null ? null : go(term.rest),
        result: go(term.result),
      };
    case "constructor":
      return {
        ...term,
        params: term.params.map(go),
        rest: term.rest === null ? null : go(term.rest),
        result: go(term.result),
      };
    case "scheme":
      return {
        ...term,
        binders: term.binders.map(b => ({ ...b, bound: b.bound === null ? null : go(b.bound) })),
        signatures: term.signatures.map(s => {
          const r = go(s);
          if (r.k !== "function" && r.k !== "constructor") throw Error("scheme signature resolved to non-callable");
          return r;
        }),
      };
    default: return term;
  }
}

/** Collect all definitions referenced by `terms` (transitively, including any
 * `@also` companion definitions) from `registry`. */
export function collectDefinitions(
    terms: readonly TypeTerm[],
    registry: ReadonlyMap<string, TypeDefinition>,
    companions?: ReadonlyMap<string, readonly string[]>,
): TypeDefinition[] {
  const seen = new Set<string>();
  const out: TypeDefinition[] = [];
  const visitTerm = (t: TypeTerm): void => {
    switch (t.k) {
      case "reference": {
        const key = `${t.reference.target.module}#${t.reference.target.name}`;
        const def = registry.get(t.reference.target.name);
        if (def !== undefined && `${def.declaration.module}#${def.declaration.name}` === key && !seen.has(key)) {
          seen.add(key);
          out.push(def);
          if (def.expression !== null) visitTerm(def.expression);
          for (const extra of companions?.get(def.declaration.name) ?? []) {
            const cDef = registry.get(extra);
            if (cDef !== undefined) {
              const cKey = `${cDef.declaration.module}#${cDef.declaration.name}`;
              if (!seen.has(cKey)) {
                seen.add(cKey);
                out.push(cDef);
                if (cDef.expression !== null) visitTerm(cDef.expression);
              }
            }
          }
        }
        for (const a of t.args) visitTerm(a);
        break;
      }
      case "array": visitTerm(t.element); break;
      case "union":
      case "intersection": for (const p of t.parts) visitTerm(p); break;
      case "tuple":
        for (const r of t.required) visitTerm(r);
        for (const o of t.optional) visitTerm(o);
        if (t.rest !== null) visitTerm(t.rest);
        break;
      case "object":
        for (const f of t.fields) visitTerm(f.type);
        if (t.stringIndex !== null) visitTerm(t.stringIndex.value);
        for (const c of t.calls) visitTerm(c);
        if (t.prototype !== undefined) visitTerm(t.prototype);
        break;
      case "function":
        if (t.receiver !== null) visitTerm(t.receiver);
        for (const p of t.params) visitTerm(p);
        if (t.rest !== null) visitTerm(t.rest);
        visitTerm(t.result);
        break;
      case "constructor":
        for (const p of t.params) visitTerm(p);
        if (t.rest !== null) visitTerm(t.rest);
        visitTerm(t.result);
        break;
      case "scheme":
        for (const b of t.binders) if (b.bound !== null) visitTerm(b.bound);
        for (const s of t.signatures) visitTerm(s);
        break;
      default: break;
    }
  };
  for (const t of terms) visitTerm(t);
  return out;
}

/** Match closed footprints within `max`, optionally restricted by `@minSpine`. */
function matchingFootprints(max: ClosedFootprint, minSpine?: SpineChange): ClosedFootprint[] {
  const maxVal = changeOrder[max.value];
  const maxSp = spineOrder[max.spine];
  const minSp = minSpine === undefined ? 0 : spineOrder[minSpine];
  return closedFootprints.filter(fp =>
    changeOrder[fp.value] <= maxVal &&
    spineOrder[fp.spine] <= maxSp &&
    spineOrder[fp.spine] >= minSp);
}

/** Instantiate an effect variable inside any nested function types of `term`. */
function instantiateEffectVar(term: TypeTerm, ev: EffectVarBinding): TypeTerm {
  const go = (t: TypeTerm): TypeTerm => instantiateEffectVar(t, ev);
  switch (term.k) {
    case "function": {
      const params = term.params.map(go);
      const rest = term.rest === null ? null : go(term.rest);
      const result = go(term.result);
      const receiver = term.receiver === null ? null : go(term.receiver);
      const pending = pendingEffectVars.get(term.effect);
      const effect = pending !== undefined && pending.varName === ev.name
        ? footprintEffect(ev.footprint, pending.options)
        : term.effect;
      return { ...term, receiver, params, rest, result, effect };
    }
    case "array": return { ...term, element: go(term.element) };
    case "union": return { ...term, parts: term.parts.map(go) };
    case "intersection": return { ...term, parts: term.parts.map(go) };
    case "tuple":
      return {
        ...term,
        required: term.required.map(go),
        optional: term.optional.map(go),
        rest: term.rest === null ? null : go(term.rest),
      };
    case "object":
      return {
        ...term,
        fields: term.fields.map(f => ({ ...f, type: go(f.type) })),
        stringIndex: term.stringIndex === null ? null : { ...term.stringIndex, value: go(term.stringIndex.value) },
        calls: term.calls.map(c => {
          const r = go(c);
          if (r.k !== "function") throw Error("call signature resolved to non-function");
          return r;
        }),
        ...(term.prototype === undefined ? {} : { prototype: go(term.prototype) }),
      };
    default: return term;
  }
}

/** Side table linking temporary sentinel `CallEffect` instances on callback
 * types to their effect variable name + options, instantiated when the
 * enclosing `<E extends AtMost<P>>` signature expands. */
const pendingEffectVars = new WeakMap<CallEffect, { readonly varName: string; readonly options: EffectOptions }>();

function makePendingEffect(varName: string, options: EffectOptions): CallEffect {
  const sentinel: CallEffect = { ...footprintEffect(topFootprint, options) };
  pendingEffectVars.set(sentinel, { varName, options });
  return sentinel;
}

/** Build the `CallEffect` for a parsed return + JSDoc options, optionally
 * instantiating an effect variable `ev`. */
function buildEffect(
    ret: ParsedReturn,
    doc: ParsedJsDoc,
    where: string,
    ev: EffectVarBinding | null,
    isModulePromise: boolean,
): CallEffect | undefined {
  const preservesPublic = doc.tags.has("preservesPublic");
  const preservesPublicHeap = doc.tags.has("preservesPublicHeap");
  const publicResult = doc.tags.has("publicResult");
  const noPrivLeak = doc.tags.has("noPrivLeak");
  const shallowCopy = doc.tags.has("shallowCopy");
  const receiverGrows = doc.tags.has("receiverGrows");
  const returnsReceiver = doc.tags.has("returnsReceiver");
  const elementWriteTag = singleTag(doc, "elementWrite", where);
  const elementWrite = elementWriteTag === undefined ? undefined : parseElementWrite(elementWriteTag, where);
  const elementsTags = multiTag(doc, "elements");
  const elements = elementsTags.length ? elementsTags.map(t => parseElementKind(t, where)) : undefined;
  const reqElemTags = multiTag(doc, "requiresElements");
  const requires = reqElemTags.length ? reqElemTags.map(t => parseElementKind(t, where)) : undefined;
  const promise: CallPromise | undefined = !isModulePromise && ret.promise !== null
    ? (ret.promise.kind === "guards" ? { guards: { param: ret.promise.param } } : { asserts: { param: ret.promise.param } })
    : undefined;

  const hasExtraOptions = preservesPublic || preservesPublicHeap || publicResult || noPrivLeak ||
    shallowCopy || receiverGrows || returnsReceiver || elementWrite !== undefined ||
    elements !== undefined || requires !== undefined || promise !== undefined ||
    ret.fresh || ret.freshRegion || ret.freshObject || ret.freshBuffer;

  if (ret.frame === null && !hasExtraOptions) return undefined;

  const baseOpts: EffectOptions = {
    ...(ret.fresh ? { fresh: true } : {}),
    ...(ret.freshRegion ? { freshRegion: true } : {}),
    ...(ret.freshObject ? { freshObject: true } : {}),
    ...(ret.freshBuffer ? { freshBuffer: true } : {}),
    ...(preservesPublic ? { preservesPublic: true } : {}),
    ...(preservesPublicHeap ? { preservesPublicHeap: true } : {}),
    ...(publicResult ? { publicResult: true } : {}),
    ...(noPrivLeak ? { noPrivLeak: true } : {}),
    ...(shallowCopy ? { shallowCopy: true } : {}),
    ...(receiverGrows ? { receiverGrows: true } : {}),
    ...(returnsReceiver ? { returnsReceiver: true } : {}),
    ...(elementWrite === undefined ? {} : { elementWrite }),
    ...(elements === undefined ? {} : { elements }),
    ...(requires === undefined ? {} : { requires }),
    ...(promise === undefined ? {} : { promise }),
  };

  if (ret.frame === null) {
    return footprintEffect(topFootprint, baseOpts);
  }
  if (ret.frame.kind === "var") {
    const opts: EffectOptions = { ...baseOpts, ...(ret.frame.onThrow ? { onThrow: true } : {}) };
    if (ev !== null && ev.name === ret.frame.name) {
      return footprintEffect(ev.footprint, opts);
    }
    return makePendingEffect(ret.frame.name, opts);
  }
  if (ret.frame.kind === "frame") {
    return frameEffect(ret.frame.entries, {
      ...baseOpts,
      ...(ret.frame.onThrow ? { onThrow: true } : {}),
      ...(ret.frame.receiverSpine ? { receiverSpine: true } : {}),
    });
  }
  const fp = ret.frame.footprint;
  if (!hasExtraOptions && !ret.frame.onThrow && fp.value === "keep" && fp.spine === "keep" && fp.view === undefined) {
    return emptyEffect;
  }
  return footprintEffect(fp, { ...baseOpts, ...(ret.frame.onThrow ? { onThrow: true } : {}) });
}

/** Attach `@requires`, `@ensures`, `@viewLengthPre`, and `@seedViewSpine`
 * conditions to a signature's effect. */
function isContractView(t: TypeTerm, defs: ReadonlyMap<string, TypeDefinition>, viewsUnion?: TypeTerm): boolean {
  if (t.k === "union") return t.parts.length > 0 && t.parts.every(p => isContractView(p, defs, viewsUnion));
  if (t.k === "object") return t.view !== undefined;
  if (t.k === "intersection") return t.parts.some(p => isContractView(p, defs, viewsUnion));
  if (t.k !== "reference") return false;
  const def = defs.get(t.reference.target.name);
  if (def !== undefined && def.declaration.module === t.reference.target.module && def.expression !== null) {
    if (isContractView(def.expression, defs, viewsUnion)) return true;
  }
  if (viewsUnion !== undefined && viewsUnion.k === "union") {
    return viewsUnion.parts.some(p =>
      p.k === "reference" &&
      p.reference.target.module === t.reference.target.module &&
      p.reference.target.name === t.reference.target.name);
  }
  return false;
}

function isContractIntegral(t: TypeTerm): boolean {
  if (t.k === "atom") return t.name === "safeInt";
  if (t.k === "literal") return t.name === "number" && Number.isSafeInteger(Number(t.text));
  if (t.k === "union") return t.parts.length > 0 && t.parts.every(isContractIntegral);
  return false;
}

function contractWithoutTags(t: TypeTerm, tags: readonly string[]): TypeTerm {
  if (tags.length === 0 || t.k !== "union") return t;
  const parts = t.parts.filter(p =>
    !(p.k === "atom" && (p.name === "null" || p.name === "undefined") && tags.includes(p.name)) &&
    !(p.k === "literal" && (p.name === "true" || p.name === "false") && tags.includes(p.name)));
  return parts.length === 1 ? parts[0] ?? t : { ...t, parts };
}

function contractFieldType(t: TypeTerm, f: string, optional: boolean): TypeTerm | null {
  if (f === "[]" && t.k === "array") return t.element;
  if (t.k === "object") {
    const x = t.fields.find(field => field.name === f);
    return x === undefined ? null : optional || !x.optional ? x.type : null;
  }
  if (t.k === "intersection") {
    const found: TypeTerm[] = [];
    for (const p of t.parts) {
      const r = contractFieldType(p, f, optional);
      if (r !== null) found.push(r);
    }
    return found.length === 1 ? found[0] ?? null : null;
  }
  return null;
}

function contractClauseParam(
    name: string,
    position: number,
    type: TypeTerm | undefined,
    defs: ReadonlyMap<string, TypeDefinition>,
    viewsUnion?: TypeTerm,
): ClauseParameter {
  return {
    name,
    position,
    at: (path, excluded = () => [], optionalLast = false): PathType => {
      let cur: TypeTerm | null = type === undefined ? null : contractWithoutTags(type, excluded(0));
      for (let i = 0; i < path.length; i++) {
        if (cur === null) break;
        const f = path[i];
        if (f === undefined) break;
        const out = excluded(i + 1);
        const field = contractFieldType(cur, f, out.includes("undefined") || (optionalLast && i === path.length - 1));
        cur = field === null ? null : contractWithoutTags(field, out);
      }
      if (cur === null) return null;
      if (cur.k === "array") return "array";
      if (isContractView(cur, defs, viewsUnion)) return "view";
      if (cur.k === "atom" && cur.name === "string") return "string";
      if (isContractIntegral(cur)) return "int";
      return "other";
    },
  };
}

function elaborateContractBounds(
    spec: {
      readonly receiver?: TypeTerm;
      readonly params: readonly (readonly [string, TypeTerm])[];
      readonly result: TypeTerm;
      readonly requires: readonly string[];
      readonly ensures: readonly string[];
    },
    defs: ReadonlyMap<string, TypeDefinition>,
    viewsUnion?: TypeTerm,
): { pre: IndexFact[]; ensures: IndexFact[] } {
  const preBindings: ClauseParameter[] = [];
  const postBindings: ClauseParameter[] = [];
  const names = new Set(["this", "result"]);
  if (spec.receiver !== undefined) {
    preBindings.push(contractClauseParam("this", 0, spec.receiver, defs, viewsUnion));
    postBindings.push(contractClauseParam("this", 1, spec.receiver, defs, viewsUnion));
  }
  for (let i = 0; i < spec.params.length; i++) {
    const entry = spec.params[i];
    if (entry === undefined) continue;
    const [name, type] = entry;
    if (names.has(name)) throw Error(`duplicate native binding ${name}`);
    names.add(name);
    preBindings.push(contractClauseParam(name, i + 1, type, defs, viewsUnion));
    postBindings.push(contractClauseParam(name, i + 2, type, defs, viewsUnion));
  }
  const elaborate = (clauses: readonly string[], bindings: readonly ClauseParameter[], assumptions: readonly string[]): IndexFact[] => {
    if (clauses.length === 0) return [];
    const parsed = elaborateRequires(clauses, bindings, assumptions, false);
    if (parsed.refused !== undefined) throw Error(`native contract ${clauses.join(" && ")}: ${parsed.refused}`);
    return parsed.facts;
  };
  const pre = elaborate(spec.requires, preBindings, []);
  if (spec.ensures.length === 0) return { pre, ensures: [] };
  const ensures = elaborate(spec.ensures, [contractClauseParam("result", 0, spec.result, defs, viewsUnion), ...postBindings], spec.requires);
  return { pre, ensures };
}

function attachBounds(
    effect: CallEffect | undefined,
    doc: ParsedJsDoc,
    receiver: TypeTerm | undefined,
    paramNames: readonly string[],
    params: readonly TypeTerm[],
    rest: TypeTerm | null,
    result: TypeTerm,
    where: string,
    defs: ReadonlyMap<string, TypeDefinition>,
    viewsUnion?: TypeTerm,
): CallEffect | undefined {
  const hasClauses = doc.requires.length > 0 || doc.ensures.length > 0;
  const viewLengthPre = singleTag(doc, "viewLengthPre", where);
  const seedViewSpine = doc.tags.has("seedViewSpine");
  const resultElementsFromTag = singleTag(doc, "resultElementsFrom", where);
  if (!hasClauses && viewLengthPre === undefined && !seedViewSpine && resultElementsFromTag === undefined) return effect;
  if (rest !== null) throw Error(`${where}: bound clauses require plain fixed parameters`);

  let resultElementsFrom: number | undefined = undefined;
  if (resultElementsFromTag !== undefined) {
    const idx = paramNames.indexOf(resultElementsFromTag);
    if (idx < 0) throw Error(`${where}: @resultElementsFrom names unknown parameter ${resultElementsFromTag}`);
    const pt = params[idx];
    if (pt === undefined || pt.k !== "function") {
      throw Error(`${where}: @resultElementsFrom parameter ${resultElementsFromTag} must be a function type`);
    }
    resultElementsFrom = idx;
  }

  const extraPre: IndexFact[] = [];
  const extraEnsures: IndexFact[] = [];
  if (viewLengthPre !== undefined) {
    const idx = paramNames.indexOf(viewLengthPre);
    if (idx < 0) throw Error(`${where}: @viewLengthPre names unknown parameter ${viewLengthPre}`);
    const slot = idx + 1;
    const term: LinearTerm = { kind: "value", slot, path: [] };
    extraPre.push(
      { either: { left: { int: { slot } }, right: { pastSafe: { slot } } } },
      { either: { left: { linear: { fact: { le: { form: [[term, -1]], bound: 0 } } } }, right: { pastSafe: { slot } } } },
    );
  }
  if (seedViewSpine) {
    extraEnsures.push({
      every: {
        slot: 0,
        path: [],
        start: { base: null, offset: 0 },
        stop: { base: { kind: "view", slot: 0, path: [] }, offset: 0 },
        body: [],
      },
    });
  }
  if (hasClauses) {
    const namedParams: [string, TypeTerm][] = [];
    for (let i = 0; i < paramNames.length; i++) {
      const pn = paramNames[i];
      const pt = params[i];
      if (pn !== undefined && pt !== undefined) namedParams.push([pn, pt]);
    }
    const boundsResult = seedViewSpine && viewsUnion !== undefined ? viewsUnion : result;
    const bounds = elaborateContractBounds({
      ...(receiver === undefined ? {} : { receiver }),
      params: namedParams,
      result: boundsResult,
      requires: doc.requires,
      ensures: doc.ensures,
    }, defs, viewsUnion);
    extraPre.push(...bounds.pre);
    extraEnsures.push(...bounds.ensures);
  }
  const combined = extraPre.length > 0 || extraEnsures.length > 0
    ? withConditions(effect ?? ordinaryEffect, extraPre, extraEnsures)
    : (effect ?? ordinaryEffect);
  if (resultElementsFrom === undefined) return combined;
  return makeEffect(combined.exits, {
    promise: combined.promise,
    requires: combined.requires,
    pre: combined.pre,
    preClean: combined.preClean,
    spec: combined.spec,
    poly: combined.poly,
    preservesPublic: combined.preservesPublic === true,
    publicResult: combined.publicResult === true,
    preservesPublicHeap: combined.preservesPublicHeap === true,
    noPrivLeak: combined.noPrivLeak === true,
    resultElementsFrom,
  });
}

export type IntrinsicContract = {
  readonly name: string;
  readonly trust: BuiltinTrust;
  readonly typeParams: SourceTypeParameter<TypeTerm>[];
  readonly build: (
    promise: (argument: TypeTerm) => TypeTerm,
    view: (kind: "Set" | "Map" | "SyncIterable", args: TypeTerm[]) => TypeTerm,
  ) => TypeTerm;
};

export type HostGetterContract = {
  readonly owner: string;
  readonly member: string;
  readonly type: TypeTerm;
  readonly intrinsic: string;
  readonly trust: BuiltinTrust;
};

export type HostSetterContract = {
  readonly owner: string;
  readonly member: string;
  readonly value: TypeTerm;
  readonly receiver: TypeTerm;
  readonly intrinsic: string;
  readonly trust: BuiltinTrust;
};

/** A generic nominal type or interface declared in a `.d.ts` contract file
 * (with `@nominal` or `@typeModule`), parameterized by type variables and
 * optionally referencing symbol keys (`[Symbol.iterator]`, `[Mark]`) or
 * standard library interfaces resolved when the declaration graph instantiates
 * it (`array-prototype.mts`). */
export type GenericTypeTemplate = {
  readonly declaration: DeclarationIdentity;
  readonly parameters: readonly TypeDefinition["parameters"][number][];
  readonly build: (resolve: {
    symbol?: (key: string) => number;
    reference?: (name: string, args: TypeTerm[]) => TypeTerm | undefined;
  }) => TypeDefinition;
};

/** A prototype hook property stated absent on a built-in prototype interface
 * (`@absentHook toPrimitive` on `Array.prototype`), installed when the
 * project's standard library declares the corresponding well-known symbol. */
export type PrototypeHookContract = {
  readonly symbol: string;
  readonly optional: boolean;
  readonly readonly: boolean;
  readonly type: TypeTerm;
  readonly requiredBy?: readonly string[];
};

function splitTagKeys(raw: string): string[] {
  return raw.split(/[,\s]+/).map(s => s.trim()).filter(s => s.length > 0);
}

/** Instantiate a parsed generic template body: convert named type-parameter
 * binders to positional `parameter` indices, rewrite computed `[expr]` field
 * keys via `resolve.symbol`, and rewrite matching reference nodes via
 * `resolve.reference`. */
function instantiateTemplateTerm(
    term: TypeTerm,
    paramNames: readonly string[],
    resolve: {
      symbol?: (key: string) => number;
      reference?: (name: string, args: TypeTerm[]) => TypeTerm | undefined;
    },
): TypeTerm {
  const go = (t: TypeTerm): TypeTerm => instantiateTemplateTerm(t, paramNames, resolve);
  switch (term.k) {
    case "binder": {
      const idx = paramNames.indexOf(term.name);
      return idx >= 0 ? { k: "parameter", index: idx, span: term.span } : term;
    }
    case "reference": {
      const args = term.args.map(go);
      const replaced = resolve.reference?.(term.reference.name, args);
      if (replaced !== undefined) return replaced;
      if (term.reference.target.module === libPlaceholderModule) {
        throw Error(`unresolved template reference ${term.reference.name}`);
      }
      return {
        ...term,
        args,
        reference: { ...term.reference, arguments: args.map(() => spanZero) },
      };
    }
    case "array": return { ...term, element: go(term.element) };
    case "union": return { ...term, parts: term.parts.map(go) };
    case "intersection": return { ...term, parts: term.parts.map(go) };
    case "tuple":
      return {
        ...term,
        required: term.required.map(go),
        optional: term.optional.map(go),
        rest: term.rest === null ? null : go(term.rest),
      };
    case "object":
      return {
        ...term,
        fields: term.fields.map(f => {
          let name = f.name;
          if (typeof name === "string" && name.startsWith("[") && name.endsWith("]")) {
            const symKey = name.slice(1, -1).trim();
            if (!resolve.symbol) throw Error(`unresolved template symbol key [${symKey}]`);
            name = { symbol: resolve.symbol(symKey) };
          }
          return { ...f, name, type: go(f.type) };
        }),
        stringIndex: term.stringIndex === null ? null : { ...term.stringIndex, value: go(term.stringIndex.value) },
        calls: term.calls.map(c => {
          const r = go(c);
          if (r.k !== "function") throw Error("template call signature resolved to non-function");
          return r;
        }),
        ...(term.prototype === undefined ? {} : { prototype: go(term.prototype) }),
      };
    case "function":
      return {
        ...term,
        receiver: term.receiver === null ? null : go(term.receiver),
        params: term.params.map(go),
        rest: term.rest === null ? null : go(term.rest),
        result: go(term.result),
      };
    case "constructor":
      return {
        ...term,
        params: term.params.map(go),
        rest: term.rest === null ? null : go(term.rest),
        result: go(term.result),
      };
    case "scheme":
      return {
        ...term,
        binders: term.binders.map(b => ({ ...b, bound: b.bound === null ? null : go(b.bound) })),
        signatures: term.signatures.map(s => {
          const r = go(s);
          if (r.k !== "function" && r.k !== "constructor") throw Error("template scheme signature resolved to non-callable");
          return r;
        }),
      };
    default: return term;
  }
}

export type ForeignContracts = {
  readonly interfaces: ReadonlyMap<string, readonly SpecEntry[]>;
  readonly globals: readonly GlobalEntry[];
  readonly modules: readonly ModuleEntry[];
  readonly types: readonly TypeEntry[];
  readonly aliases: ReadonlyMap<string, TypeTerm>;
  readonly definitions: ReadonlyMap<string, TypeDefinition>;
  readonly templates: ReadonlyMap<string, GenericTypeTemplate>;
  readonly symbolMarks: ReadonlyMap<string, DeclarationIdentity>;
  readonly prototypeHooks: ReadonlyMap<string, readonly PrototypeHookContract[]>;
  readonly companions: ReadonlyMap<string, readonly string[]>;
  readonly typeMemberTrust: ReadonlyMap<string, BuiltinTrust>;
  readonly hostGetters: readonly HostGetterContract[];
  readonly hostSetters: readonly HostSetterContract[];
  readonly intrinsics: readonly IntrinsicContract[];
  readonly openReadKeys: ReadonlySet<string>;
  readonly receiverOpenReadKeys: ReadonlySet<string>;
};

export type LoadOptions = {
  readonly definitions?: ReadonlyMap<string, TypeDefinition>;
  readonly companions?: ReadonlyMap<string, readonly string[]>;
  readonly viewsUnion?: TypeTerm;
  /** When true, attach source provenance and pinning metadata (`meta`) to every parsed entry. */
  readonly recordMeta?: boolean;
  /** When true, enforce user-contract Scope rules unconditionally on every JSDoc and construct. */
  readonly userScope?: boolean;
};

class ContractParser {
  private readonly text: string;
  private readonly fileName: string;
  private readonly scanner: Scanner;
  private token: SyntaxKind;
  private readonly aliases: Map<string, TypeTerm> = new Map<string, TypeTerm>();
  private readonly definitions: Map<string, TypeDefinition> = new Map<string, TypeDefinition>();
  private readonly templates: Map<string, GenericTypeTemplate> = new Map<string, GenericTypeTemplate>();
  private readonly symbolMarks: Map<string, DeclarationIdentity> = new Map<string, DeclarationIdentity>();
  private readonly prototypeHooks: Map<string, PrototypeHookContract[]> = new Map<string, PrototypeHookContract[]>();
  private readonly companions: Map<string, string[]> = new Map<string, string[]>();
  private readonly nominalIdentities: Map<string, DeclarationIdentity> = new Map<string, DeclarationIdentity>();
  private readonly openReadKeys: Set<string> = new Set<string>();
  private readonly receiverOpenReadKeys: Set<string> = new Set<string>();
  private readonly externalDefinitions: ReadonlyMap<string, TypeDefinition>;
  private readonly externalCompanions: ReadonlyMap<string, readonly string[]>;
  private readonly viewsUnion: TypeTerm | undefined;
  private readonly recordMeta: boolean;
  private readonly userScope: boolean;

  constructor(text: string, fileName: string, options?: LoadOptions) {
    this.text = text;
    this.fileName = fileName;
    this.scanner = createScanner(true, undefined, text);
    this.token = this.scanner.scan();
    this.externalDefinitions = options?.definitions ?? new Map<string, TypeDefinition>();
    this.externalCompanions = options?.companions ?? new Map<string, readonly string[]>();
    this.viewsUnion = options?.viewsUnion;
    this.recordMeta = options?.recordMeta === true;
    this.userScope = options?.userScope === true;
    for (const [name, def] of this.externalDefinitions) {
      this.nominalIdentities.set(name, def.declaration);
    }
    this.prescanNominalTypes();
  }

  private parseDoc(trivia: string, where: string): ParsedJsDoc {
    return parseJsDoc(trivia, where, this.userScope);
  }

  private lineOf(pos: number): number {
    return this.text.slice(0, pos).split("\n").length;
  }

  private buildMeta(doc: ParsedJsDoc, line: number, where: string, spec: string, outerDoc?: ParsedJsDoc): { meta: ContractMeta } | Record<string, never> {
    if (!this.recordMeta) return {};
    return { meta: metaFromDoc(doc, this.fileName, line, where, spec, outerDoc) };
  }

  private recordOpenReadTags(doc: ParsedJsDoc, fallbackKey?: string): void {
    for (const raw of multiTag(doc, "openRead")) {
      const keys = splitTagKeys(raw);
      if (keys.length > 0) for (const k of keys) this.openReadKeys.add(k);
      else if (fallbackKey !== undefined) this.openReadKeys.add(fallbackKey);
    }
    for (const raw of multiTag(doc, "openReadReceiver")) {
      const keys = splitTagKeys(raw);
      if (keys.length > 0) for (const k of keys) this.receiverOpenReadKeys.add(k);
      else if (fallbackKey !== undefined) this.receiverOpenReadKeys.add(fallbackKey);
    }
  }

  /** Pre-scan `@nominal` type aliases and `@typeModule` interfaces so mutually
   * recursive and forward-referenced stated types resolve cleanly on one pass. */
  private prescanNominalTypes(): void {
    const scan = createScanner(true, undefined, this.text);
    let tok = scan.scan();
    while (tok !== SyntaxKind.EndOfFile) {
      const trivia = this.text.slice(scan.getTokenFullStart(), scan.getTokenStart());
      if (tok === SyntaxKind.ExportKeyword) {
        tok = scan.scan();
        if (tok === SyntaxKind.OpenBraceToken) {
          while (tok !== SyntaxKind.EndOfFile && tok !== SyntaxKind.SemicolonToken) tok = scan.scan();
          if (tok === SyntaxKind.SemicolonToken) tok = scan.scan();
          continue;
        }
      }
      if (tok === SyntaxKind.TypeKeyword || tok === SyntaxKind.InterfaceKeyword) {
        const isInterface = tok === SyntaxKind.InterfaceKeyword;
        tok = scan.scan();
        const name = scan.getTokenText();
        const doc = this.parseDoc(trivia, `${this.fileName}:${name}`);
        const mod = singleTag(doc, isInterface ? "typeModule" : "nominal", `${this.fileName}:${name}`)
          ?? (!isInterface ? singleTag(doc, "typeModule", `${this.fileName}:${name}`) : undefined);
        if (mod !== undefined) {
          this.nominalIdentities.set(name, { module: mod, name, span: spanZero });
        }
      }
      tok = scan.scan();
    }
  }

  private allDefinitions(): Map<string, TypeDefinition> {
    const merged = new Map<string, TypeDefinition>(this.externalDefinitions);
    for (const [k, v] of this.definitions) merged.set(k, v);
    return merged;
  }

  private allCompanions(): Map<string, readonly string[]> {
    const merged = new Map<string, readonly string[]>(this.externalCompanions);
    for (const [k, v] of this.companions) merged.set(k, v);
    return merged;
  }

  private fail(msg: string): never {
    const pos = this.scanner.getTokenStart();
    const line = this.text.slice(0, pos).split("\n").length;
    throw Error(`${this.fileName}:${line}: ${msg} (at ${JSON.stringify(this.scanner.getTokenText())})`);
  }

  private current(): SyntaxKind {
    return this.token;
  }

  private next(): SyntaxKind {
    this.token = this.scanner.scan();
    return this.token;
  }

  private expect(kind: SyntaxKind, what: string): void {
    if (this.current() !== kind) this.fail(`expected ${what}`);
    this.next();
  }

  private isWord(word: string): boolean {
    const k = this.current();
    return this.scanner.getTokenText() === word &&
      (k === SyntaxKind.Identifier || (k >= SyntaxKind.FirstKeyword && k <= SyntaxKind.LastKeyword));
  }

  private takeName(): string {
    const k = this.current();
    if (k !== SyntaxKind.Identifier && !(k >= SyntaxKind.FirstKeyword && k <= SyntaxKind.LastKeyword))
      this.fail("expected an identifier");
    const name = this.scanner.getTokenText();
    this.next();
    return name;
  }

  private takePropertyName(): string {
    if (this.current() === SyntaxKind.OpenBracketToken) {
      const start = this.scanner.getTokenStart();
      this.next();
      while (this.current() !== SyntaxKind.CloseBracketToken && this.current() !== SyntaxKind.EndOfFile) this.next();
      const end = this.scanner.getTokenEnd();
      this.expect(SyntaxKind.CloseBracketToken, "']' in computed property name");
      return this.text.slice(start, end);
    }
    if (this.current() === SyntaxKind.StringLiteral) {
      const v = this.scanner.getTokenValue();
      this.next();
      return v;
    }
    return this.takeName();
  }

  private triviaBefore(): string {
    return this.text.slice(this.scanner.getTokenFullStart(), this.scanner.getTokenStart());
  }

  parseFile(): ForeignContracts {
    const interfaces = new Map<string, SpecEntry[]>();
    const globals: GlobalEntry[] = [];
    const modules: ModuleEntry[] = [];
    const types: TypeEntry[] = [];
    const typeMemberTrust = new Map<string, BuiltinTrust>();
    const hostGetters: HostGetterContract[] = [];
    const hostSetters: HostSetterContract[] = [];
    const intrinsics: IntrinsicContract[] = [];

    while (this.current() !== SyntaxKind.EndOfFile) {
      const trivia = this.triviaBefore();
      if (this.current() === SyntaxKind.ImportKeyword) {
        // `import type { ... } from "...";` — validated by `tsc`; definitions
        // are supplied via `LoadOptions.definitions`.
        this.next();
        if (this.current() === SyntaxKind.TypeKeyword) this.next();
        while (this.current() !== SyntaxKind.SemicolonToken && this.current() !== SyntaxKind.EndOfFile) this.next();
        this.expect(SyntaxKind.SemicolonToken, "';' after import");
        continue;
      }
      let exported = false;
      if (this.current() === SyntaxKind.ExportKeyword) {
        this.next();
        if (this.current() === SyntaxKind.OpenBraceToken) {
          this.next();
          this.expect(SyntaxKind.CloseBraceToken, "'}' in export {}");
          this.expect(SyntaxKind.SemicolonToken, "';' after export {}");
          continue;
        }
        exported = true;
      }
      if (this.current() === SyntaxKind.TypeKeyword) {
        this.parseTypeAlias(trivia, types);
      } else if (this.current() === SyntaxKind.InterfaceKeyword) {
        this.parseInterface(trivia, interfaces, types, typeMemberTrust, hostGetters, hostSetters);
      } else if (this.current() === SyntaxKind.DeclareKeyword) {
        this.next();
        if (this.current() === SyntaxKind.ConstKeyword) {
          const doc = this.parseDoc(trivia, `${this.fileName}:const`);
          const markMod = singleTag(doc, "symbolMark", `${this.fileName}:const`);
          if (markMod !== undefined) {
            this.next();
            const markName = this.takeName();
            this.expect(SyntaxKind.ColonToken, "':' in @symbolMark declaration");
            if (!this.isWord("unique")) this.fail("@symbolMark requires 'unique symbol'");
            this.next();
            this.expect(SyntaxKind.SymbolKeyword, "'symbol' in @symbolMark declaration");
            this.expect(SyntaxKind.SemicolonToken, "';' after @symbolMark declaration");
            this.symbolMarks.set(markName, { module: markMod, name: markName, span: spanZero });
            continue;
          }
          if (exported) this.fail("unexpected 'export declare' in foreign contract file");
          globals.push(...this.parseGlobalConst(trivia));
        } else {
          if (exported) this.fail("unexpected 'export declare' in foreign contract file");
          if (this.current() === SyntaxKind.NamespaceKeyword) {
            const ns = this.parseNamespace(trivia);
            globals.push(...ns.globals);
            intrinsics.push(...ns.intrinsics);
          } else if (this.current() === SyntaxKind.ModuleKeyword) {
            modules.push(...this.parseModule(trivia));
          } else if (this.current() === SyntaxKind.FunctionKeyword) {
            globals.push(...this.parseGlobalFunction(trivia));
          } else {
            this.fail("expected 'namespace', 'module', 'function', or 'const' after 'declare'");
          }
        }
      } else {
        this.fail("unsupported top-level declaration in foreign contract file");
      }
    }
    return {
      interfaces,
      globals,
      modules,
      types,
      aliases: this.aliases,
      definitions: this.definitions,
      templates: this.templates,
      symbolMarks: this.symbolMarks,
      prototypeHooks: this.prototypeHooks,
      companions: this.companions,
      typeMemberTrust,
      hostGetters,
      hostSetters,
      intrinsics,
      openReadKeys: this.openReadKeys,
      receiverOpenReadKeys: this.receiverOpenReadKeys,
    };
  }

  private parseTypeAlias(trivia: string, types: TypeEntry[]): void {
    const aliasLine = this.lineOf(this.scanner.getTokenStart());
    this.expect(SyntaxKind.TypeKeyword, "'type'");
    const name = this.takeName();
    const where = `${this.fileName}:${name}`;
    const doc = this.parseDoc(trivia, where);
    this.recordOpenReadTags(doc);
    const typeParams = this.parseTypeParams([]);
    const binders = typeParams
      .filter((p): p is Extract<ParsedTypeParam, { kind: "type" }> => p.kind === "type")
      .map(p => p.name);
    this.expect(SyntaxKind.EqualsToken, "'=' in type alias");
    const { type } = this.parseType(binders, []);
    this.expect(SyntaxKind.SemicolonToken, "';' after type alias");

    const nominalMod = singleTag(doc, "nominal", where) ?? singleTag(doc, "typeModule", where);
    if (binders.length > 0) {
      if (nominalMod === undefined) this.fail(`generic contract alias ${name} requires @nominal or @typeModule`);
      const id = this.nominalIdentities.get(name) ?? { module: nominalMod, name, span: spanZero };
      this.nominalIdentities.set(name, id);
      const parameters: TypeDefinition["parameters"][number][] = binders.map(pName => ({ name: pName, span: spanZero, defaulted: false }));
      this.templates.set(name, {
        declaration: id,
        parameters,
        build: resolve => ({
          declaration: id,
          bases: [],
          parameters,
          expression: instantiateTemplateTerm(type, binders, resolve),
        }),
      });
      return;
    }

    if (nominalMod !== undefined) {
      const id = this.nominalIdentities.get(name) ?? { module: nominalMod, name, span: spanZero };
      this.nominalIdentities.set(name, id);
      const def: TypeDefinition = { declaration: id, parameters: [], bases: [], expression: type };
      this.definitions.set(name, def);
      const also = multiTag(doc, "also");
      if (also.length) this.companions.set(name, [...also]);
      const parts = this.parseReviewedParts(doc, where);
      if (parts.length > 0) {
        const viewTag = singleTag(doc, "view", where);
        types.push({
          name,
          definition: def,
          parts,
          ...(viewTag === undefined ? {} : { view: "bytes" }),
          ...this.buildMeta(doc, aliasLine, where, singleTag(doc, "spec", where) ?? where),
        });
      }
      return;
    }

    // Aliasing an existing stated type (`type HTMLCanvasElement = OffscreenCanvas;`)
    // with `@reviewed` headings emits a `TypeEntry` pointing at that definition.
    const parts = this.parseReviewedParts(doc, where);
    if (parts.length > 0) {
      if (type.k !== "reference") throw Error(`${where}: reviewed type alias must name a stated type`);
      const targetDef = this.allDefinitions().get(type.reference.target.name);
      if (targetDef === undefined) throw Error(`${where}: unknown stated type ${type.reference.target.name}`);
      types.push({
        name,
        definition: targetDef,
        parts,
        ...this.buildMeta(doc, aliasLine, where, singleTag(doc, "spec", where) ?? where),
      });
      return;
    }

    this.aliases.set(name, type);
  }

  private parseReviewedParts(doc: ParsedJsDoc, where: string): { origin: string; heading: string }[] {
    const reviewed = multiTag(doc, "reviewed");
    if (reviewed.length === 0) return [];
    const defaultOrigin = singleTag(doc, "origin", where) ?? "library";
    const parts: { origin: string; heading: string }[] = [];
    for (const raw of reviewed) {
      const m = /^\[([^\]]+)\]\s*(.+)$/.exec(raw);
      if (m !== null) {
        parts.push({ origin: (m[1] ?? defaultOrigin).trim(), heading: (m[2] ?? "").trim() });
      } else {
        parts.push({ origin: defaultOrigin, heading: raw });
      }
    }
    return parts;
  }

  private parseTypeParams(outerBinders: readonly string[]): ParsedTypeParam[] {
    if (this.current() !== SyntaxKind.LessThanToken) return [];
    this.next();
    const out: ParsedTypeParam[] = [];
    const seen = [...outerBinders];
    while (this.current() !== SyntaxKind.GreaterThanToken) {
      const name = this.takeName();
      if (this.current() === SyntaxKind.ExtendsKeyword) {
        this.next();
        if (this.isWord("Footprint")) {
          this.next();
          out.push({ kind: "effect", name, max: topFootprint });
        } else if (this.isWord("AtMost")) {
          this.next();
          this.expect(SyntaxKind.LessThanToken, "'<' after AtMost");
          const frame = this.parseFrameArg([], []);
          this.expect(SyntaxKind.GreaterThanToken, "'>' closing AtMost");
          if (frame.kind !== "closed") this.fail("AtMost<P> requires a closed footprint");
          out.push({ kind: "effect", name, max: frame.footprint });
        } else {
          const { type } = this.parseType(seen, []);
          out.push({ kind: "type", name, bound: type });
        }
      } else {
        out.push({ kind: "type", name, bound: null });
      }
      seen.push(name);
      if (this.current() === SyntaxKind.CommaToken) this.next();
      else break;
    }
    this.expect(SyntaxKind.GreaterThanToken, "'>'");
    return out;
  }

  private parseInterface(
      trivia: string,
      outInterfaces: Map<string, SpecEntry[]>,
      outTypes: TypeEntry[],
      typeMemberTrust: Map<string, BuiltinTrust>,
      hostGetters: HostGetterContract[],
      hostSetters: HostSetterContract[],
  ): void {
    const ifaceLine = this.lineOf(this.scanner.getTokenStart());
    this.expect(SyntaxKind.InterfaceKeyword, "'interface'");
    const ifaceName = this.takeName();
    const whereIface = `${this.fileName}:${ifaceName}`;
    if (this.userScope && ifaceName === "Intrinsics") {
      throw Error(`${whereIface}: user contracts cannot declare \`interface Intrinsics\` (language-level contracts stay with the verifier)`);
    }
    const ifaceDoc = this.parseDoc(trivia, whereIface);
    this.recordOpenReadTags(ifaceDoc);
    const ifaceParams = this.parseTypeParams([]);
    const ifaceBinders = ifaceParams.filter((p): p is Extract<ParsedTypeParam, { kind: "type" }> => p.kind === "type").map(p => p.name);
    const bases: TypeTerm[] = [];
    if (this.current() === SyntaxKind.ExtendsKeyword) {
      this.next();
      while (this.current() !== SyntaxKind.OpenBraceToken && this.current() !== SyntaxKind.EndOfFile) {
        bases.push(this.parseType(ifaceBinders, []).type);
        if (this.current() === SyntaxKind.CommaToken) this.next();
        else break;
      }
    }
    this.expect(SyntaxKind.OpenBraceToken, "'{'");

    const typeModule = singleTag(ifaceDoc, "typeModule", whereIface);
    if (typeModule !== undefined) {
      this.parseStatedTypeInterface(
        ifaceName, ifaceLine, ifaceDoc, typeModule, ifaceBinders, bases, outTypes, typeMemberTrust, hostGetters, hostSetters,
      );
      return;
    }

    const receiver = primitiveReceivers.get(ifaceName) ?? (ifaceName === "Array"
      ? { k: "array", presence: "readable", readonly: true, element: { k: "binder", name: "T", span: spanZero }, span: spanZero }
      : undefined);
    const groups: { name: string; overloads: ParsedCallable[] }[] = [];
    while (this.current() !== SyntaxKind.CloseBraceToken) {
      const isReadonly = this.current() === SyntaxKind.ReadonlyKeyword;
      const callable = this.parseMember(ifaceBinders, whereIface, false);
      const absentHook = singleTag(callable.doc, "absentHook", `${whereIface}.${callable.name}`);
      if (absentHook !== undefined) {
        if (!callable.isProperty) throw Error(`${whereIface}.${callable.name}: @absentHook applies to property signatures only`);
        const reqRaw = singleTag(callable.doc, "requiredBy", `${whereIface}.${callable.name}`);
        const requiredBy = reqRaw === undefined ? undefined : splitTagKeys(reqRaw);
        const list = this.prototypeHooks.get(ifaceName) ?? [];
        list.push({
          symbol: absentHook,
          optional: callable.rawText.includes("?:"),
          readonly: isReadonly,
          type: callable.ret.result,
          ...(requiredBy === undefined ? {} : { requiredBy }),
        });
        this.prototypeHooks.set(ifaceName, list);
        continue;
      }
      const last = groups.at(-1);
      if (last !== undefined && last.name === callable.name && !callable.doc.tags.has("reviewed")) {
        last.overloads.push(callable);
      } else {
        groups.push({ name: callable.name, overloads: [callable] });
      }
    }
    this.expect(SyntaxKind.CloseBraceToken, "'}'");

    const entries = outInterfaces.get(ifaceName) ?? [];
    for (const group of groups) {
      const where = `${whereIface}.${group.name}`;
      const first = group.overloads[0];
      if (first === undefined) continue;
      for (let i = 1; i < group.overloads.length; i++) {
        const extra = group.overloads[i];
        if (extra !== undefined && (extra.doc.tags.has("spec") || extra.doc.tags.has("reviewed") || extra.doc.tags.has("from")))
          throw Error(`${where}: @spec, @reviewed, and @from belong on the first overload only`);
      }
      const from = singleTag(first.doc, "from", where) ?? ifaceName;
      const reviewedTag = singleTag(first.doc, "reviewed", where);
      const signature = reviewedTag ?? first.rawText;

      // Property signature (e.g. `readonly size: number;`, `readonly [Symbol.toStringTag]: string;`)
      if (first.isProperty) {
        const trust = trustFromDoc(first.doc, where, [undefined]);
        entries.push({
          name: group.name,
          from,
          trust,
          signature,
          ...this.buildMeta(first.doc, first.line, where, trust.spec, ifaceDoc),
        });
        continue;
      }

      const dropRaw = singleTag(first.doc, "drop", where);
      const drop = dropRaw === undefined ? undefined : dropRaw.split(/[,\s]+/).filter(Boolean);
      const unboundRaw = singleTag(first.doc, "unbound", where);
      const unbound = unboundRaw === undefined ? undefined : unboundRaw.split(/[,\s]+/).filter(Boolean);
      const bindersRaw = singleTag(first.doc, "binders", where);
      const explicitBinders = bindersRaw === undefined ? undefined : bindersRaw.split(/[,\s]+/).filter(Boolean);

      // Collect type-parameter bounds from `<S extends Bound>` or `@bound T: Bound`
      const boundsMap = new Map<string, TypeTerm>();
      for (const tp of first.typeParams) {
        if (tp.kind === "type" && tp.bound !== null) boundsMap.set(tp.name, tp.bound);
      }
      for (const rawBound of multiTag(first.doc, "bound")) {
        const colon = rawBound.indexOf(":");
        if (colon < 0) throw Error(`${where}: @bound requires '<Param>: <Type>'`);
        const pName = rawBound.slice(0, colon).trim();
        const pTypeText = rawBound.slice(colon + 1).trim();
        const sub = new ContractParser(pTypeText, `${where}@bound`, {
          definitions: this.allDefinitions(),
          companions: this.allCompanions(),
          userScope: this.userScope,
        });
        for (const [k, v] of this.aliases) sub.aliases.set(k, v);
        boundsMap.set(pName, sub.parseType(ifaceBinders, []).type);
      }

      // Check whether this is an overlaid/prototype member read directly from
      // TypeScript's declaration (single overload, no effect-var, no custom
      // receiver or stated replacement — e.g. `interfaceSpec`, `Function.toString`,
      // and simple `Array.prototype` methods like `toString`/`indexOf`/`at`/`push`).
      const hasEffectVar = group.overloads.some(o => o.typeParams.some(p => p.kind === "effect"));
      const single = group.overloads.length === 1 ? first : undefined;
      const singleReceiver = single?.explicitReceiver ?? receiver;
      const singleEffect = single !== undefined && !hasEffectVar
        ? attachBounds(
          buildEffect(single.ret, single.doc, where, null, false),
          single.doc,
          singleReceiver,
          single.paramNames,
          single.params,
          single.rest,
          single.ret.result,
          where,
          this.allDefinitions(), this.viewsUnion,
        )
        : undefined;

      const isPrimitiveIface = ifaceName === "String" || ifaceName === "Number" ||
        ifaceName === "BigInt" || ifaceName === "Boolean";
      const isDirectOverlay = single !== undefined && !hasEffectVar && (
        single.ret.resultAs !== null ||
        single.ret.resultIsReceiver ||
        drop !== undefined ||
        (isPrimitiveIface
          ? (reviewedTag === undefined && !single.ret.hasWrapper && single.doc.requires.length === 0 && single.doc.ensures.length === 0)
          : (single.explicitReceiver === null && single.ret.promise === null &&
              !single.ret.fresh && !single.ret.freshRegion && !single.ret.freshObject &&
              !single.doc.tags.has("shallowCopy") && explicitBinders === undefined && unbound === undefined))
      );

      if (isDirectOverlay) {
        if (single === undefined) throw Error(`${where}: unreachable`);
        const trust = trustFromDoc(first.doc, where, [singleEffect]);
        entries.push({
          name: group.name,
          from,
          trust,
          signature,
          ...(drop === undefined ? {} : { drop }),
          ...(unbound === undefined ? {} : { unbound }),
          ...(explicitBinders === undefined ? {} : { binders: explicitBinders }),
          ...(single.ret.resultIsReceiver ? { resultIsReceiver: true } : {}),
          ...(single.ret.resultAs === null ? {} : { resultAs: single.ret.resultAs }),
          ...(single.ret.resultAsExtraArgs?.length ? { resultAsExtraArgs: single.ret.resultAsExtraArgs } : {}),
          ...(boundsMap.size === 0 ? {} : { bounds: boundsMap }),
          ...(singleEffect === undefined ? {} : { effect: singleEffect }),
          ...this.buildMeta(first.doc, first.line, where, trust.spec, ifaceDoc),
        });
        continue;
      }

      // Expand every overload (including `<E extends AtMost<P>>` polymorphism).
      const stated: NonNullable<SpecEntry["stated"]>[number][] = [];
      for (const o of group.overloads) {
        const effParam = o.typeParams.find((p): p is Extract<ParsedTypeParam, { kind: "effect" }> => p.kind === "effect");
        const minSpineRaw = singleTag(o.doc, "minSpine", where);
        const minSpine: SpineChange | undefined = minSpineRaw === undefined ? undefined
          : (minSpineRaw === "keep" || minSpineRaw === "grow" || minSpineRaw === "any" ? minSpineRaw
            : (() => { throw Error(`${where}: invalid @minSpine ${minSpineRaw}`); })());
        const instances: (EffectVarBinding | null)[] = effParam === undefined
          ? [null]
          : matchingFootprints(effParam.max, minSpine).map(fp => ({ name: effParam.name, footprint: fp }));

        for (const ev of instances) {
          const eff0 = buildEffect(o.ret, o.doc, where, ev, false);
          const params = ev === null ? o.params : o.params.map(p => instantiateEffectVar(p, ev));
          const rest = o.rest === null ? null : (ev === null ? o.rest : instantiateEffectVar(o.rest, ev));
          const rawResult = o.ret.promise !== null ? o.ret.promise.type : o.ret.result;
          const result = ev === null ? rawResult : instantiateEffectVar(rawResult, ev);
          const eff = attachBounds(
            eff0,
            o.doc,
            o.explicitReceiver ?? receiver,
            o.paramNames,
            params,
            rest,
            result,
            where,
            this.allDefinitions(), this.viewsUnion,
          );
          stated.push({
            ...(o.explicitReceiver === null ? {} : { receiver: o.explicitReceiver }),
            params,
            ...(rest === null ? {} : { rest }),
            result,
            ...(eff === undefined ? {} : { effect: eff }),
          });
        }
      }

      // Hoist a single overload's explicit effect without bounds onto `entry.effect`
      // so dynamic sibling overloads (e.g. `String.prototype.split`) inherit it.
      const singleStated = stated.length === 1 ? stated[0] : undefined;
      const singleOrig = group.overloads.length === 1 ? first : undefined;
      const hoistEffect = singleStated !== undefined && singleOrig !== undefined &&
          singleOrig.ret.frame !== null && singleOrig.doc.requires.length === 0 && singleOrig.doc.ensures.length === 0 &&
          !singleOrig.doc.tags.has("shallowCopy") && !singleOrig.doc.tags.has("resultElementsFrom")
        ? singleStated.effect
        : undefined;
      const finalStated: NonNullable<SpecEntry["stated"]>[number][] = hoistEffect === undefined
        ? stated
        : stated.map(s => ({
            ...(s.receiver === undefined ? {} : { receiver: s.receiver }),
            params: s.params,
            ...(s.rest === undefined ? {} : { rest: s.rest }),
            result: s.result,
          }));
      const trustEffects = finalStated.map(s => s.effect ?? hoistEffect);
      const trust = trustFromDoc(first.doc, where, trustEffects);
      entries.push({
        name: group.name,
        from,
        trust,
        signature,
        ...(drop === undefined ? {} : { drop }),
        ...(unbound === undefined ? {} : { unbound }),
        ...(explicitBinders === undefined ? {} : { binders: explicitBinders }),
        ...(boundsMap.size === 0 ? {} : { bounds: boundsMap }),
        ...(hoistEffect === undefined ? {} : { effect: hoistEffect }),
        stated: finalStated,
        ...this.buildMeta(first.doc, first.line, where, trust.spec, ifaceDoc),
      });
    }
    outInterfaces.set(ifaceName, entries);
  }

  /** Parse a `@typeModule` stated library type (`types.d.ts` or `Hash`),
   * emitting its `TypeDefinition`, optional `TypeEntry`, member trust entries,
   * and any `get`/`set` host accessor contracts. */
  private parseStatedTypeInterface(
      ifaceName: string,
      ifaceLine: number,
      ifaceDoc: ParsedJsDoc,
      typeModule: string,
      ifaceBinders: readonly string[],
      bases: readonly TypeTerm[],
      outTypes: TypeEntry[],
      typeMemberTrust: Map<string, BuiltinTrust>,
      hostGetters: HostGetterContract[],
      hostSetters: HostSetterContract[],
  ): void {
    const whereIface = `${this.fileName}:${ifaceName}`;
    const id = this.nominalIdentities.get(ifaceName) ?? { module: typeModule, name: ifaceName, span: spanZero };
    this.nominalIdentities.set(ifaceName, id);
    const selfRef: TypeTerm = {
      k: "reference",
      args: [],
      span: spanZero,
      reference: { name: id.name, span: spanZero, arguments: [], target: id },
    };

    const viewTag = singleTag(ifaceDoc, "view", whereIface);
    const viewFormat = viewTag === undefined ? undefined : parseViewFormat(viewTag, whereIface);
    const hostTag = singleTag(ifaceDoc, "hostTag", whereIface);
    const also = multiTag(ifaceDoc, "also");
    if (also.length) this.companions.set(ifaceName, [...also]);

    const fields: Field[] = [];
    const methodGroups = new Map<string, { overloads: ParsedCallable[]; readonly: boolean }>();

    while (this.current() !== SyntaxKind.CloseBraceToken) {
      const trivia = this.triviaBefore();
      const isAccessor = (this.isWord("get") || this.isWord("set")) && this.nextTokenIsAccessorName();
      if (isAccessor) {
        const kind = this.scanner.getTokenText();
        this.next();
        const memberName = this.takeName();
        const whereAcc = `${whereIface}.${memberName}`;
        const accDoc = this.parseDoc(trivia, whereAcc);
        this.recordOpenReadTags(accDoc, memberName);
        const intrinsic = singleTag(accDoc, "intrinsic", whereAcc);
        if (intrinsic === undefined) throw Error(`${whereAcc}: host ${kind} accessor requires @intrinsic`);
        this.expect(SyntaxKind.OpenParenToken, "'('");
        if (kind === "get") {
          this.expect(SyntaxKind.CloseParenToken, "')'");
          this.expect(SyntaxKind.ColonToken, "':'");
          const { type } = this.parseType(ifaceBinders, []);
          this.expect(SyntaxKind.SemicolonToken, "';'");
          const trust = trustFromDoc(accDoc, whereAcc, [emptyEffect]);
          hostGetters.push({ owner: ifaceName, member: memberName, type, intrinsic, trust });
        } else {
          this.takeName(); // param name
          this.expect(SyntaxKind.ColonToken, "':'");
          const { type } = this.parseType(ifaceBinders, []);
          if (this.current() === SyntaxKind.CommaToken) this.next();
          this.expect(SyntaxKind.CloseParenToken, "')'");
          this.expect(SyntaxKind.SemicolonToken, "';'");
          const trust = trustFromDoc(accDoc, whereAcc, [emptyEffect]);
          hostSetters.push({ owner: ifaceName, member: memberName, value: type, receiver: selfRef, intrinsic, trust });
        }
        continue;
      }

      const isReadonlyProp = this.current() === SyntaxKind.ReadonlyKeyword;
      const callable = this.parseMember(ifaceBinders, whereIface, true);
      this.recordOpenReadTags(callable.doc, callable.name);
      if (callable.isProperty) {
        fields.push({
          name: callable.name,
          optional: callable.doc.tags.has("prototype") ? false : callable.rawText.includes("?:"),
          readonly: isReadonlyProp,
          type: callable.ret.result,
          span: spanZero,
        });
      } else {
        const existing = methodGroups.get(callable.name);
        if (existing !== undefined) existing.overloads.push(callable);
        else methodGroups.set(callable.name, { overloads: [callable], readonly: ifaceBinders.length === 0 });
      }
    }
    this.expect(SyntaxKind.CloseBraceToken, "'}'");

    for (const [name, group] of methodGroups) {
      const where = `${whereIface}.${name}`;
      const first = group.overloads[0];
      if (first === undefined) continue;
      const sigs: FunctionTerm[] = [];
      for (const o of group.overloads) {
        const eff0 = buildEffect(o.ret, o.doc, where, null, false);
        const eff = attachBounds(eff0, o.doc, o.explicitReceiver ?? selfRef, o.paramNames, o.params, o.rest, o.ret.result, where, this.allDefinitions(), this.viewsUnion);
        const receiver: TypeTerm = o.explicitReceiver ?? { k: "self", span: spanZero };
        const result: TypeTerm = o.ret.resultIsReceiver ? { k: "self", span: spanZero } : o.ret.result;
        sigs.push({
          k: "function",
          effect: eff ?? ordinaryEffect,
          receiver,
          params: o.params,
          rest: o.rest,
          result,
          span: spanZero,
        });
      }
      if (ifaceBinders.length === 0) {
        const trust = trustFromDoc(first.doc, where, sigs.map(s => s.effect));
        typeMemberTrust.set(`${ifaceName}.${name}`, trust);
      }
      const [only] = sigs;
      const type: TypeTerm = sigs.length === 1 && only !== undefined
        ? only
        : { k: "intersection", parts: sigs, span: spanZero };
      fields.push({ name, optional: false, readonly: group.readonly, type, span: spanZero });
    }

    const objTerm: TypeTerm = {
      k: "object",
      fields,
      stringIndex: null,
      calls: [],
      span: spanZero,
      ...(viewFormat === undefined ? {} : { view: viewFormat }),
      ...(hostTag === undefined ? {} : { host: hostTag }),
    };
    const expression: TypeTerm = bases.length === 0
      ? objTerm
      : { k: "intersection", parts: [...bases, objTerm], span: spanZero };

    if (ifaceBinders.length > 0) {
      const parameters: TypeDefinition["parameters"][number][] = ifaceBinders.map(pName => ({ name: pName, span: spanZero, defaulted: false }));
      this.templates.set(ifaceName, {
        declaration: id,
        parameters,
        build: resolve => ({
          declaration: id,
          bases: [],
          parameters,
          expression: instantiateTemplateTerm(expression, ifaceBinders, resolve),
        }),
      });
      return;
    }

    const def: TypeDefinition = { declaration: id, parameters: [], bases: [], expression };
    this.definitions.set(ifaceName, def);

    const parts = this.parseReviewedParts(ifaceDoc, whereIface);
    if (parts.length > 0) {
      const typeArgsRaw = singleTag(ifaceDoc, "typeArgs", whereIface);
      const typeArgs = typeArgsRaw === undefined ? undefined
        : typeArgsRaw.split(",").map(s => {
            const p = new ContractParser(s.trim(), `${whereIface}@typeArgs`);
            return p.parseType([], []).type;
          });
      outTypes.push({
        name: ifaceName,
        definition: def,
        parts,
        ...(viewFormat === undefined ? {} : { view: "bytes" }),
        ...(typeArgs === undefined ? {} : { arguments: typeArgs }),
        ...this.buildMeta(ifaceDoc, ifaceLine, whereIface, singleTag(ifaceDoc, "spec", whereIface) ?? whereIface),
      });
    }
  }

  private parseNamespace(nsTrivia: string): { globals: GlobalEntry[]; intrinsics: IntrinsicContract[] } {
    this.expect(SyntaxKind.NamespaceKeyword, "'namespace'");
    const nsName = this.takeName();
    const whereNs = `${this.fileName}:${nsName}`;
    const nsDoc = this.parseDoc(nsTrivia, whereNs);
    const nsGlobalName = singleTag(nsDoc, "globalName", whereNs) ?? nsName;
    const nsOrigin = singleTag(nsDoc, "origin", whereNs);
    this.expect(SyntaxKind.OpenBraceToken, "'{'");

    if (nsName === "Intrinsics") {
      if (this.userScope) {
        throw Error(`${whereNs}: user contracts cannot declare \`declare namespace Intrinsics\` (language-level contracts stay with the verifier)`);
      }
      const out = this.parseIntrinsicsNamespace(whereNs);
      this.expect(SyntaxKind.CloseBraceToken, "'}'");
      return { globals: [], intrinsics: out };
    }

    const entries: GlobalEntry[] = [];
    let pendingGroup: { name: string; overloads: ParsedCallable[] } | null = null;
    const flushPending = (): void => {
      if (pendingGroup === null) return;
      entries.push(...this.emitGlobalCallable(nsGlobalName, pendingGroup.name, nsOrigin, pendingGroup.overloads, nsDoc));
      pendingGroup = null;
    };
    while (this.current() !== SyntaxKind.CloseBraceToken) {
      const trivia = this.triviaBefore();
      const memberStart = this.scanner.getTokenStart();
      if (this.current() === SyntaxKind.FunctionKeyword) {
        this.next();
        const callable = this.parseCallable([], whereNs, trivia, memberStart);
        if (pendingGroup !== null && pendingGroup.name === callable.name && !callable.doc.tags.has("reviewed")) {
          pendingGroup.overloads.push(callable);
        } else {
          flushPending();
          pendingGroup = { name: callable.name, overloads: [callable] };
        }
      } else if (this.current() === SyntaxKind.ConstKeyword) {
        flushPending();
        const line = this.lineOf(memberStart);
        this.next();
        const member = this.takeName();
        const where = `${whereNs}.${member}`;
        this.expect(SyntaxKind.ColonToken, "':' in const declaration");
        const { type } = this.parseType([], []);
        this.expect(SyntaxKind.SemicolonToken, "';' after const declaration");
        const doc = this.parseDoc(trivia, where);
        entries.push(...this.emitGlobalConstMember(nsGlobalName, member, nsOrigin, type, doc, where, line, nsDoc));
      } else {
        this.fail(`unsupported statement in namespace ${nsName}`);
      }
    }
    flushPending();
    this.expect(SyntaxKind.CloseBraceToken, "'}'");
    return { globals: entries, intrinsics: [] };
  }

  private parseIntrinsicsNamespace(whereNs: string): IntrinsicContract[] {
    const groups: { name: string; overloads: ParsedCallable[] }[] = [];
    while (this.current() !== SyntaxKind.CloseBraceToken) {
      const trivia = this.triviaBefore();
      this.expect(SyntaxKind.FunctionKeyword, "'function' in Intrinsics");
      const callable = this.parseCallable([], whereNs, trivia);
      const last = groups.at(-1);
      if (last !== undefined && last.name === callable.name && !callable.doc.tags.has("intrinsic")) {
        last.overloads.push(callable);
      } else {
        groups.push({ name: callable.name, overloads: [callable] });
      }
    }

    const out: IntrinsicContract[] = [];
    for (const group of groups) {
      const first = group.overloads[0];
      if (first === undefined) continue;
      const where = `${whereNs}.${group.name}`;
      const intrinsicName = singleTag(first.doc, "intrinsic", where);
      if (intrinsicName === undefined) throw Error(`${where}: intrinsic declaration requires @intrinsic`);
      const typeParams: SourceTypeParameter<TypeTerm>[] = first.typeParams
        .filter((p): p is Extract<ParsedTypeParam, { kind: "type" }> => p.kind === "type")
        .map(p => ({ name: p.name, bound: p.bound, resolution: null }));

      const sigs: FunctionTerm[] = [];
      for (const o of group.overloads) {
        const eff0 = buildEffect(o.ret, o.doc, where, null, false);
        const rawResult = o.ret.promise !== null ? o.ret.promise.type : o.ret.result;
        const eff = attachBounds(
          eff0,
          o.doc,
          o.explicitReceiver ?? undefined,
          o.paramNames,
          o.params,
          o.rest,
          rawResult,
          where,
          this.allDefinitions(), this.viewsUnion,
        );
        sigs.push({
          k: "function",
          effect: eff ?? ordinaryEffect,
          receiver: o.explicitReceiver,
          params: o.params,
          rest: o.rest,
          result: rawResult,
          span: spanZero,
        });
      }
      const [only] = sigs;
      const rawType: TypeTerm = sigs.length === 1 && only !== undefined
        ? only
        : { k: "intersection", parts: sigs, span: spanZero };

      const effects = signatureEffects(rawType);
      const onThrowTag = singleTag(first.doc, "onThrow", where);
      const spec = singleTag(first.doc, "spec", where);
      const storesRaw = singleTag(first.doc, "stores", where) ?? "operands";
      const callsArgsRaw = singleTag(first.doc, "callsArgs", where) ?? "during";
      const passesOwnAllocations = first.doc.tags.has("passesOwnAllocations");
      const trust = checkTrust(intrinsicName, {
        onThrow: onThrowTag ?? throwBound(effects),
        stores: storesRaw,
        callsArgs: callsArgsRaw,
        passesOwnAllocations,
        spec,
      }, effects);

      out.push({
        name: intrinsicName,
        trust,
        typeParams,
        build: (promise, view) => hasPlaceholder(rawType) ? resolvePlaceholders(rawType, undefined, view, promise) : rawType,
      });
    }
    return out;
  }

  private parseGlobalFunction(trivia: string): GlobalEntry[] {
    const start = this.scanner.getTokenStart();
    this.expect(SyntaxKind.FunctionKeyword, "'function'");
    const callable = this.parseCallable([], this.fileName, trivia, start);
    return this.emitGlobalCallable(callable.name, undefined, undefined, [callable]);
  }

  private parseGlobalConst(trivia: string): GlobalEntry[] {
    const constLine = this.lineOf(this.scanner.getTokenStart());
    this.expect(SyntaxKind.ConstKeyword, "'const'");
    const rawName = this.takeName();
    const whereConst = `${this.fileName}:${rawName}`;
    const constDoc = this.parseDoc(trivia, whereConst);
    const globalName = singleTag(constDoc, "globalName", whereConst) ?? rawName;
    const constOrigin = singleTag(constDoc, "origin", whereConst);
    this.expect(SyntaxKind.ColonToken, "':' in declare const");

    // Plain global constant or constructor/instanceof binding (`Infinity`, `document`, `Array`, etc.)
    if (this.current() !== SyntaxKind.OpenBraceToken) {
      const { type } = this.parseType([], []);
      this.expect(SyntaxKind.SemicolonToken, "';' after declare const");
      return this.emitGlobalConstMember(globalName, undefined, constOrigin, type, constDoc, whereConst, constLine);
    }

    // Object-type global (`declare const Object: { ... };`, `declare const Uint8Array: { new (...): ...; };`)
    this.next(); // consume '{'
    const groups: { key: string; overloads: ParsedCallable[] }[] = [];
    while (this.current() !== SyntaxKind.CloseBraceToken) {
      const member = this.parseMember([], whereConst, true);
      const key = member.isConstruct ? "$new" : member.isCall ? "$call" : member.name;
      const last = groups.at(-1);
      if (last !== undefined && last.key === key && !member.doc.tags.has("reviewed") && !member.isProperty) {
        last.overloads.push(member);
      } else {
        groups.push({ key, overloads: [member] });
      }
    }
    this.expect(SyntaxKind.CloseBraceToken, "'}'");
    this.expect(SyntaxKind.SemicolonToken, "';' after declare const object");

    const entries: GlobalEntry[] = [];
    // If the outer `declare const` carries `@constructs` + `@reviewed`, all
    // construct signatures in the block belong to one `GlobalEntry` (e.g.
    // `Uint8Array`, `TextDecoder`, `ArrayBuffer`, `DataView`, `URL`, `OffscreenCanvas`).
    if (constDoc.tags.has("constructs")) {
      const reviewedList = multiTag(constDoc, "reviewed");
      if (reviewedList.length === 0) throw Error(`${whereConst}: @constructs requires @reviewed`);
      const constructGroup = groups.find(g => g.key === "$new");
      if (constructGroup === undefined) throw Error(`${whereConst}: @constructs requires at least one new(...) signature`);
      const forms: Stated[] = [];
      const allTerms: TypeTerm[] = [];
      for (const o of constructGroup.overloads) {
        const eff0 = buildEffect(o.ret, o.doc, whereConst, null, false);
        const eff = attachBounds(eff0, o.doc, undefined, o.paramNames, o.params, o.rest, o.ret.result, whereConst, this.allDefinitions(), this.viewsUnion);
        allTerms.push(...o.params, ...(o.rest === null ? [] : [o.rest]), o.ret.result);
        forms.push({
          binders: o.typeParams.filter((p): p is Extract<ParsedTypeParam, { kind: "type" }> => p.kind === "type").map(p => p.name),
          params: o.params,
          ...(o.rest === null ? {} : { rest: o.rest }),
          result: o.ret.result,
          ...(eff === undefined ? {} : { effect: eff }),
        });
      }
      const defs = collectDefinitions(allTerms, this.allDefinitions(), this.allCompanions());
      const lowering = parseLoweringTag(singleTag(constDoc, "lowering", whereConst), whereConst);
      const typeOfTag = singleTag(constDoc, "lowering", whereConst);
      // Allow a second lowering (e.g. `OffscreenCanvas` has `typeOf`, `URL` has `serialized`, `DataView` has `privateView`)
      const lowerings = multiTag(constDoc, "lowering").reduce<LoweringSpec>(
        (acc, tag) => ({ ...acc, ...parseLoweringTag(tag, whereConst) }),
        typeOfTag === undefined ? lowering : {},
      );
      const outerEffect = forms.length === 1 ? forms[0]?.effect : forms.at(-1)?.effect;
      const trustEffects = forms.map(f => f.effect ?? outerEffect);
      const trust = trustFromDoc(constDoc, whereConst, trustEffects);
      const host = hostFromDoc(constDoc, whereConst);
      const outerEffectText = outerEffect === undefined ? undefined : JSON.stringify(outerEffect);
      const cleanedForms = forms.map((f): Stated => {
        if (outerEffectText !== undefined && f.effect !== undefined && JSON.stringify(f.effect) === outerEffectText) {
          const { effect: _e, ...rest } = f;
          return rest;
        }
        return f;
      });
      for (const sig of reviewedList) {
        const single = cleanedForms.length === 1 ? cleanedForms[0] : undefined;
        entries.push({
          host,
          ...(constOrigin === undefined ? {} : { origin: constOrigin }),
          trust,
          global: globalName,
          signature: sig,
          constructs: true,
          ...lowerings,
          ...(outerEffect === undefined ? {} : { effect: outerEffect }),
          ...(single !== undefined ? { stated: single } : { forms: cleanedForms }),
          ...(defs.length === 0 ? {} : { definitions: defs }),
          ...this.buildMeta(constDoc, constLine, whereConst, trust.spec),
        });
      }
      return entries;
    }

    for (const group of groups) {
      const first = group.overloads[0];
      if (first === undefined) continue;
      if (first.isProperty) {
        const where = `${whereConst}.${first.name}`;
        entries.push(...this.emitGlobalConstMember(globalName, first.name, constOrigin, first.ret.result, first.doc, where, first.line, constDoc));
      } else {
        const memberName = first.isConstruct || first.isCall ? undefined : first.name;
        entries.push(...this.emitGlobalCallable(globalName, memberName, constOrigin, group.overloads, constDoc));
      }
    }
    return entries;
  }

  private emitGlobalConstMember(
      globalName: string,
      member: string | undefined,
      outerOrigin: string | undefined,
      type: TypeTerm,
      doc: ParsedJsDoc,
      where: string,
      line: number,
      outerDoc?: ParsedJsDoc,
  ): GlobalEntry[] {
    const reviewedList = multiTag(doc, "reviewed");
    if (reviewedList.length === 0) throw Error(`${where}: global constant requires @reviewed`);
    const origin = singleTag(doc, "origin", where) ?? outerOrigin;
    const host = hostFromDoc(doc, where);
    const trustEffects: readonly (CallEffect | undefined)[] = type.k === "function" ? [type.effect] : [undefined];
    const trust = trustFromDoc(doc, where, trustEffects);
    const isConstant = doc.tags.has("constant");
    const lowerings = multiTag(doc, "lowering").reduce<LoweringSpec>(
      (acc, tag) => ({ ...acc, ...parseLoweringTag(tag, where) }),
      {},
    );
    const defs = collectDefinitions([type], this.allDefinitions(), this.allCompanions());
    const omitStated = lowerings.test !== undefined || lowerings.intrinsic !== undefined ||
      (origin === undefined && member !== undefined && !isConstant && type.k === "atom" && type.name === "number" &&
        reviewedList.every(r => r.startsWith("readonly ") && r.endsWith(": number;")));
    return reviewedList.map((signature): GlobalEntry => ({
      host,
      ...(origin === undefined ? {} : { origin }),
      trust,
      global: globalName,
      ...(member === undefined ? {} : { member }),
      signature,
      ...(isConstant ? { constant: true } : {}),
      ...lowerings,
      ...(omitStated ? {} : { stated: { binders: [], params: [], result: type } }),
      ...(defs.length === 0 ? {} : { definitions: defs }),
      ...this.buildMeta(doc, line, where, trust.spec, outerDoc),
    }));
  }

  private emitGlobalCallable(
      globalName: string,
      member: string | undefined,
      outerOrigin: string | undefined,
      overloads: readonly ParsedCallable[],
      outerDoc?: ParsedJsDoc,
  ): GlobalEntry[] {
    const first = overloads[0];
    if (first === undefined) return [];
    const where = `${this.fileName}:${globalName}${member === undefined ? "" : `.${member}`}`;
    const reviewedList = multiTag(first.doc, "reviewed");
    if (reviewedList.length === 0) throw Error(`${where}: global declaration requires @reviewed`);
    const origin = singleTag(first.doc, "origin", where) ?? outerOrigin;
    const host = hostFromDoc(first.doc, where);
    const isValue = first.doc.tags.has("value");
    const isConstruct = first.doc.tags.has("construct");
    const lowerings = multiTag(first.doc, "lowering").reduce<LoweringSpec>(
      (acc, tag) => ({ ...acc, ...parseLoweringTag(tag, where) }),
      {},
    );

    const forms: Stated[] = [];
    const allTerms: TypeTerm[] = [];
    let needsResolver = false;
    for (const o of overloads) {
      const effParam = o.typeParams.find((p): p is Extract<ParsedTypeParam, { kind: "effect" }> => p.kind === "effect");
      const minSpineRaw = singleTag(o.doc, "minSpine", where);
      const minSpine: SpineChange | undefined = minSpineRaw === undefined ? undefined
        : (minSpineRaw === "keep" || minSpineRaw === "grow" || minSpineRaw === "any" ? minSpineRaw
          : (() => { throw Error(`${where}: invalid @minSpine ${minSpineRaw}`); })());
      const instances: (EffectVarBinding | null)[] = effParam === undefined
        ? [null]
        : matchingFootprints(effParam.max, minSpine).map(fp => ({ name: effParam.name, footprint: fp }));
      const binders = o.typeParams
        .filter((p): p is Extract<ParsedTypeParam, { kind: "type" }> => p.kind === "type")
        .map(p => p.name);
      for (const ev of instances) {
        const eff0 = buildEffect(o.ret, o.doc, where, ev, false);
        const params = ev === null ? o.params : o.params.map(p => instantiateEffectVar(p, ev));
        const rest = o.rest === null ? null : (ev === null ? o.rest : instantiateEffectVar(o.rest, ev));
        const rawResult: TypeTerm = o.ret.resultIsReceiver ? { k: "self", span: spanZero } : o.ret.result;
        const result: TypeTerm = ev === null ? rawResult : instantiateEffectVar(rawResult, ev);
        const eff = attachBounds(eff0, o.doc, undefined, o.paramNames, params, rest, result, where, this.allDefinitions(), this.viewsUnion);
        allTerms.push(...params, ...(rest === null ? [] : [rest]), result);
        if (params.some(hasPlaceholder) || (rest !== null && hasPlaceholder(rest)) || hasPlaceholder(result)) {
          needsResolver = true;
        }
        forms.push({
          binders,
          params,
          ...(rest === null ? {} : { rest }),
          result,
          ...(eff === undefined ? {} : { effect: eff }),
        });
      }
    }

    const defs = collectDefinitions(allTerms, this.allDefinitions(), this.allCompanions());
    const single = forms.length === 1 ? forms[0] : undefined;
    const firstEffectText = forms[0]?.effect === undefined ? undefined : JSON.stringify(forms[0].effect);
    const hasDistinctFormEffects = forms.length > 1 && forms.some(f => (f.effect === undefined ? undefined : JSON.stringify(f.effect)) !== firstEffectText);
    const entryEffect = !hasDistinctFormEffects ? single?.effect ?? forms[0]?.effect : undefined;
    const entryEffectText = entryEffect === undefined ? undefined : JSON.stringify(entryEffect);
    const trustEffects = forms.map(f => f.effect ?? entryEffect ?? (hasDistinctFormEffects ? ordinaryEffect : undefined));
    const trust = trustFromDoc(first.doc, where, trustEffects);

    // Pure lowering-only entries (test, freezes, receiverApply, templateTag,
    // intrinsic, prototypeTest, filled) carry no `stated`/`forms`.
    const loweringOnly = lowerings.test !== undefined || lowerings.freezes === true ||
      lowerings.receiverApply === true || lowerings.templateTag !== undefined ||
      lowerings.intrinsic !== undefined || lowerings.prototypeTest !== undefined ||
      lowerings.filled !== undefined;

    const buildStated = (f: Stated): Stated => {
      if (entryEffectText !== undefined && f.effect !== undefined && JSON.stringify(f.effect) === entryEffectText) {
        const { effect: _e, ...rest } = f;
        return rest;
      }
      if (hasDistinctFormEffects && f.effect === undefined) {
        return { ...f, effect: ordinaryEffect };
      }
      return f;
    };

    return reviewedList.map((signature): GlobalEntry => {
      if (loweringOnly) {
        return {
          host,
          ...(origin === undefined ? {} : { origin }),
          trust,
          global: globalName,
          ...(member === undefined ? {} : { member }),
          signature,
          ...lowerings,
          ...(entryEffect === undefined ? {} : { effect: entryEffect }),
          ...(defs.length === 0 ? {} : { definitions: defs }),
          ...this.buildMeta(first.doc, first.line, where, trust.spec, outerDoc),
        };
      }
      const singleForm = single !== undefined ? buildStated(single) : undefined;
      const multiForms = single === undefined ? forms.map(buildStated) : undefined;
      return {
        host,
        ...(origin === undefined ? {} : { origin }),
        trust,
        global: globalName,
        ...(member === undefined ? {} : { member }),
        signature,
        ...(isValue ? { value: true } : {}),
        ...(isConstruct ? { construct: true } : {}),
        ...lowerings,
        ...(entryEffect === undefined ? {} : { effect: entryEffect }),
        ...(singleForm !== undefined
          ? {
              stated: needsResolver
                ? (library, view, iterator) => ({
                    ...singleForm,
                    params: singleForm.params.map(p => resolvePlaceholders(p, library, view, undefined, iterator)),
                    ...(singleForm.rest === undefined ? {} : { rest: resolvePlaceholders(singleForm.rest, library, view, undefined, iterator) }),
                    result: resolvePlaceholders(singleForm.result, library, view, undefined, iterator),
                  })
                : singleForm,
            }
          : multiForms !== undefined
            ? {
                forms: needsResolver
                  ? (library, view, iterator) => multiForms.map(f => ({
                      ...f,
                      params: f.params.map(p => resolvePlaceholders(p, library, view, undefined, iterator)),
                      ...(f.rest === undefined ? {} : { rest: resolvePlaceholders(f.rest, library, view, undefined, iterator) }),
                      result: resolvePlaceholders(f.result, library, view, undefined, iterator),
                    }))
                  : multiForms,
              }
            : {}),
        ...(defs.length === 0 ? {} : { definitions: defs }),
        ...this.buildMeta(first.doc, first.line, where, trust.spec, outerDoc),
      };
    });
  }

  private parseModule(modTrivia: string): ModuleEntry[] {
    this.expect(SyntaxKind.ModuleKeyword, "'module'");
    if (this.current() !== SyntaxKind.StringLiteral) this.fail("expected string module specifier");
    const rawModule = this.scanner.getTokenValue();
    this.next();
    const whereMod = `${this.fileName}:${rawModule}`;
    const modDoc = this.parseDoc(modTrivia, whereMod);
    const moduleName = rawModule.startsWith("node:") ? rawModule.slice(5) : rawModule;
    this.expect(SyntaxKind.OpenBraceToken, "'{'");
    const entries: ModuleEntry[] = [];

    const emitModFunc = (name: string, member: string | undefined, callable: ParsedCallable): void => {
      const where = `${this.fileName}:${rawModule}.${member ?? name}`;
      const reviewedList = multiTag(callable.doc, "reviewed");
      const [signature, ...alternatives] = reviewedList.length > 0 ? reviewedList : [callable.rawText];
      if (signature === undefined) throw Error(`${where}: missing signature`);
      const eff0 = buildEffect(callable.ret, callable.doc, where, null, true);
      const eff = attachBounds(eff0, callable.doc, undefined, callable.paramNames, callable.params, callable.rest, callable.ret.result, where, this.allDefinitions(), this.viewsUnion);
      const trust = trustFromDoc(callable.doc, where, [eff]);
      const lowering = parseLoweringTag(singleTag(callable.doc, "lowering", where), where);
      const binders = callable.typeParams
        .filter((p): p is Extract<ParsedTypeParam, { kind: "type" }> => p.kind === "type")
        .map(p => p.name);
      const promise = callable.ret.promise === null ? undefined
        : callable.ret.promise.kind === "guards"
          ? { param: callable.ret.promise.param, type: callable.ret.promise.type, kind: "guards" as const }
          : { param: callable.ret.promise.param, type: callable.ret.promise.type };
      const result: TypeTerm = callable.ret.promise === null
        ? callable.ret.result
        : callable.ret.promise.kind === "guards" ? atom("boolean") : atom("void");
      const allTerms = [...callable.params, ...(callable.rest === null ? [] : [callable.rest]), result,
        ...(promise === undefined ? [] : [promise.type])];
      const defs = collectDefinitions(allTerms, this.allDefinitions(), this.allCompanions());

      // Allow `@memberName a, b` to emit identical contract entries for aliased
      // members (e.g. `assert/strict`'s `equal`/`strictEqual`).
      const aliasMembersRaw = singleTag(callable.doc, "memberName", where);
      const targetMembers: (string | undefined)[] = aliasMembersRaw !== undefined
        ? aliasMembersRaw.split(/[,\s]+/).filter(Boolean)
        : [member];

      for (const m of targetMembers) {
        entries.push({
          trust,
          module: moduleName,
          name,
          ...(m === undefined ? {} : { member: m }),
          signature,
          ...(alternatives.length === 0 ? {} : { alternatives }),
          stated: {
            binders,
            params: callable.params,
            ...(callable.rest === null ? {} : { rest: callable.rest }),
            result,
          },
          ...(eff === undefined ? {} : { effect: eff }),
          ...(promise === undefined ? {} : { promise }),
          ...(lowering.lowering === undefined ? {} : { lowering: lowering.lowering }),
          ...(lowering.serialized === undefined ? {} : { serialized: lowering.serialized }),
          ...(defs.length === 0 ? {} : { definitions: defs }),
          ...this.buildMeta(callable.doc, callable.line, where, trust.spec, modDoc),
        });
      }
    };

    const deferredDefaultFns: { name: string; callable: ParsedCallable }[] = [];
    const deferredDefaultNs: { nsName: string; member: string; callable: ParsedCallable }[] = [];

    while (this.current() !== SyntaxKind.CloseBraceToken) {
      const trivia = this.triviaBefore();
      const start = this.scanner.getTokenStart();
      const hasExport = this.current() === SyntaxKind.ExportKeyword;
      if (hasExport) this.next();
      if (this.current() === SyntaxKind.DefaultKeyword) {
        this.next();
        if (this.current() === SyntaxKind.FunctionKeyword) {
          this.next();
          const callable = this.parseCallable([], `${this.fileName}:${rawModule}`, trivia, start);
          emitModFunc("default", undefined, callable);
        } else {
          const defaultName = this.takeName();
          this.expect(SyntaxKind.SemicolonToken, "';' after export default");
          for (const f of deferredDefaultFns) {
            if (f.name === defaultName) emitModFunc("default", undefined, f.callable);
          }
          for (const m of deferredDefaultNs) {
            if (m.nsName === defaultName) emitModFunc("default", m.member, m.callable);
          }
        }
      } else if (this.current() === SyntaxKind.NamespaceKeyword) {
        this.next();
        const nsName = this.takeName();
        this.expect(SyntaxKind.OpenBraceToken, "'{'");
        while (this.current() !== SyntaxKind.CloseBraceToken) {
          const mTrivia = this.triviaBefore();
          const mStart = this.scanner.getTokenStart();
          if (this.current() === SyntaxKind.ExportKeyword) this.next();
          this.expect(SyntaxKind.FunctionKeyword, "'function' in module namespace");
          const callable = this.parseCallable([], `${this.fileName}:${rawModule}`, mTrivia, mStart);
          if (hasExport) emitModFunc("default", callable.name, callable);
          else deferredDefaultNs.push({ nsName, member: callable.name, callable });
        }
        this.expect(SyntaxKind.CloseBraceToken, "'}'");
      } else if (this.current() === SyntaxKind.ConstKeyword) {
        const constLine = this.lineOf(start);
        this.next();
        const name = this.takeName();
        const where = `${this.fileName}:${rawModule}.${name}`;
        this.expect(SyntaxKind.ColonToken, "':' in module const");
        const { type } = this.parseType([], []);
        this.expect(SyntaxKind.SemicolonToken, "';' after module const");
        const doc = this.parseDoc(trivia, where);
        const reviewedList = multiTag(doc, "reviewed");
        const [signature, ...alternatives] = reviewedList;
        if (signature === undefined) throw Error(`${where}: module const requires @reviewed`);
        const trustEffects: readonly (CallEffect | undefined)[] = type.k === "function" ? [type.effect] : [undefined];
        const trust = trustFromDoc(doc, where, trustEffects);
        const defs = collectDefinitions([type], this.allDefinitions(), this.allCompanions());
        entries.push({
          trust,
          module: moduleName,
          name,
          signature,
          ...(alternatives.length === 0 ? {} : { alternatives }),
          constant: true,
          stated: { binders: [], params: [], result: type },
          ...(defs.length === 0 ? {} : { definitions: defs }),
          ...this.buildMeta(doc, constLine, where, trust.spec, modDoc),
        });
      } else {
        this.expect(SyntaxKind.FunctionKeyword, "'function'");
        const callable = this.parseCallable([], `${this.fileName}:${rawModule}`, trivia, start);
        if (hasExport) emitModFunc(callable.name, undefined, callable);
        else deferredDefaultFns.push({ name: callable.name, callable });
      }
    }
    this.expect(SyntaxKind.CloseBraceToken, "'}'");
    return entries;
  }

  /** Parse a member of an interface or object-type `declare const`:
   * property (`[readonly] name[?]: Type;`), construct signature (`new <...>(...): Ret;`),
   * call signature (`<...>(...): Ret;`), or method (`name<...>(...): Ret;`). */
  private parseMember(outerBinders: readonly string[], prefix: string, allowCallAndConstruct: boolean): ParsedCallable {
    const trivia = this.triviaBefore();
    const start = this.scanner.getTokenStart();

    if (allowCallAndConstruct && this.current() === SyntaxKind.NewKeyword) {
      this.next();
      return this.parseSignatureTail("$new", true, false, outerBinders, prefix, trivia, start);
    }
    if (allowCallAndConstruct && (this.current() === SyntaxKind.OpenParenToken || this.current() === SyntaxKind.LessThanToken)) {
      return this.parseSignatureTail("$call", false, true, outerBinders, prefix, trivia, start);
    }

    const isReadonly = this.current() === SyntaxKind.ReadonlyKeyword;
    if (isReadonly) this.next();

    const name = this.takePropertyName();
    if (this.current() === SyntaxKind.ColonToken || this.current() === SyntaxKind.QuestionToken) {
      const optional = this.current() === SyntaxKind.QuestionToken;
      if (optional) this.next();
      this.expect(SyntaxKind.ColonToken, `':' after property ${name}`);
      const { type, hasWrapper } = this.parseType(outerBinders, []);
      const end = this.scanner.getTokenEnd();
      this.expect(SyntaxKind.SemicolonToken, "';'");
      const rawText = this.text.slice(start, end).trim();
      const doc = this.parseDoc(trivia, `${prefix}.${name}`);
      return {
        name,
        isConstruct: false,
        isCall: false,
        isProperty: true,
        typeParams: [],
        explicitReceiver: null,
        paramNames: [],
        params: [],
        rest: null,
        ret: {
          result: type,
          frame: null,
          fresh: false,
          freshRegion: false,
          freshObject: false,
          freshBuffer: false,
          promise: null,
          resultAs: null,
          resultIsReceiver: false,
          hasWrapper,
        },
        doc,
        rawText,
        line: this.lineOf(start),
      };
    }

    if (isReadonly) this.fail(`unexpected 'readonly' before method ${name}`);
    return this.parseSignatureTail(name, false, false, outerBinders, prefix, trivia, start);
  }

  private parseCallable(
      outerBinders: readonly string[],
      prefix: string,
      givenTrivia?: string,
      givenStart?: number,
  ): ParsedCallable {
    const trivia = givenTrivia ?? this.triviaBefore();
    const start = givenStart ?? this.scanner.getTokenStart();
    const name = this.takePropertyName();
    return this.parseSignatureTail(name, false, false, outerBinders, prefix, trivia, start);
  }

  private parseSignatureTail(
      name: string,
      isConstruct: boolean,
      isCall: boolean,
      outerBinders: readonly string[],
      prefix: string,
      trivia: string,
      start: number,
  ): ParsedCallable {
    const where = `${prefix}.${name}`;
    const doc = this.parseDoc(trivia, where);
    const typeParams = this.parseTypeParams(outerBinders);
    const ownTypeBinders = typeParams.filter((p): p is Extract<ParsedTypeParam, { kind: "type" }> => p.kind === "type").map(p => p.name);
    const effectVars = typeParams.filter((p): p is Extract<ParsedTypeParam, { kind: "effect" }> => p.kind === "effect").map(p => p.name);
    const binders = [...ownTypeBinders, ...outerBinders];

    this.expect(SyntaxKind.OpenParenToken, "'('");
    let explicitReceiver: TypeTerm | null = null;
    const paramNames: string[] = [];
    const params: TypeTerm[] = [];
    let rest: TypeTerm | null = null;
    let hasWrapper = false;
    while (this.current() !== SyntaxKind.CloseParenToken) {
      const isRest = this.current() === SyntaxKind.DotDotDotToken;
      if (isRest) this.next();
      const paramName = this.takeName();
      const optional = this.current() === SyntaxKind.QuestionToken;
      if (optional) this.next();
      this.expect(SyntaxKind.ColonToken, `':' after parameter ${paramName}`);
      const parsed = this.parseType(binders, effectVars);
      if (parsed.hasWrapper) hasWrapper = true;
      if (paramName === "this" && !isRest && params.length === 0 && explicitReceiver === null) {
        explicitReceiver = parsed.type;
      } else if (isRest) {
        if (parsed.type.k !== "array") this.fail(`rest parameter ${paramName} must have an array type`);
        rest = parsed.type.element;
      } else {
        paramNames.push(paramName);
        params.push(optional ? optionalTerm(parsed.type) : parsed.type);
      }
      if (this.current() === SyntaxKind.CommaToken) this.next();
      else break;
    }
    this.expect(SyntaxKind.CloseParenToken, "')'");
    this.expect(SyntaxKind.ColonToken, "':' before return type");
    const ret = this.parseReturnType(binders, effectVars, paramNames);
    const end = this.scanner.getTokenEnd();
    this.expect(SyntaxKind.SemicolonToken, "';'");
    const rawText = this.text.slice(start, end).trim();
    return {
      name,
      isConstruct,
      isCall,
      isProperty: false,
      typeParams,
      explicitReceiver,
      paramNames,
      params,
      rest,
      ret: { ...ret, hasWrapper: ret.hasWrapper || hasWrapper },
      doc,
      rawText,
      line: this.lineOf(start),
    };
  }

  private parseReturnType(
      binders: readonly string[],
      effectVars: readonly string[],
      paramNames: readonly string[],
  ): ParsedReturn {
    if (this.isWord("Effects")) {
      this.next();
      this.expect(SyntaxKind.LessThanToken, "'<' after Effects");
      const frame = this.parseFrameArg(effectVars, paramNames);
      this.expect(SyntaxKind.CommaToken, "',' in Effects<P, T>");
      const inner = this.parseReturnPayload(binders, effectVars);
      this.expect(SyntaxKind.GreaterThanToken, "'>' closing Effects");
      return { ...inner, frame, hasWrapper: true };
    }
    return { ...this.parseReturnPayload(binders, effectVars), frame: null };
  }

  /** Parse the payload `T` of a return type (possibly wrapped in `Fresh<...>`,
   * `FreshRegion<...>`, `FreshObject<...>`, `FreshBuffer<...>`, `Guards<i, T>`,
   * `Asserts<i, T>`, `this`, or `Iterator`/`IterableIterator`/`NativeIterator`). */
  private parseReturnPayload(
      binders: readonly string[],
      effectVars: readonly string[],
  ): Omit<ParsedReturn, "frame"> {
    let fresh = false;
    let freshRegion = false;
    let freshObject = false;
    let freshBuffer = false;
    let hasWrapper = false;

    while (this.isWord("Fresh") || this.isWord("FreshRegion") || this.isWord("FreshObject") || this.isWord("FreshBuffer")) {
      const w = this.scanner.getTokenText();
      this.next();
      this.expect(SyntaxKind.LessThanToken, `'<' after ${w}`);
      const inner = this.parseReturnPayload(binders, effectVars);
      this.expect(SyntaxKind.GreaterThanToken, `'>' closing ${w}`);
      if (w === "Fresh") fresh = true;
      else if (w === "FreshRegion") { fresh = true; freshRegion = true; }
      else if (w === "FreshObject") freshObject = true;
      else freshBuffer = true;
      hasWrapper = true;
      return {
        ...inner,
        fresh: fresh || inner.fresh,
        freshRegion: freshRegion || inner.freshRegion,
        freshObject: freshObject || inner.freshObject,
        freshBuffer: freshBuffer || inner.freshBuffer,
        hasWrapper: true,
      };
    }

    if (this.isWord("Guards") || this.isWord("Asserts")) {
      const kind = this.scanner.getTokenText() === "Guards" ? "guards" as const : "asserts" as const;
      this.next();
      this.expect(SyntaxKind.LessThanToken, `'<' after ${kind}`);
      if (this.current() !== SyntaxKind.NumericLiteral) this.fail(`expected parameter index in ${kind}<index, T>`);
      const param = Number(this.scanner.getTokenText());
      this.next();
      this.expect(SyntaxKind.CommaToken, `',' in ${kind}<index, T>`);
      const target = this.parseType(binders, effectVars);
      this.expect(SyntaxKind.GreaterThanToken, `'>' closing ${kind}`);
      return {
        result: kind === "guards" ? atom("boolean") : atom("void"),
        fresh, freshRegion, freshObject, freshBuffer,
        promise: { kind, param, type: target.type },
        resultAs: null,
        resultIsReceiver: false,
        hasWrapper: true,
      };
    }

    if (this.current() === SyntaxKind.ThisKeyword) {
      this.next();
      return {
        result: { k: "self", span: spanZero },
        fresh, freshRegion, freshObject, freshBuffer,
        promise: null,
        resultAs: null,
        resultIsReceiver: true,
        hasWrapper,
      };
    }

    if (this.isWord("Iterator") || this.isWord("IterableIterator") || this.isWord("NativeIterator")) {
      const resultAs: ResultAs = this.isWord("Iterator") ? "Iterator"
        : this.isWord("IterableIterator") ? "IterableIterator"
        : "NativeIterator";
      this.next();
      this.expect(SyntaxKind.LessThanToken, `'<' after ${resultAs}`);
      const elem = this.parseType(binders, effectVars);
      const extraArgs: TypeTerm[] = [];
      while (resultAs !== "NativeIterator" && this.current() === SyntaxKind.CommaToken) {
        this.next();
        extraArgs.push(this.parseType(binders, effectVars).type);
      }
      this.expect(SyntaxKind.GreaterThanToken, `'>' closing ${resultAs}`);
      return {
        result: elem.type,
        fresh, freshRegion, freshObject, freshBuffer,
        promise: null,
        resultAs,
        ...(extraArgs.length ? { resultAsExtraArgs: extraArgs } : {}),
        resultIsReceiver: false,
        hasWrapper: true,
      };
    }

    const parsed = this.parseType(binders, effectVars);
    return {
      result: parsed.type,
      fresh, freshRegion, freshObject, freshBuffer,
      promise: null,
      resultAs: null,
      resultIsReceiver: false,
      hasWrapper: hasWrapper || parsed.hasWrapper,
    };
  }

  private parseFrameArg(effectVars: readonly string[], paramNames: readonly string[]): ParsedFrame {
    if (this.current() === SyntaxKind.Identifier) {
      const name = this.scanner.getTokenText();
      if (effectVars.includes(name)) {
        this.next();
        return { kind: "var", name, onThrow: false };
      }
      if (name === "Footprint") {
        this.next();
        return { kind: "closed", footprint: topFootprint, onThrow: false };
      }
      if (this.aliases.has(name)) {
        this.next();
        return this.frameFromAlias(name, paramNames);
      }
      this.fail(`unknown effect variable or footprint alias ${name}`);
    }
    return this.parseFrameLiteral(paramNames);
  }

  private frameFromAlias(name: string, paramNames: readonly string[]): Exclude<ParsedFrame, { kind: "var" }> {
    const term = this.aliases.get(name);
    if (
      term === undefined ||
      term.k !== "object" ||
      term.stringIndex !== null ||
      term.calls.length > 0 ||
      term.prototype !== undefined
    ) {
      this.fail(`footprint alias ${name} must be an object literal type`);
    }
    const entries: { key: string; value: string | true }[] = [];
    for (const f of term.fields) {
      if (typeof f.name !== "string") {
        this.fail(`footprint alias ${name} cannot have symbol-keyed fields`);
      }
      if (f.optional || f.readonly) {
        this.fail(`footprint alias ${name} field ${f.name} cannot be optional or readonly`);
      }
      if (f.type.k === "literal" && f.type.name === "true") {
        entries.push({ key: f.name, value: true });
      } else if (f.type.k === "literal" && f.type.name === "string") {
        entries.push({ key: f.name, value: f.type.text });
      } else {
        this.fail(`invalid value for ${f.name} in footprint alias ${name}`);
      }
    }
    return this.buildFrameFromEntries(entries, paramNames);
  }

  private parseFrameLiteral(paramNames: readonly string[]): Exclude<ParsedFrame, { kind: "var" }> {
    this.expect(SyntaxKind.OpenBraceToken, "'{' in Effects frame");
    const entries: { key: string; value: string | true }[] = [];
    while (this.current() !== SyntaxKind.CloseBraceToken) {
      let key: string;
      if (this.current() === SyntaxKind.StringLiteral) {
        key = this.scanner.getTokenValue();
        this.next();
      } else {
        key = this.takeName();
      }
      this.expect(SyntaxKind.ColonToken, `':' after frame key ${key}`);
      if (key === "onThrow") {
        this.expect(SyntaxKind.TrueKeyword, "'true' for onThrow");
        entries.push({ key, value: true });
      } else {
        if (this.current() !== SyntaxKind.StringLiteral) this.fail(`expected change string for ${key}`);
        entries.push({ key, value: this.scanner.getTokenValue() });
        this.next();
      }
      if (this.current() === SyntaxKind.SemicolonToken || this.current() === SyntaxKind.CommaToken) this.next();
    }
    this.expect(SyntaxKind.CloseBraceToken, "'}' closing Effects frame");
    return this.buildFrameFromEntries(entries, paramNames);
  }

  private buildFrameFromEntries(
      entries: readonly { readonly key: string; readonly value: string | true }[],
      paramNames: readonly string[],
  ): Exclude<ParsedFrame, { kind: "var" }> {
    let value: ClosedFootprint["value"] = "keep";
    let spine: SpineChange = "keep";
    let view: SpineChange | undefined;
    let onThrow = false;
    let receiverSpine = false;
    const regionEntries: FrameEntry[] = [];
    let hasClassKey = false;
    let viewBufferSlot: number | null = null;
    let allViewsWrite = false;

    for (const { key, value: raw } of entries) {
      if (key === "onThrow") {
        if (raw !== true) this.fail("'true' expected for onThrow");
        onThrow = true;
      } else {
        if (raw === true) this.fail(`expected change string for ${key}`);
        const change = parseChange(raw);
        if (change === null) this.fail(`invalid change for ${key}`);
        if (key === "values" || key === "fields") { value = onValue(change); hasClassKey = true; }
        else if (key === "spines") { spine = onSpine(change); hasClassKey = true; }
        else if (key === "views") { view = onSpine(change); hasClassKey = true; }
        else if (key === "else") { value = onValue(change); spine = onSpine(change); hasClassKey = true; }
        else if (key === "all-views") {
          if (change !== "grow") this.fail("all-views supports 'grow' only");
          allViewsWrite = true;
        } else if (key === "this[*]") {
          regionEntries.push({ region: { cells: { x: 0 } }, change });
        } else if (key === "this[#]") {
          if (change === "any") receiverSpine = true;
          else if (change === "extend") regionEntries.push(...receiverExtendFrame);
          else regionEntries.push({ region: { field: { x: 0, key: "[]" } }, change });
        } else if (key === "this.buffer") {
          if (change !== "grow") this.fail("this.buffer supports 'grow' only");
          viewBufferSlot = 0;
        } else if (key.endsWith(".buffer")) {
          if (change !== "grow") this.fail(`${key} supports 'grow' only`);
          const pName = key.slice(0, -".buffer".length);
          const idx = paramNames.indexOf(pName);
          if (idx < 0) this.fail(`unknown parameter ${pName} in frame key ${key}`);
          viewBufferSlot = idx + 1;
        } else if (key.startsWith("this.")) {
          const field = key.slice("this.".length);
          regionEntries.push({ region: { field: { x: 0, key: field } }, change });
        } else {
          this.fail(`unsupported Effects frame key ${key}`);
        }
      }
    }

    if (allViewsWrite) {
      return { kind: "frame", entries: viewWriteFrame, onThrow, receiverSpine };
    }
    if (viewBufferSlot !== null) {
      return { kind: "frame", entries: viewBufferWriteFrame(viewBufferSlot), onThrow, receiverSpine };
    }
    if (regionEntries.length > 0 || receiverSpine) {
      if (hasClassKey) this.fail("cannot mix closed class keys with receiver-scoped region keys in one Effects literal");
      return { kind: "frame", entries: regionEntries, onThrow, receiverSpine };
    }
    return {
      kind: "closed",
      footprint: view === undefined ? { value, spine } : { value, spine, view },
      onThrow,
    };
  }

  private parseType(binders: readonly string[], effectVars: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    return this.parseUnion(binders, effectVars);
  }

  private parseUnion(binders: readonly string[], effectVars: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    if (this.current() === SyntaxKind.BarToken) this.next();
    const first = this.parseIntersection(binders, effectVars);
    if (this.current() !== SyntaxKind.BarToken) return first;
    const parts: TypeTerm[] = [first.type];
    let hasWrapper = first.hasWrapper;
    while (this.current() === SyntaxKind.BarToken) {
      this.next();
      const next = this.parseIntersection(binders, effectVars);
      parts.push(next.type);
      if (next.hasWrapper) hasWrapper = true;
    }
    return { type: { k: "union", parts, span: spanZero }, hasWrapper };
  }

  private parseIntersection(binders: readonly string[], effectVars: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    const first = this.parsePrefix(binders, effectVars);
    if (this.current() !== SyntaxKind.AmpersandToken) return first;
    const parts: TypeTerm[] = [first.type];
    let hasWrapper = first.hasWrapper;
    while (this.current() === SyntaxKind.AmpersandToken) {
      this.next();
      const next = this.parsePrefix(binders, effectVars);
      parts.push(next.type);
      if (next.hasWrapper) hasWrapper = true;
    }
    return { type: { k: "intersection", parts, span: spanZero }, hasWrapper };
  }

  private parsePrefix(binders: readonly string[], effectVars: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    if (this.current() === SyntaxKind.ReadonlyKeyword) {
      this.next();
      const inner = this.parsePostfix(binders, effectVars);
      if (inner.type.k === "array" || inner.type.k === "tuple") {
        return { type: { ...inner.type, readonly: true }, hasWrapper: inner.hasWrapper };
      }
      this.fail("`readonly` applies to an array or tuple type");
    }
    return this.parsePostfix(binders, effectVars);
  }

  private parsePostfix(binders: readonly string[], effectVars: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    let cur = this.parsePrimary(binders, effectVars);
    while (this.current() === SyntaxKind.OpenBracketToken) {
      this.next();
      this.expect(SyntaxKind.CloseBracketToken, "']' in array type");
      cur = {
        type: { k: "array", presence: "readable", readonly: false, element: cur.type, span: spanZero },
        hasWrapper: cur.hasWrapper,
      };
    }
    return cur;
  }

  /** Look ahead past `get`/`set` to distinguish an accessor (`set font(v)`)
   * from a method named `get(...)` or `set(...)`. */
  private nextTokenIsAccessorName(): boolean {
    const savePos = this.scanner.getTokenEnd();
    const probe = createScanner(true, undefined, this.text.slice(savePos));
    const tok = probe.scan();
    return tok === SyntaxKind.Identifier || (tok >= SyntaxKind.FirstKeyword && tok <= SyntaxKind.LastKeyword);
  }

  /** Look ahead from `(` to distinguish a function type `(...) => R` from a
   * parenthesized type `(T)`. */
  private isFunctionTypeStart(): boolean {
    const savePos = this.scanner.getTokenStart();
    const probe = createScanner(true, undefined, this.text.slice(savePos));
    let tok = probe.scan(); // '('
    let depth = 0;
    while (tok !== SyntaxKind.EndOfFile) {
      if (tok === SyntaxKind.OpenParenToken) depth++;
      else if (tok === SyntaxKind.CloseParenToken) {
        depth--;
        if (depth === 0) {
          return probe.scan() === SyntaxKind.EqualsGreaterThanToken;
        }
      }
      tok = probe.scan();
    }
    return false;
  }

  private parseFunctionType(binders: readonly string[], effectVars: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    this.expect(SyntaxKind.OpenParenToken, "'(' in function type");
    let receiver: TypeTerm | null = null;
    const paramNames: string[] = [];
    const params: TypeTerm[] = [];
    let rest: TypeTerm | null = null;
    let hasWrapper = false;
    while (this.current() !== SyntaxKind.CloseParenToken) {
      const isRest = this.current() === SyntaxKind.DotDotDotToken;
      if (isRest) this.next();
      const paramName = this.takeName();
      const optional = this.current() === SyntaxKind.QuestionToken;
      if (optional) this.next();
      this.expect(SyntaxKind.ColonToken, `':' after parameter ${paramName}`);
      const parsed = this.parseType(binders, effectVars);
      if (parsed.hasWrapper) hasWrapper = true;
      if (paramName === "this" && !isRest && params.length === 0 && receiver === null) {
        receiver = parsed.type;
      } else if (isRest) {
        if (parsed.type.k !== "array") this.fail(`rest parameter ${paramName} must have an array type`);
        rest = parsed.type.element;
      } else {
        paramNames.push(paramName);
        params.push(optional ? optionalTerm(parsed.type) : parsed.type);
      }
      if (this.current() === SyntaxKind.CommaToken) this.next();
      else break;
    }
    this.expect(SyntaxKind.CloseParenToken, "')' in function type");
    this.expect(SyntaxKind.EqualsGreaterThanToken, "'=>' in function type");
    const ret = this.parseReturnType(binders, effectVars, paramNames);
    const emptyDoc: ParsedJsDoc = { tags: new Map(), requires: [], ensures: [] };
    const eff = buildEffect(ret, emptyDoc, this.fileName, null, false) ?? ordinaryEffect;
    const result = ret.promise !== null ? ret.promise.type : ret.result;
    return {
      type: {
        k: "function",
        effect: eff,
        receiver,
        params,
        rest,
        result,
        span: spanZero,
      },
      hasWrapper: hasWrapper || ret.hasWrapper,
    };
  }

  private parseTupleType(binders: readonly string[], effectVars: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    this.expect(SyntaxKind.OpenBracketToken, "'[' in tuple type");
    const required: TypeTerm[] = [];
    const optional: TypeTerm[] = [];
    let rest: TypeTerm | null = null;
    let hasWrapper = false;
    while (this.current() !== SyntaxKind.CloseBracketToken) {
      if (this.current() === SyntaxKind.DotDotDotToken) {
        this.next();
        const inner = this.parseType(binders, effectVars);
        if (inner.hasWrapper) hasWrapper = true;
        if (inner.type.k !== "array") this.fail("tuple rest element must be an array type");
        rest = inner.type.element;
      } else {
        const elem = this.parseType(binders, effectVars);
        if (elem.hasWrapper) hasWrapper = true;
        if (this.current() === SyntaxKind.QuestionToken) {
          this.next();
          optional.push(elem.type);
        } else {
          required.push(elem.type);
        }
      }
      if (this.current() === SyntaxKind.CommaToken) this.next();
      else break;
    }
    this.expect(SyntaxKind.CloseBracketToken, "']' closing tuple type");
    return {
      type: { k: "tuple", presence: "dense", readonly: false, required, optional, rest, span: spanZero },
      hasWrapper,
    };
  }

  private isIndexSignatureStart(): boolean {
    const savePos = this.scanner.getTokenEnd();
    const probe = createScanner(true, undefined, this.text.slice(savePos));
    const first = probe.scan();
    if (first !== SyntaxKind.Identifier && !(first >= SyntaxKind.FirstKeyword && first <= SyntaxKind.LastKeyword)) return false;
    return probe.scan() === SyntaxKind.ColonToken;
  }

  private parseObjectType(binders: readonly string[], effectVars: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    this.expect(SyntaxKind.OpenBraceToken, "'{' in object type");
    const fields: Field[] = [];
    const protoFields: Field[] = [];
    let stringIndex: { readonly: boolean; value: TypeTerm; span: [number, number] } | null = null;
    let hasWrapper = false;

    while (this.current() !== SyntaxKind.CloseBraceToken) {
      const trivia = this.triviaBefore();
      const doc = this.parseDoc(trivia, `${this.fileName}:object`);
      const isReadonly = this.current() === SyntaxKind.ReadonlyKeyword;
      if (isReadonly) this.next();

      // Index signature: `[k: string]: T;` (distinguished from computed key `[Sym]: T;`)
      if (this.current() === SyntaxKind.OpenBracketToken && this.isIndexSignatureStart()) {
        this.next();
        this.takeName(); // key name
        this.expect(SyntaxKind.ColonToken, "':' in index signature");
        this.expect(SyntaxKind.StringKeyword, "'string' in index signature");
        this.expect(SyntaxKind.CloseBracketToken, "']' in index signature");
        this.expect(SyntaxKind.ColonToken, "':' after index signature");
        const val = this.parseType(binders, effectVars);
        if (val.hasWrapper) hasWrapper = true;
        stringIndex = { readonly: isReadonly, value: val.type, span: spanZero };
        if (this.current() === SyntaxKind.SemicolonToken || this.current() === SyntaxKind.CommaToken) this.next();
        continue;
      }

      const name = this.takePropertyName();
      this.recordOpenReadTags(doc, name);
      if (this.current() === SyntaxKind.OpenParenToken) {
        // Method inside an object literal type (e.g. `Stats.isFile(): unknown`)
        this.next();
        const mParams: TypeTerm[] = [];
        let mRest: TypeTerm | null = null;
        const mParamNames: string[] = [];
        while (this.current() !== SyntaxKind.CloseParenToken) {
          const isRest = this.current() === SyntaxKind.DotDotDotToken;
          if (isRest) this.next();
          const pName = this.takeName();
          const opt = this.current() === SyntaxKind.QuestionToken;
          if (opt) this.next();
          this.expect(SyntaxKind.ColonToken, "':'");
          const pt = this.parseType(binders, effectVars);
          if (pt.hasWrapper) hasWrapper = true;
          if (isRest) {
            if (pt.type.k !== "array") this.fail("rest parameter must be an array type");
            mRest = pt.type.element;
          } else {
            mParamNames.push(pName);
            mParams.push(opt ? optionalTerm(pt.type) : pt.type);
          }
          if (this.current() === SyntaxKind.CommaToken) this.next();
          else break;
        }
        this.expect(SyntaxKind.CloseParenToken, "')'");
        this.expect(SyntaxKind.ColonToken, "':'");
        const ret = this.parseReturnType(binders, effectVars, mParamNames);
        const eff = buildEffect(ret, doc, `${this.fileName}:${name}`, null, false) ?? ordinaryEffect;
        const fnTerm: FunctionTerm = {
          k: "function",
          effect: eff,
          receiver: { k: "self", span: spanZero },
          params: mParams,
          rest: mRest,
          result: ret.resultIsReceiver ? { k: "self", span: spanZero } : ret.result,
          span: spanZero,
        };
        fields.push({ name, optional: false, readonly: true, type: fnTerm, span: spanZero });
        if (this.current() === SyntaxKind.SemicolonToken || this.current() === SyntaxKind.CommaToken) this.next();
        continue;
      }

      const optional = this.current() === SyntaxKind.QuestionToken;
      if (optional) this.next();
      this.expect(SyntaxKind.ColonToken, `':' after field ${name}`);
      const ft = this.parseType(binders, effectVars);
      if (ft.hasWrapper) hasWrapper = true;
      const field: Field = { name, optional, readonly: isReadonly, type: ft.type, span: spanZero };
      if (doc.tags.has("prototype")) protoFields.push(field);
      else fields.push(field);
      if (this.current() === SyntaxKind.SemicolonToken || this.current() === SyntaxKind.CommaToken) this.next();
    }
    this.expect(SyntaxKind.CloseBraceToken, "'}' closing object type");
    const prototype: TypeTerm | undefined = protoFields.length === 0 ? undefined
      : { k: "object", fields: protoFields, stringIndex: null, calls: [], span: spanZero };
    return {
      type: {
        k: "object",
        fields,
        stringIndex,
        calls: [],
        span: spanZero,
        ...(prototype === undefined ? {} : { prototype }),
      },
      hasWrapper,
    };
  }

  private parsePrimary(binders: readonly string[], effectVars: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    const t = this.current();
    if (t === SyntaxKind.OpenParenToken) {
      if (this.isFunctionTypeStart()) return this.parseFunctionType(binders, effectVars);
      this.next();
      const inner = this.parseType(binders, effectVars);
      this.expect(SyntaxKind.CloseParenToken, "')'");
      return inner;
    }
    if (t === SyntaxKind.OpenBracketToken) return this.parseTupleType(binders, effectVars);
    if (t === SyntaxKind.OpenBraceToken) return this.parseObjectType(binders, effectVars);
    if (t === SyntaxKind.StringKeyword) { this.next(); return { type: atom("string"), hasWrapper: false }; }
    if (t === SyntaxKind.NumberKeyword) { this.next(); return { type: atom("number"), hasWrapper: false }; }
    if (t === SyntaxKind.BooleanKeyword) { this.next(); return { type: atom("boolean"), hasWrapper: false }; }
    if (t === SyntaxKind.BigIntKeyword) { this.next(); return { type: atom("bigint"), hasWrapper: false }; }
    if (t === SyntaxKind.SymbolKeyword) { this.next(); return { type: atom("symbol"), hasWrapper: false }; }
    if (t === SyntaxKind.UndefinedKeyword) { this.next(); return { type: atom("undefined"), hasWrapper: false }; }
    if (t === SyntaxKind.NullKeyword) { this.next(); return { type: atom("null"), hasWrapper: false }; }
    if (t === SyntaxKind.VoidKeyword) { this.next(); return { type: atom("void"), hasWrapper: false }; }
    if (t === SyntaxKind.NeverKeyword) { this.next(); return { type: atom("never"), hasWrapper: false }; }
    if (t === SyntaxKind.UnknownKeyword) { this.next(); return { type: atom("unknown"), hasWrapper: false }; }
    if (t === SyntaxKind.ObjectKeyword) { this.next(); return { type: atom("object"), hasWrapper: false }; }
    if (t === SyntaxKind.ThisKeyword) { this.next(); return { type: { k: "self", span: spanZero }, hasWrapper: false }; }
    if (t === SyntaxKind.TrueKeyword) { this.next(); return { type: { k: "literal", name: "true", text: "true", span: spanZero }, hasWrapper: false }; }
    if (t === SyntaxKind.FalseKeyword) { this.next(); return { type: { k: "literal", name: "false", text: "false", span: spanZero }, hasWrapper: false }; }
    if (t === SyntaxKind.MinusToken) {
      this.next();
      if (this.current() !== SyntaxKind.NumericLiteral) this.fail("expected numeric literal after '-'");
      const text = `-${this.scanner.getTokenText()}`;
      this.next();
      return { type: { k: "literal", name: "number", text, span: spanZero }, hasWrapper: false };
    }
    if (t === SyntaxKind.NumericLiteral) {
      const text = this.scanner.getTokenText();
      this.next();
      return { type: { k: "literal", name: "number", text, span: spanZero }, hasWrapper: false };
    }
    if (t === SyntaxKind.StringLiteral) {
      const value = this.scanner.getTokenValue();
      this.next();
      return { type: { k: "literal", name: "string", text: value, span: spanZero }, hasWrapper: false };
    }
    if (t === SyntaxKind.Identifier) {
      const name = this.scanner.getTokenText();
      this.next();
      if (name === "Self") return { type: { k: "self", span: spanZero }, hasWrapper: true };
      if (name === "SafeInt") return { type: atom("safeInt"), hasWrapper: true };
      if (name === "NonHost") return { type: atom("nonHost"), hasWrapper: true };
      if (name === "NonHostObject") return { type: atom("nonHostObject"), hasWrapper: true };
      if (name === "Callable") return { type: { k: "callable", span: spanZero }, hasWrapper: true };
      if (name === "Dense" || name === "Sparse") {
        const presence: ArrayPresence = name === "Dense" ? "dense" : "sparse";
        this.expect(SyntaxKind.LessThanToken, `'<' after ${name}`);
        const inner = this.parseType(binders, effectVars);
        this.expect(SyntaxKind.GreaterThanToken, `'>' closing ${name}`);
        if (inner.type.k !== "array" && inner.type.k !== "tuple") this.fail(`\`${name}\` requires an array or tuple type`);
        return { type: { ...inner.type, presence }, hasWrapper: true };
      }
      if (name === "Exact") {
        this.expect(SyntaxKind.LessThanToken, "'<' after Exact");
        const inner = this.parseType(binders, effectVars);
        this.expect(SyntaxKind.GreaterThanToken, "'>' closing Exact");
        if (inner.type.k !== "object") this.fail("`Exact` requires an object type");
        return { type: { ...inner.type, exact: true }, hasWrapper: true };
      }
      if (name === "Array" || name === "ReadonlyArray") {
        this.expect(SyntaxKind.LessThanToken, `'<' after ${name}`);
        const elem = this.parseType(binders, effectVars);
        this.expect(SyntaxKind.GreaterThanToken, `'>' closing ${name}`);
        return {
          type: { k: "array", presence: "readable", readonly: name === "ReadonlyArray", element: elem.type, span: spanZero },
          hasWrapper: elem.hasWrapper,
        };
      }
      if (name === "NativeSetView" || name === "NativeMapView" || name === "SyncIterable" || name === "Promise" || name === "NativeIterator" || libraryTypeNames.has(name)) {
        const args: TypeTerm[] = [];
        let hasWrapper = true;
        if (this.current() === SyntaxKind.LessThanToken) {
          this.next();
          while (this.current() !== SyntaxKind.GreaterThanToken) {
            const a = this.parseType(binders, effectVars);
            args.push(a.type);
            if (a.hasWrapper) hasWrapper = true;
            if (this.current() === SyntaxKind.CommaToken) this.next();
            else break;
          }
          this.expect(SyntaxKind.GreaterThanToken, `'>' closing ${name}`);
        }
        const mod = name === "Promise" ? promisePlaceholderModule
          : (name === "NativeSetView" || name === "NativeMapView" || name === "SyncIterable") ? viewPlaceholderModule
          : name === "NativeIterator" ? iteratorPlaceholderModule
          : libPlaceholderModule;
        const target: DeclarationIdentity = { module: mod, name, span: spanZero };
        return {
          type: {
            k: "reference",
            args,
            span: spanZero,
            reference: { name, span: spanZero, arguments: args.map(() => spanZero), target },
          },
          hasWrapper,
        };
      }
      if (binders.includes(name)) return { type: { k: "binder", name, span: spanZero }, hasWrapper: false };
      const nominalId = this.nominalIdentities.get(name);
      if (nominalId !== undefined) {
        const args: TypeTerm[] = [];
        if (this.current() === SyntaxKind.LessThanToken) {
          this.next();
          while (this.current() !== SyntaxKind.GreaterThanToken) {
            args.push(this.parseType(binders, effectVars).type);
            if (this.current() === SyntaxKind.CommaToken) this.next();
            else break;
          }
          this.expect(SyntaxKind.GreaterThanToken, `'>' closing ${name}`);
        }
        return {
          type: {
            k: "reference",
            args,
            span: spanZero,
            reference: { name: nominalId.name, span: spanZero, arguments: args.map(() => spanZero), target: nominalId },
          },
          hasWrapper: true,
        };
      }
      const aliased = this.aliases.get(name);
      if (aliased !== undefined) return { type: aliased, hasWrapper: true };
      this.fail(`unsupported type name ${name}`);
    }
    this.fail("expected a type");
  }
}

/** Parse declarative foreign contracts from `.d.ts` source text. */
export function parseForeignContracts(text: string, fileName: string, options?: LoadOptions): ForeignContracts {
  return new ContractParser(text, fileName, options).parseFile();
}

/** Load declarative foreign contracts from a `.d.ts` file via `tools/files.mts`. */
export function loadForeignContracts(filePath: string, options?: LoadOptions): ForeignContracts {
  return parseForeignContracts(readBytes(filePath).toString("utf8"), filePath, options);
}

/** Load the primitive wrapper prototype contracts (`String`, `Number`, `BigInt`,
 * `Boolean`) from a declarative `.d.ts` file. */
export function loadPrimitiveContracts(filePath: string): Readonly<Record<string, readonly SpecEntry[]>> &
    Readonly<Record<PrimitiveKind, readonly SpecEntry[]>> {
  const { interfaces } = loadForeignContracts(filePath);
  const requireInterface = (name: string): readonly SpecEntry[] => {
    const entries = interfaces.get(name);
    if (entries === undefined) throw Error(`${filePath}: missing interface ${name}`);
    return entries;
  };
  return {
    string: requireInterface("String"),
    number: requireInterface("Number"),
    bigint: requireInterface("BigInt"),
    boolean: requireInterface("Boolean"),
  };
}

/** Load global contracts from a declarative `.d.ts` file. */
export function loadGlobalContracts(filePath: string, options?: LoadOptions): readonly GlobalEntry[] {
  return loadForeignContracts(filePath, options).globals;
}

/** Load Node module contracts from a declarative `.d.ts` file. */
export function loadModuleContracts(filePath: string, options?: LoadOptions): ForeignContracts {
  return loadForeignContracts(filePath, options);
}

/** Load stated library types, definitions, trust metadata, and host accessors
 * from a declarative `.d.ts` file. */
export function loadTypeContracts(filePath: string): ForeignContracts {
  return loadForeignContracts(filePath);
}

/** Load static intrinsic contracts from a declarative `.d.ts` file. */
export function loadIntrinsicContracts(filePath: string, options?: LoadOptions): readonly IntrinsicContract[] {
  return loadForeignContracts(filePath, options).intrinsics;
}

/** Parse all `@tag` entries from the last JSDoc block in `trivia`, validating
 * every tag name against `allowedTags`. */
function parseJsDocWith(trivia: string, where: string, allowedTags: ReadonlySet<string>): Map<string, string[]> {
  const tags = new Map<string, string[]>();
  const open = trivia.lastIndexOf("/**");
  const close = open < 0 ? -1 : trivia.indexOf("*/", open + 3);
  if (open < 0 || close < 0) return tags;
  const lines = trivia.slice(open + 3, close).split("\n").map(l => l.replace(/^\s*\*?\s?/, ""));
  let currentName: string | null = null;
  let currentLines: string[] = [];
  const flush = (): void => {
    if (currentName === null) return;
    const list = tags.get(currentName) ?? [];
    list.push(currentLines.join("\n").trim());
    tags.set(currentName, list);
    currentName = null;
    currentLines = [];
  };
  for (const line of lines) {
    const m = /^@(\w+)\b(.*)$/.exec(line.trim());
    if (m !== null) {
      flush();
      const name = m[1] ?? "";
      if (!allowedTags.has(name)) throw Error(`${where}: unknown contract tag @${name}`);
      currentName = name;
      currentLines = [(m[2] ?? "").trim()];
    } else if (currentName !== null) {
      currentLines.push(line);
    }
  }
  flush();
  return tags;
}

function singleMapTag(tags: ReadonlyMap<string, readonly string[]>, name: string, where: string): string | undefined {
  const values = tags.get(name);
  if (values === undefined || values.length === 0) return undefined;
  if (values.length > 1) throw Error(`${where}: duplicate @${name} tag`);
  return values[0];
}

function requireMapTag(tags: ReadonlyMap<string, readonly string[]>, name: string, where: string): string {
  const value = singleMapTag(tags, name, where);
  if (value === undefined || value.length === 0) throw Error(`${where}: missing required @${name} tag`);
  return value;
}

function multiMapTag(tags: ReadonlyMap<string, readonly string[]>, name: string): readonly string[] {
  return tags.get(name) ?? [];
}

/** Collect every `@openRead` and `@openReadReceiver` key declared across a
 * `.d.ts` contract file. Supports both explicit lists (`@openRead close, kill`)
 * and bare member-level tags (`/** @openRead *\/ close(): void;`). */
export function parseOpenReadKeys(
    text: string,
    fileName: string,
): { readonly audited: ReadonlySet<string>; readonly receiver: ReadonlySet<string> } {
  const audited = new Set<string>();
  const receiver = new Set<string>();
  const scan = createScanner(false, undefined, text);
  let lastDoc: string | null = null;
  let tok = scan.scan();
  while (tok !== SyntaxKind.EndOfFile) {
    if (tok === SyntaxKind.MultiLineCommentTrivia) {
      const comment = scan.getTokenText();
      if (comment.startsWith("/**")) lastDoc = comment;
      tok = scan.scan();
      continue;
    }
    if (tok === SyntaxKind.WhitespaceTrivia || tok === SyntaxKind.NewLineTrivia || tok === SyntaxKind.SingleLineCommentTrivia) {
      tok = scan.scan();
      continue;
    }
    if (lastDoc !== null) {
      const docText = lastDoc;
      lastDoc = null;
      if (docText.includes("@openRead")) {
        // Determine fallback member name if this JSDoc attaches directly to a member.
        let fallback: string | undefined;
        const probePos = scan.getTokenStart();
        const probe = createScanner(true, undefined, text.slice(probePos));
        let probeTok: SyntaxKind = probe.scan();
        if (probeTok === SyntaxKind.ReadonlyKeyword || probeTok === SyntaxKind.ExportKeyword || probeTok === SyntaxKind.DeclareKeyword) {
          probeTok = probe.scan();
        }
        if (probeTok === SyntaxKind.FunctionKeyword || probeTok === SyntaxKind.ConstKeyword) {
          probeTok = probe.scan();
        }
        if (probeTok === SyntaxKind.Identifier || (probeTok >= SyntaxKind.FirstKeyword && probeTok <= SyntaxKind.LastKeyword)) {
          fallback = probe.getTokenText();
        }
        const open = docText.indexOf("/**");
        const close = docText.lastIndexOf("*/");
        const lines = docText.slice(open + 3, close).split("\n").map(l => l.replace(/^\s*\*?\s?/, ""));
        for (const line of lines) {
          const m = /^@(openRead|openReadReceiver)\b(.*)$/.exec(line.trim());
          if (m === null) continue;
          const target = m[1] === "openReadReceiver" ? receiver : audited;
          const keys = splitTagKeys(m[2] ?? "");
          if (keys.length > 0) {
            for (const k of keys) target.add(k);
          } else if (fallback !== undefined) {
            target.add(fallback);
          } else {
            throw Error(`${fileName}: bare @${m[1]} requires a member name`);
          }
        }
      }
    }
    tok = scan.scan();
  }
  return { audited, receiver };
}

/** Load and union all `@openRead` and `@openReadReceiver` allowlist keys across
 * declarative `.d.ts` contract files via `tools/files.mts`. */
export function loadOpenReadKeys(
    filePaths: readonly string[],
): { readonly audited: ReadonlySet<string>; readonly receiver: ReadonlySet<string> } {
  const audited = new Set<string>();
  const receiver = new Set<string>();
  for (const filePath of filePaths) {
    const parsed = parseOpenReadKeys(readBytes(filePath).toString("utf8"), filePath);
    for (const k of parsed.audited) audited.add(k);
    for (const k of parsed.receiver) receiver.add(k);
  }
  return { audited, receiver };
}

/** Skip a balanced block (`{ ... }`), assuming the scanner is at `{`. */
function skipBalancedBraces(scan: Scanner): SyntaxKind {
  let depth = 0;
  let tok = scan.getToken();
  while (tok !== SyntaxKind.EndOfFile) {
    if (tok === SyntaxKind.OpenBraceToken) depth++;
    else if (tok === SyntaxKind.CloseBraceToken) {
      depth--;
      if (depth === 0) return scan.scan();
    }
    tok = scan.scan();
  }
  return tok;
}

/** Skip through the terminating `;` of a declaration. */
function skipToSemicolon(scan: Scanner): SyntaxKind {
  let tok = scan.getToken();
  while (tok !== SyntaxKind.EndOfFile && tok !== SyntaxKind.SemicolonToken) {
    if (tok === SyntaxKind.OpenBraceToken) tok = skipBalancedBraces(scan);
    else tok = scan.scan();
  }
  return tok === SyntaxKind.SemicolonToken ? scan.scan() : tok;
}

const hostOverlayTags = new Set([
  "hostPackage", "installation", "marker", "tag", "tableRules", "undefinedInputs",
  "hostNodeBuilders", "hostTypeRoots", "hostNodeList", "guardsEntry", "syncEntry",
  "openRead", "openReadReceiver",
  "hostEnum", "branded",
  "familyRoot", "omit", "footprint", "stableExcluded",
  "spec", "onThrow", "stores", "callsArgs", "passesOwnAllocations",
  "auditedShape", "bases", "from", "corrections", "kind",
  "nodeListMembers", "backing",
  "hostView", "request", "fresh", "table",
  "statedGuard", "auditedSync",
]);

export type HostViewMember = {
  readonly name: string;
  readonly text: string;
  readonly request?: true;
  readonly fresh?: true;
  readonly table?: true;
};

export type HostView = {
  readonly owner: string;
  readonly members: readonly HostViewMember[];
};

export type HostNodeListMember = {
  readonly name: string;
  readonly owner: string;
  readonly text: string;
  readonly backing: "getter" | "field";
  readonly contract: "number" | "boolean | undefined";
};

export type HostOverlayViewMember = {
  readonly name: string;
  readonly overloadIndex?: number;
  readonly signatureText?: string;
  readonly request?: true;
  readonly fresh?: true;
  readonly table?: true;
};

export type HostOverlayView = {
  readonly owner: string;
  readonly members: readonly HostOverlayViewMember[];
};

/** The human-authored overlay parsed from a host-family `.d.ts` file (e.g.
 * `tools/contracts/typescript.d.ts`), before combining with its machine-
 * generated `.audit.json` lockfile. */
export type HostFamilyOverlay = {
  readonly hostPackage: { readonly name: string; readonly version: string };
  readonly installationFrom: string;
  readonly marker: string;
  readonly tag: FamilyDescription["tag"];
  readonly tableRulesRaw: string;
  readonly undefinedInputs: readonly ("node" | "tag")[];
  readonly hostNodeBuilders: readonly string[];
  readonly hostTypeRoots: readonly string[];
  readonly hostNodeList: string;
  readonly guardsEntry: string;
  readonly syncEntry: string | null;
  readonly openReadKeys: ReadonlySet<string>;
  readonly receiverOpenReadKeys: ReadonlySet<string>;
  readonly hostEnums: readonly { readonly name: string; readonly file: string }[];
  readonly brandedTypes: readonly string[];
  readonly root: { readonly name: string; readonly form: "inheritance" };
  readonly omitted: readonly { readonly owner: string; readonly member: string; readonly why: "allocates" | "assigned" }[];
  readonly footprints: readonly { readonly owner: string; readonly member: string; readonly kind: "empty" | "callbacks"; readonly trust: BuiltinTrust }[];
  readonly stableExcluded: readonly { readonly owner: string; readonly member: string }[];
  readonly auditedShapes: readonly {
    readonly kind: string;
    readonly bases: readonly string[];
    readonly members: readonly { readonly owner: string; readonly member: string }[];
  }[];
  readonly corrections: readonly { readonly kind: string; readonly owner: string; readonly member: string }[];
  readonly hostNodeListMembers: readonly {
    readonly name: string;
    readonly owner: string;
    readonly backing: "getter" | "field";
    readonly contract: "number" | "boolean | undefined";
  }[];
  readonly hostViews: readonly HostOverlayView[];
  readonly statedGuards: readonly string[];
  readonly auditedSyncMethods: readonly { readonly owner: string; readonly name: string }[];
};

/** The machine-generated audit lockfile (`*.audit.json`, written and checked
 * by `dev/host-audit.mts`) pinning a host library's declaration digest, guard
 * table, upstream declaration texts, and runtime JS implementations. */
export type HostFamilyAudit = {
  readonly package: { readonly name: string; readonly version: string };
  readonly installation: { readonly from: string; readonly digest: string };
  readonly guards: GuardTable;
  readonly reviewed: {
    readonly familyRoot: string;
    readonly branded: Readonly<Record<string, string>>;
    readonly omitted: Readonly<Record<string, string>>;
    readonly nodeMethods: Readonly<Record<string, string>>;
    readonly stableExcluded: Readonly<Record<string, string>>;
    readonly auditedShapes: Readonly<Record<string, string>>;
    readonly corrections: Readonly<Record<string, string>>;
    readonly nodeListMembers: Readonly<Record<string, string>>;
    readonly hostViews: Readonly<Record<string, string | readonly string[]>>;
    readonly statedGuards: Readonly<Record<string, { readonly text: string; readonly implementation: string }>>;
    readonly auditedSyncMethods: Readonly<Record<string, string>>;
  };
};

export type HostFamilyContract = {
  readonly hostPackage: { readonly name: string; readonly version: string };
  readonly hostEnums: readonly { readonly name: string; readonly file: string }[];
  readonly family: FamilyDescription;
  readonly hostNodeBuilders: readonly string[];
  readonly hostTypeRoots: readonly string[];
  readonly brandedTypes: readonly { readonly name: string; readonly text: string }[];
  readonly hostViews: readonly HostView[];
  readonly statedGuards: readonly { readonly name: string; readonly text: string; readonly implementation: string }[];
  readonly auditedSyncMethods: readonly { readonly owner: string; readonly name: string; readonly implementation: string }[];
  readonly hostNodeList: string;
  readonly hostNodeListMembers: readonly HostNodeListMember[];
  readonly openReadKeys: ReadonlySet<string>;
  readonly receiverOpenReadKeys: ReadonlySet<string>;
};

function parseTableRulesSpec(raw: string, shapes: readonly AuditedShape[], where: string): FamilyRule[] {
  const rules: FamilyRule[] = [];
  const parts: string[] = [];
  let depth = 0;
  let start = 0;
  for (let i = 0; i < raw.length; i++) {
    const ch = raw[i];
    if (ch === "(") depth++;
    else if (ch === ")") depth--;
    else if (ch === "," && depth === 0) {
      parts.push(raw.slice(start, i).trim());
      start = i + 1;
    }
  }
  const tail = raw.slice(start).trim();
  if (tail.length > 0) parts.push(tail);
  for (const part of parts) {
    if (part === "literal") {
      rules.push({ rule: "literal" });
    } else if (part === "audited") {
      rules.push({ rule: "audited", shapes });
    } else if (part.startsWith("generic(") && part.endsWith(")")) {
      rules.push({ rule: "generic", declarations: splitTagKeys(part.slice("generic(".length, -1)) });
    } else if (part.startsWith("base(") && part.endsWith(")")) {
      const decl = part.slice("base(".length, -1).trim();
      if (!decl) throw Error(`${where}: base(...) requires a declaration name`);
      rules.push({ rule: "base", declaration: decl });
    } else {
      throw Error(`${where}: unknown table rule ${part}`);
    }
  }
  return rules;
}

/** Parse string-literal union keys inside `Pick<Target, "a" | "b">` or `"a" | "b"`. */
function parseStringLiteralUnion(scan: Scanner, stopAt: SyntaxKind, where: string): { keys: string[]; nextTok: SyntaxKind } {
  const keys: string[] = [];
  let tok = scan.getToken();
  while (tok !== SyntaxKind.EndOfFile && tok !== stopAt) {
    if (tok === SyntaxKind.BarToken) {
      tok = scan.scan();
      continue;
    }
    if (tok === SyntaxKind.StringLiteral) {
      keys.push(scan.getTokenValue());
      tok = scan.scan();
      continue;
    }
    throw Error(`${where}: expected string literal in union, got '${scan.getTokenText()}'`);
  }
  if (tok !== stopAt) throw Error(`${where}: unterminated string literal union`);
  return { keys, nextTok: scan.scan() };
}

/** Parse a `Pick<Target, "k1" | "k2">` expression, assuming the scanner is at `Pick`. */
function parsePickKeys(scan: Scanner, where: string): { keys: string[]; nextTok: SyntaxKind } {
  if (scan.getTokenText() !== "Pick") throw Error(`${where}: expected Pick<...>, got '${scan.getTokenText()}'`);
  let tok = scan.scan();
  if (tok !== SyntaxKind.LessThanToken) throw Error(`${where}: expected '<' after Pick`);
  tok = scan.scan();
  // Skip the target type argument (may be qualified or generic, e.g. `tsSync.Checker`) up to top-level `,`.
  let angle = 0;
  while (tok !== SyntaxKind.EndOfFile && !(tok === SyntaxKind.CommaToken && angle === 0)) {
    if (tok === SyntaxKind.LessThanToken) angle++;
    else if (tok === SyntaxKind.GreaterThanToken) angle--;
    tok = scan.scan();
  }
  if (tok !== SyntaxKind.CommaToken) throw Error(`${where}: expected ',' in Pick<Target, Keys>`);
  scan.scan();
  return parseStringLiteralUnion(scan, SyntaxKind.GreaterThanToken, where);
}

/** Infer a node-method's footprint kind and default `onThrow` from its return
 * type (`Effects<Callbacks, ...>` or `Effects<{ onThrow: true }, ...>`),
 * falling back to an explicit `@footprint` tag when present. */
function inferNodeMethodFootprint(
    typeText: string,
    tags: Map<string, string[]>,
    where: string,
): { kind: "empty" | "callbacks"; defaultOnThrow: string } {
  const explicit = singleMapTag(tags, "footprint", where);
  if (explicit !== undefined) {
    if (explicit !== "empty" && explicit !== "callbacks") {
      throw Error(`${where}: @footprint must be 'empty' or 'callbacks'`);
    }
    return { kind: explicit, defaultOnThrow: explicit === "empty" ? "footprint" : "top" };
  }
  const effectsMatch = /:\s*Effects<\s*([^,>]+)/.exec(typeText);
  if (effectsMatch && effectsMatch[1]) {
    const firstArg = effectsMatch[1].trim();
    if (firstArg === "Callbacks") return { kind: "callbacks", defaultOnThrow: "top" };
    if (firstArg.startsWith("{")) return { kind: "empty", defaultOnThrow: "footprint" };
  }
  throw Error(`${where}: node method requires Effects<Callbacks, ...>, Effects<{ onThrow: true }, ...>, or @footprint`);
}

/** Parse a human-authored host-family overlay `.d.ts` file (e.g.
 * `tools/contracts/typescript.d.ts`). */
export function parseHostFamilyOverlay(text: string, fileName: string): HostFamilyOverlay {
  const scan = createScanner(true, undefined, text);
  let tok = scan.scan();
  const triviaBefore = (): string => text.slice(scan.getTokenFullStart(), scan.getTokenStart());

  let hostPackage: { readonly name: string; readonly version: string } | null = null;
  let installationFrom: string | null = null;
  let marker: string | null = null;
  let tag: FamilyDescription["tag"] | null = null;
  let tableRulesRaw: string | null = null;
  let undefinedInputs: ("node" | "tag")[] = [];
  let hostNodeBuilders: string[] = [];
  let hostTypeRoots: string[] = [];
  let hostNodeList: string | null = null;
  let guardsEntry: string | null = null;
  let syncEntry: string | null = null;
  let root: { readonly name: string; readonly form: "inheritance" } | null = null;

  const hostEnums: { readonly name: string; readonly file: string }[] = [];
  const brandedTypes: string[] = [];
  const auditedShapes: {
    readonly kind: string;
    readonly bases: readonly string[];
    readonly members: readonly { readonly owner: string; readonly member: string }[];
  }[] = [];
  const corrections: { readonly kind: string; readonly owner: string; readonly member: string }[] = [];
  const omitted: { readonly owner: string; readonly member: string; readonly why: "allocates" | "assigned" }[] = [];
  const footprints: { readonly owner: string; readonly member: string; readonly kind: "empty" | "callbacks"; readonly trust: BuiltinTrust }[] = [];
  const stableExcluded: { readonly owner: string; readonly member: string }[] = [];
  const hostViews: HostOverlayView[] = [];
  const statedGuards: string[] = [];
  const auditedSyncMethods: { readonly owner: string; readonly name: string }[] = [];
  const hostNodeListMembers: {
    readonly name: string;
    readonly owner: string;
    readonly backing: "getter" | "field";
    readonly contract: "number" | "boolean | undefined";
  }[] = [];
  const openReadKeys = new Set<string>();
  const receiverOpenReadKeys = new Set<string>();

  const takeMemberDecl = (where: string): { name: string; tags: Map<string, string[]>; typeText: string } => {
    const mTrivia = triviaBefore();
    if (tok === SyntaxKind.ReadonlyKeyword) tok = scan.scan();
    const memberName = scan.getTokenText();
    const mWhere = `${where}.${memberName}`;
    const tags = parseJsDocWith(mTrivia, mWhere, hostOverlayTags);
    tok = scan.scan();
    if (tok === SyntaxKind.QuestionToken) tok = scan.scan();
    const typeStart = tok === SyntaxKind.ColonToken ? (tok = scan.scan(), scan.getTokenStart()) : scan.getTokenStart();
    let typeEnd = typeStart;
    while (tok !== SyntaxKind.EndOfFile && tok !== SyntaxKind.SemicolonToken) {
      if (tok === SyntaxKind.OpenBraceToken) {
        tok = skipBalancedBraces(scan);
        typeEnd = scan.getTokenFullStart();
      } else {
        typeEnd = scan.getTokenEnd();
        tok = scan.scan();
      }
    }
    const typeText = text.slice(typeStart, typeEnd).trim();
    if (tok === SyntaxKind.SemicolonToken) tok = scan.scan();
    return { name: memberName, tags, typeText };
  };

  while (tok !== SyntaxKind.EndOfFile) {
    const trivia = triviaBefore();
    if (tok === SyntaxKind.ImportKeyword) {
      tok = skipToSemicolon(scan);
      continue;
    }
    if (tok === SyntaxKind.ExportKeyword) {
      tok = scan.scan();
      if (tok === SyntaxKind.OpenBraceToken) {
        const where = `${fileName}:header`;
        const tags = parseJsDocWith(trivia, where, hostOverlayTags);
        const pkgRaw = requireMapTag(tags, "hostPackage", where);
        const atIdx = pkgRaw.lastIndexOf("@");
        if (atIdx <= 0) throw Error(`${where}: @hostPackage requires '<name>@<version>'`);
        hostPackage = { name: pkgRaw.slice(0, atIdx), version: pkgRaw.slice(atIdx + 1) };
        const instRaw = requireMapTag(tags, "installation", where).trim();
        if (!instRaw || /\s/.test(instRaw)) {
          throw Error(`${where}: @installation requires '<from>' (the digest lives in the .audit.json lockfile)`);
        }
        installationFrom = instRaw;
        marker = requireMapTag(tags, "marker", where);
        const tagParts = requireMapTag(tags, "tag", where).split(":");
        if (tagParts.length !== 3 || !tagParts[0] || (tagParts[1] !== "number" && tagParts[1] !== "string") || !tagParts[2]) {
          throw Error(`${where}: @tag requires '<field>:<number|string>:<EnumName>'`);
        }
        tag = { field: tagParts[0], primitive: tagParts[1], constants: { enum: tagParts[2] } };
        tableRulesRaw = requireMapTag(tags, "tableRules", where);
        const undefRaw = singleMapTag(tags, "undefinedInputs", where);
        if (undefRaw !== undefined) {
          undefinedInputs = splitTagKeys(undefRaw).map(k => {
            if (k !== "node" && k !== "tag") throw Error(`${where}: @undefinedInputs must be 'node' or 'tag'`);
            return k;
          });
        }
        const buildersRaw = singleMapTag(tags, "hostNodeBuilders", where);
        if (buildersRaw !== undefined) hostNodeBuilders = splitTagKeys(buildersRaw);
        const rootsRaw = singleMapTag(tags, "hostTypeRoots", where);
        if (rootsRaw !== undefined) hostTypeRoots = splitTagKeys(rootsRaw);
        hostNodeList = singleMapTag(tags, "hostNodeList", where) ?? "";
        guardsEntry = requireMapTag(tags, "guardsEntry", where);
        syncEntry = singleMapTag(tags, "syncEntry", where) ?? null;
        for (const raw of multiMapTag(tags, "openRead")) {
          for (const k of splitTagKeys(raw)) openReadKeys.add(k);
        }
        for (const raw of multiMapTag(tags, "openReadReceiver")) {
          for (const k of splitTagKeys(raw)) receiverOpenReadKeys.add(k);
        }
        tok = skipToSemicolon(scan);
        continue;
      }
      // `export type ...` or `export interface ...` falls through to below.
    }
    if (tok === SyntaxKind.DeclareKeyword) {
      tok = scan.scan();
      if (tok === SyntaxKind.NamespaceKeyword) {
        tok = scan.scan();
        const nsName = scan.getTokenText();
        const whereNs = `${fileName}:${nsName}`;
        const nsTags = parseJsDocWith(trivia, whereNs, hostOverlayTags);
        if (!nsTags.has("corrections")) {
          throw Error(`${whereNs}: declare namespace in host-family overlay requires @corrections`);
        }
        tok = scan.scan();
        if (tok !== SyntaxKind.OpenBraceToken) throw Error(`${whereNs}: expected '{' in @corrections namespace`);
        tok = scan.scan();
        while (tok !== SyntaxKind.CloseBraceToken && tok !== SyntaxKind.EndOfFile) {
          if (tok !== SyntaxKind.InterfaceKeyword) throw Error(`${whereNs}: expected 'interface' in @corrections namespace`);
          tok = scan.scan();
          const kindName = scan.getTokenText();
          const whereKind = `${whereNs}.${kindName}`;
          tok = scan.scan();
          if (tok !== SyntaxKind.OpenBraceToken) throw Error(`${whereKind}: expected '{'`);
          tok = scan.scan();
          while (tok !== SyntaxKind.CloseBraceToken && tok !== SyntaxKind.EndOfFile) {
            const m = takeMemberDecl(whereKind);
            const mWhere = `${whereKind}.${m.name}`;
            corrections.push({
              kind: singleMapTag(m.tags, "kind", mWhere) ?? kindName,
              owner: requireMapTag(m.tags, "from", mWhere),
              member: m.name,
            });
          }
          if (tok === SyntaxKind.CloseBraceToken) tok = scan.scan();
        }
        if (tok === SyntaxKind.CloseBraceToken) tok = scan.scan();
        continue;
      }
      if (tok === SyntaxKind.EnumKeyword) {
        tok = scan.scan();
        const name = scan.getTokenText();
        const where = `${fileName}:${name}`;
        const tags = parseJsDocWith(trivia, where, hostOverlayTags);
        const file = requireMapTag(tags, "hostEnum", where);
        hostEnums.push({ name, file });
        tok = scan.scan();
        if (tok === SyntaxKind.OpenBraceToken) tok = skipBalancedBraces(scan);
        continue;
      }
      if (tok === SyntaxKind.FunctionKeyword) {
        tok = scan.scan();
        const name = scan.getTokenText();
        const where = `${fileName}:${name}`;
        const tags = parseJsDocWith(trivia, where, hostOverlayTags);
        if (!tags.has("statedGuard")) throw Error(`${where}: declare function in host-family overlay requires @statedGuard`);
        statedGuards.push(name);
        tok = skipToSemicolon(scan);
        continue;
      }
      throw Error(`${fileName}: unsupported 'declare' statement in host-family overlay`);
    }
    if (tok === SyntaxKind.TypeKeyword) {
      tok = scan.scan();
      const aliasName = scan.getTokenText();
      const where = `${fileName}:${aliasName}`;
      const tags = parseJsDocWith(trivia, where, hostOverlayTags);
      tok = scan.scan();
      if (tok !== SyntaxKind.EqualsToken) throw Error(`${where}: expected '=' in type alias`);
      tok = scan.scan();
      if (tags.has("hostEnum")) {
        const file = requireMapTag(tags, "hostEnum", where);
        // RHS is `ns.EnumName` or `EnumName`: take the rightmost identifier before `;`.
        let enumName = "";
        while (tok !== SyntaxKind.EndOfFile && tok !== SyntaxKind.SemicolonToken) {
          if (tok === SyntaxKind.Identifier) enumName = scan.getTokenText();
          tok = scan.scan();
        }
        if (!enumName) throw Error(`${where}: @hostEnum type alias must name an enum`);
        hostEnums.push({ name: enumName, file });
        if (tok === SyntaxKind.SemicolonToken) tok = scan.scan();
        continue;
      }
      if (tags.has("branded")) {
        brandedTypes.push(aliasName);
        tok = skipToSemicolon(scan);
        continue;
      }
      if (tags.has("auditedSync")) {
        const owner = requireMapTag(tags, "auditedSync", where);
        const { keys, nextTok } = parseStringLiteralUnion(scan, SyntaxKind.SemicolonToken, where);
        for (const name of keys) auditedSyncMethods.push({ owner, name });
        tok = nextTok;
        continue;
      }
      if (tags.has("hostView")) {
        const owner = requireMapTag(tags, "hostView", where);
        const members: HostOverlayViewMember[] = [];
        const seenCounts = new Map<string, number>();
        while (tok !== SyntaxKind.EndOfFile && tok !== SyntaxKind.SemicolonToken) {
          if (tok === SyntaxKind.AmpersandToken) {
            tok = scan.scan();
            continue;
          }
          if (tok === SyntaxKind.OpenBraceToken) {
            tok = scan.scan();
            while (tok !== SyntaxKind.CloseBraceToken && tok !== SyntaxKind.EndOfFile) {
              const m = takeMemberDecl(where);
              const count = seenCounts.get(m.name) ?? 0;
              seenCounts.set(m.name, count + 1);
              members.push({
                name: m.name,
                overloadIndex: count,
                signatureText: m.typeText,
                ...(m.tags.has("request") ? { request: true } : {}),
                ...(m.tags.has("fresh") ? { fresh: true } : {}),
                ...(m.tags.has("table") ? { table: true } : {}),
              });
            }
            if (tok === SyntaxKind.CloseBraceToken) tok = scan.scan();
            continue;
          }
          const head = scan.getTokenText();
          if (head === "Pick") {
            const { keys, nextTok } = parsePickKeys(scan, where);
            for (const name of keys) {
              seenCounts.set(name, (seenCounts.get(name) ?? 0) + 1);
              members.push({ name });
            }
            tok = nextTok;
            continue;
          }
          if (head === "HostRequests" || head === "HostTables") {
            tok = scan.scan();
            if (tok !== SyntaxKind.LessThanToken) throw Error(`${where}: expected '<' after ${head}`);
            tok = scan.scan();
            const { keys, nextTok } = parsePickKeys(scan, `${where}:${head}`);
            tok = nextTok;
            if (tok !== SyntaxKind.GreaterThanToken) throw Error(`${where}: expected '>' closing ${head}`);
            tok = scan.scan();
            for (const name of keys) {
              seenCounts.set(name, (seenCounts.get(name) ?? 0) + 1);
              members.push({
                name,
                request: true,
                ...(head === "HostTables" ? { table: true } : {}),
              });
            }
            continue;
          }
          throw Error(`${where}: unsupported @hostView term '${head}'`);
        }
        // Only retain overloadIndex for names that actually appear more than once.
        const finalized: HostOverlayViewMember[] = members.map((m): HostOverlayViewMember =>
          (seenCounts.get(m.name) ?? 0) > 1
            ? m
            : {
                name: m.name,
                ...(m.signatureText !== undefined ? { signatureText: m.signatureText } : {}),
                ...(m.request ? { request: true } : {}),
                ...(m.fresh ? { fresh: true } : {}),
                ...(m.table ? { table: true } : {}),
              },
        );
        hostViews.push({ owner, members: finalized });
        if (tok === SyntaxKind.SemicolonToken) tok = scan.scan();
        continue;
      }
      throw Error(`${where}: type alias in host-family overlay requires @hostEnum, @branded, @hostView, or @auditedSync`);
    }
    if (tok === SyntaxKind.InterfaceKeyword) {
      tok = scan.scan();
      const ifaceName = scan.getTokenText();
      const where = `${fileName}:${ifaceName}`;
      const ifaceTags = parseJsDocWith(trivia, where, hostOverlayTags);
      tok = scan.scan();
      while (tok !== SyntaxKind.OpenBraceToken && tok !== SyntaxKind.EndOfFile) tok = scan.scan();
      if (tok !== SyntaxKind.OpenBraceToken) throw Error(`${where}: expected '{' in interface`);
      tok = scan.scan();

      if (ifaceTags.has("familyRoot")) {
        const form = requireMapTag(ifaceTags, "familyRoot", where);
        if (form !== "inheritance") throw Error(`${where}: @familyRoot must be 'inheritance'`);
        root = { name: ifaceName, form };
      }

      if (ifaceTags.has("auditedShape")) {
        const kind = requireMapTag(ifaceTags, "auditedShape", where);
        const bases = splitTagKeys(requireMapTag(ifaceTags, "bases", where));
        const members: { owner: string; member: string }[] = [];
        while (tok !== SyntaxKind.CloseBraceToken && tok !== SyntaxKind.EndOfFile) {
          const m = takeMemberDecl(where);
          members.push({ owner: requireMapTag(m.tags, "from", `${where}.${m.name}`), member: m.name });
        }
        auditedShapes.push({ kind, bases, members });
        if (tok === SyntaxKind.CloseBraceToken) tok = scan.scan();
        continue;
      }

      if (ifaceTags.has("nodeListMembers")) {
        while (tok !== SyntaxKind.CloseBraceToken && tok !== SyntaxKind.EndOfFile) {
          const m = takeMemberDecl(where);
          const mWhere = `${where}.${m.name}`;
          const backing = requireMapTag(m.tags, "backing", mWhere);
          if (backing !== "getter" && backing !== "field") throw Error(`${mWhere}: @backing must be 'getter' or 'field'`);
          if (m.typeText !== "number" && m.typeText !== "boolean | undefined") {
            throw Error(`${mWhere}: @nodeListMembers contract must be 'number' or 'boolean | undefined', got ${m.typeText}`);
          }
          hostNodeListMembers.push({
            name: m.name,
            owner: requireMapTag(m.tags, "from", mWhere),
            backing,
            contract: m.typeText,
          });
        }
        if (tok === SyntaxKind.CloseBraceToken) tok = scan.scan();
        continue;
      }

      if (ifaceTags.has("hostView")) {
        const members: HostOverlayViewMember[] = [];
        const seenCounts = new Map<string, number>();
        while (tok !== SyntaxKind.CloseBraceToken && tok !== SyntaxKind.EndOfFile) {
          const m = takeMemberDecl(where);
          const count = seenCounts.get(m.name) ?? 0;
          seenCounts.set(m.name, count + 1);
          members.push({
            name: m.name,
            overloadIndex: count,
            ...(m.tags.has("request") ? { request: true } : {}),
            ...(m.tags.has("fresh") ? { fresh: true } : {}),
            ...(m.tags.has("table") ? { table: true } : {}),
          });
        }
        const finalized: HostOverlayViewMember[] = members.map((m): HostOverlayViewMember =>
          (seenCounts.get(m.name) ?? 0) > 1
            ? m
            : { name: m.name, ...(m.request ? { request: true } : {}), ...(m.fresh ? { fresh: true } : {}), ...(m.table ? { table: true } : {}) },
        );
        hostViews.push({ owner: ifaceName, members: finalized });
        if (tok === SyntaxKind.CloseBraceToken) tok = scan.scan();
        continue;
      }

      // Ordinary family interface block (`Node`, `SourceFile`, ...): collects
      // `@omit`, node-method footprints (`Effects<...>`), and `@stableExcluded`.
      while (tok !== SyntaxKind.CloseBraceToken && tok !== SyntaxKind.EndOfFile) {
        const m = takeMemberDecl(where);
        const mWhere = `${where}.${m.name}`;
        const omitWhy = singleMapTag(m.tags, "omit", mWhere);
        if (omitWhy !== undefined) {
          if (omitWhy !== "allocates" && omitWhy !== "assigned") {
            throw Error(`${mWhere}: @omit must be 'allocates' or 'assigned'`);
          }
          omitted.push({ owner: ifaceName, member: m.name, why: omitWhy });
          continue;
        }
        if (m.tags.has("stableExcluded")) {
          stableExcluded.push({ owner: ifaceName, member: m.name });
          continue;
        }
        if (m.tags.has("spec") || m.tags.has("footprint")) {
          const { kind: fpKind, defaultOnThrow } = inferNodeMethodFootprint(m.typeText, m.tags, mWhere);
          const spec = requireMapTag(m.tags, "spec", mWhere);
          const onThrowRaw = singleMapTag(m.tags, "onThrow", mWhere) ?? defaultOnThrow;
          const storesRaw = singleMapTag(m.tags, "stores", mWhere) ?? "operands";
          const callsArgsRaw = singleMapTag(m.tags, "callsArgs", mWhere) ?? "during";
          const passesOwnAllocations = m.tags.has("passesOwnAllocations");
          const effects = fpKind === "empty"
            ? [footprintEffect(emptyFootprint, { onThrow: true })]
            : closedFootprints.map(f => footprintEffect(f));
          const trust = checkTrust(mWhere, {
            onThrow: onThrowRaw,
            stores: storesRaw,
            callsArgs: callsArgsRaw,
            passesOwnAllocations,
            spec,
          }, effects);
          footprints.push({ owner: ifaceName, member: m.name, kind: fpKind, trust });
          continue;
        }
        throw Error(`${mWhere}: interface member in host-family overlay requires @omit, @spec/Effects<...>, or @stableExcluded`);
      }
      if (tok === SyntaxKind.CloseBraceToken) tok = scan.scan();
      continue;
    }
    throw Error(`${fileName}: unsupported top-level token in host-family overlay (${scan.getTokenText()})`);
  }

  if (!hostPackage || !installationFrom || !marker || !root || !tag || tableRulesRaw === null || !guardsEntry) {
    throw Error(`${fileName}: host-family overlay is missing required header or @familyRoot metadata`);
  }
  return {
    hostPackage,
    installationFrom,
    marker,
    tag,
    tableRulesRaw,
    undefinedInputs,
    hostNodeBuilders,
    hostTypeRoots,
    hostNodeList: hostNodeList ?? "",
    guardsEntry,
    syncEntry,
    openReadKeys,
    receiverOpenReadKeys,
    hostEnums,
    brandedTypes,
    root,
    omitted,
    footprints,
    stableExcluded,
    auditedShapes,
    corrections,
    hostNodeListMembers,
    hostViews,
    statedGuards,
    auditedSyncMethods,
  };
}

/** Load a human-authored host-family overlay `.d.ts` via `tools/files.mts`. */
export function loadHostFamilyOverlay(filePath: string): HostFamilyOverlay {
  return parseHostFamilyOverlay(readBytes(filePath).toString("utf8"), filePath);
}

// ── Strict JSON decoder for host-family audit lockfiles (`*.audit.json`) ────

function auditRecord(value: unknown, where: string): Record<string, unknown> {
  if (typeof value !== "object" || value === null || Array.isArray(value)) {
    throw Error(`${where}: expected JSON object`);
  }
  const out: Record<string, unknown> = {};
  for (const [k, v] of Object.entries(value)) out[k] = v;
  return out;
}

function auditExactKeys(obj: Record<string, unknown>, keys: readonly string[], where: string): void {
  const allowed = new Set(keys);
  for (const k of Object.keys(obj)) {
    if (!allowed.has(k)) throw Error(`${where}: unexpected field '${k}'`);
  }
  for (const k of keys) {
    if (!(k in obj)) throw Error(`${where}: missing field '${k}'`);
  }
}

function auditString(value: unknown, where: string): string {
  if (typeof value !== "string") throw Error(`${where}: expected string`);
  return value;
}

function auditStringArray(value: unknown, where: string): string[] {
  if (!Array.isArray(value)) throw Error(`${where}: expected string array`);
  return value.map((v, i) => auditString(v, `${where}[${i}]`));
}

function auditStringMap(value: unknown, where: string): Record<string, string> {
  const rec = auditRecord(value, where);
  const out: Record<string, string> = {};
  for (const [k, v] of Object.entries(rec)) out[k] = auditString(v, `${where}.${k}`);
  return out;
}

function auditStringPairs(value: unknown, where: string): (readonly [string, string])[] {
  if (!Array.isArray(value)) throw Error(`${where}: expected [string, string][]`);
  return value.map((item, i) => {
    if (!Array.isArray(item) || item.length !== 2) throw Error(`${where}[${i}]: expected [string, string]`);
    return [auditString(item[0], `${where}[${i}][0]`), auditString(item[1], `${where}[${i}][1]`)] as const;
  });
}

function decodeAuditGuardTable(value: unknown, where: string): GuardTable {
  const obj = auditRecord(value, where);
  auditExactKeys(obj, ["entryPoint", "conditions", "entryModule", "closure", "helpers", "guards", "excluded"], where);
  const closureObj = auditRecord(obj["closure"], `${where}.closure`);
  auditExactKeys(closureObj, ["files", "edges"], `${where}.closure`);
  const files = auditStringMap(closureObj["files"], `${where}.closure.files`);
  const rawEdges = closureObj["edges"];
  if (!Array.isArray(rawEdges)) throw Error(`${where}.closure.edges: expected array`);
  const edges: GuardClosure["edges"][number][] = rawEdges.map((e, i) => {
    const eWhere = `${where}.closure.edges[${i}]`;
    if (!Array.isArray(e) || e.length !== 6) throw Error(`${eWhere}: expected 6-tuple`);
    const kind = auditString(e[5], `${eWhere}[5]`);
    if (kind !== "import" && kind !== "export") throw Error(`${eWhere}[5]: expected 'import' or 'export'`);
    return [
      auditString(e[0], `${eWhere}[0]`),
      auditString(e[1], `${eWhere}[1]`),
      auditString(e[2], `${eWhere}[2]`),
      auditString(e[3], `${eWhere}[3]`),
      auditStringPairs(e[4], `${eWhere}[4]`),
      kind,
    ];
  });
  const rawGuards = obj["guards"];
  if (!Array.isArray(rawGuards)) throw Error(`${where}.guards: expected array`);
  const guards: GuardEntry[] = rawGuards.map((g, i) => {
    const gWhere = `${where}.guards[${i}]`;
    const gObj = auditRecord(g, gWhere);
    auditExactKeys(gObj, ["name", "kind", "domain", "tags", "onUndefined", "module", "helpers", "edges", "text"], gWhere);
    const kind = auditString(gObj["kind"], `${gWhere}.kind`);
    if (kind !== "node" && kind !== "tag") throw Error(`${gWhere}.kind: expected 'node' or 'tag'`);
    const onUndef = auditString(gObj["onUndefined"], `${gWhere}.onUndefined`);
    if (onUndef !== "unadmitted" && onUndef !== "throws" && onUndef !== "false") {
      throw Error(`${gWhere}.onUndefined: expected 'unadmitted', 'throws', or 'false'`);
    }
    const onUndefined: GuardUndefined = onUndef;
    const rawGEdges = gObj["edges"];
    if (!Array.isArray(rawGEdges)) throw Error(`${gWhere}.edges: expected array`);
    const gEdges: (readonly [string, string, string, string])[] = rawGEdges.map((e, j) => {
      const ew = `${gWhere}.edges[${j}]`;
      if (!Array.isArray(e) || e.length !== 4) throw Error(`${ew}: expected 4-tuple`);
      return [
        auditString(e[0], `${ew}[0]`),
        auditString(e[1], `${ew}[1]`),
        auditString(e[2], `${ew}[2]`),
        auditString(e[3], `${ew}[3]`),
      ];
    });
    return {
      name: auditString(gObj["name"], `${gWhere}.name`),
      kind,
      domain: auditString(gObj["domain"], `${gWhere}.domain`),
      tags: auditStringArray(gObj["tags"], `${gWhere}.tags`),
      onUndefined,
      module: auditString(gObj["module"], `${gWhere}.module`),
      helpers: auditStringArray(gObj["helpers"], `${gWhere}.helpers`),
      edges: gEdges,
      text: auditString(gObj["text"], `${gWhere}.text`),
    };
  });
  return {
    entryPoint: auditString(obj["entryPoint"], `${where}.entryPoint`),
    conditions: auditStringArray(obj["conditions"], `${where}.conditions`),
    entryModule: auditString(obj["entryModule"], `${where}.entryModule`),
    closure: { files, edges },
    helpers: auditStringPairs(obj["helpers"], `${where}.helpers`),
    guards,
    excluded: auditStringPairs(obj["excluded"], `${where}.excluded`),
  };
}

/** Parse and strictly validate a machine-generated host-family audit lockfile
 * (`*.audit.json`). */
export function parseHostFamilyAudit(text: string, fileName: string): HostFamilyAudit {
  const parsed: unknown = JSON.parse(text);
  const root = auditRecord(parsed, fileName);
  auditExactKeys(root, ["package", "installation", "guards", "reviewed"], fileName);

  const pkg = auditRecord(root["package"], `${fileName}.package`);
  auditExactKeys(pkg, ["name", "version"], `${fileName}.package`);
  const inst = auditRecord(root["installation"], `${fileName}.installation`);
  auditExactKeys(inst, ["from", "digest"], `${fileName}.installation`);

  const guards = decodeAuditGuardTable(root["guards"], `${fileName}.guards`);

  const rev = auditRecord(root["reviewed"], `${fileName}.reviewed`);
  auditExactKeys(rev, [
    "familyRoot", "branded", "omitted", "nodeMethods", "stableExcluded",
    "auditedShapes", "corrections", "nodeListMembers", "hostViews",
    "statedGuards", "auditedSyncMethods",
  ], `${fileName}.reviewed`);

  const rawViews = auditRecord(rev["hostViews"], `${fileName}.reviewed.hostViews`);
  const hostViews: Record<string, string | readonly string[]> = {};
  for (const [k, v] of Object.entries(rawViews)) {
    hostViews[k] = Array.isArray(v)
      ? auditStringArray(v, `${fileName}.reviewed.hostViews.${k}`)
      : auditString(v, `${fileName}.reviewed.hostViews.${k}`);
  }

  const rawStated = auditRecord(rev["statedGuards"], `${fileName}.reviewed.statedGuards`);
  const statedGuards: Record<string, { readonly text: string; readonly implementation: string }> = {};
  for (const [k, v] of Object.entries(rawStated)) {
    const sw = `${fileName}.reviewed.statedGuards.${k}`;
    const sObj = auditRecord(v, sw);
    auditExactKeys(sObj, ["text", "implementation"], sw);
    statedGuards[k] = {
      text: auditString(sObj["text"], `${sw}.text`),
      implementation: auditString(sObj["implementation"], `${sw}.implementation`),
    };
  }

  return {
    package: {
      name: auditString(pkg["name"], `${fileName}.package.name`),
      version: auditString(pkg["version"], `${fileName}.package.version`),
    },
    installation: {
      from: auditString(inst["from"], `${fileName}.installation.from`),
      digest: auditString(inst["digest"], `${fileName}.installation.digest`),
    },
    guards,
    reviewed: {
      familyRoot: auditString(rev["familyRoot"], `${fileName}.reviewed.familyRoot`),
      branded: auditStringMap(rev["branded"], `${fileName}.reviewed.branded`),
      omitted: auditStringMap(rev["omitted"], `${fileName}.reviewed.omitted`),
      nodeMethods: auditStringMap(rev["nodeMethods"], `${fileName}.reviewed.nodeMethods`),
      stableExcluded: auditStringMap(rev["stableExcluded"], `${fileName}.reviewed.stableExcluded`),
      auditedShapes: auditStringMap(rev["auditedShapes"], `${fileName}.reviewed.auditedShapes`),
      corrections: auditStringMap(rev["corrections"], `${fileName}.reviewed.corrections`),
      nodeListMembers: auditStringMap(rev["nodeListMembers"], `${fileName}.reviewed.nodeListMembers`),
      hostViews,
      statedGuards,
      auditedSyncMethods: auditStringMap(rev["auditedSyncMethods"], `${fileName}.reviewed.auditedSyncMethods`),
    },
  };
}

/** Load a host-family audit lockfile (`*.audit.json`) via `tools/files.mts`. */
export function loadHostFamilyAudit(filePath: string): HostFamilyAudit {
  return parseHostFamilyAudit(readBytes(filePath).toString("utf8"), filePath);
}

function requireAuditKey<V>(
    map: Readonly<Record<string, V>>,
    key: string,
    used: Set<string>,
    section: string,
    fileName: string,
): V {
  const val = map[key];
  if (val === undefined) {
    throw Error(`${fileName}: missing audit lockfile entry reviewed.${section}[${JSON.stringify(key)}] (run: node dev/host-audit.mts lock ${fileName} --write)`);
  }
  used.add(key);
  return val;
}

function checkNoExtraAuditKeys(
    map: Readonly<Record<string, unknown>>,
    used: ReadonlySet<string>,
    section: string,
    fileName: string,
): void {
  for (const key of Object.keys(map)) {
    if (!used.has(key)) {
      throw Error(`${fileName}: stale audit lockfile entry reviewed.${section}[${JSON.stringify(key)}] not in overlay (run: node dev/host-audit.mts lock ${fileName} --write)`);
    }
  }
}

/** Combine a human-authored `HostFamilyOverlay` (`.d.ts`) with its audited
 * `HostFamilyAudit` lockfile (`.audit.json`), failing closed on any mismatch or
 * stale/missing lockfile entry. */
export function combineHostFamily(
    overlay: HostFamilyOverlay,
    audit: HostFamilyAudit,
    fileName: string,
): HostFamilyContract {
  if (audit.package.name !== overlay.hostPackage.name || audit.package.version !== overlay.hostPackage.version) {
    throw Error(`${fileName}: audit lockfile is for ${audit.package.name}@${audit.package.version}, overlay declares ${overlay.hostPackage.name}@${overlay.hostPackage.version}`);
  }
  if (audit.installation.from !== overlay.installationFrom) {
    throw Error(`${fileName}: audit lockfile installation '${audit.installation.from}' differs from overlay '${overlay.installationFrom}'`);
  }
  if (audit.guards.entryPoint !== overlay.guardsEntry) {
    throw Error(`${fileName}: audit lockfile guards entry '${audit.guards.entryPoint}' differs from overlay '${overlay.guardsEntry}'`);
  }

  const usedBranded = new Set<string>();
  const brandedTypes = overlay.brandedTypes.map(name => ({
    name,
    text: requireAuditKey(audit.reviewed.branded, name, usedBranded, "branded", fileName),
  }));
  checkNoExtraAuditKeys(audit.reviewed.branded, usedBranded, "branded", fileName);

  const usedOmitted = new Set<string>();
  const omitted: OmittedMember[] = overlay.omitted.map(o => ({
    owner: o.owner,
    member: o.member,
    text: requireAuditKey(audit.reviewed.omitted, `${o.owner}.${o.member}`, usedOmitted, "omitted", fileName),
    why: o.why,
  }));
  checkNoExtraAuditKeys(audit.reviewed.omitted, usedOmitted, "omitted", fileName);

  const usedMethods = new Set<string>();
  const footprints: FootprintMember[] = overlay.footprints.map(f => ({
    owner: f.owner,
    member: f.member,
    text: requireAuditKey(audit.reviewed.nodeMethods, `${f.owner}.${f.member}`, usedMethods, "nodeMethods", fileName),
    kind: f.kind,
    trust: f.trust,
  }));
  checkNoExtraAuditKeys(audit.reviewed.nodeMethods, usedMethods, "nodeMethods", fileName);

  const usedStable = new Set<string>();
  const stableExcluded: StableExclusion[] = overlay.stableExcluded.map(s => ({
    owner: s.owner,
    member: s.member,
    text: requireAuditKey(audit.reviewed.stableExcluded, `${s.owner}.${s.member}`, usedStable, "stableExcluded", fileName),
  }));
  checkNoExtraAuditKeys(audit.reviewed.stableExcluded, usedStable, "stableExcluded", fileName);

  const usedShapes = new Set<string>();
  const auditedShapes: AuditedShape[] = overlay.auditedShapes.map(shape => ({
    kind: shape.kind,
    bases: shape.bases,
    members: shape.members.map(m => ({
      owner: m.owner,
      member: m.member,
      text: requireAuditKey(audit.reviewed.auditedShapes, `${shape.kind}.${m.member}`, usedShapes, "auditedShapes", fileName),
    })),
  }));
  checkNoExtraAuditKeys(audit.reviewed.auditedShapes, usedShapes, "auditedShapes", fileName);

  const usedCorrections = new Set<string>();
  const corrections: FamilyCorrection[] = overlay.corrections.map(c => ({
    kind: c.kind,
    owner: c.owner,
    member: c.member,
    text: requireAuditKey(audit.reviewed.corrections, `${c.kind}.${c.member}`, usedCorrections, "corrections", fileName),
  }));
  checkNoExtraAuditKeys(audit.reviewed.corrections, usedCorrections, "corrections", fileName);

  const usedNodeList = new Set<string>();
  const hostNodeListMembers: HostNodeListMember[] = overlay.hostNodeListMembers.map(m => ({
    name: m.name,
    owner: m.owner,
    text: requireAuditKey(audit.reviewed.nodeListMembers, m.name, usedNodeList, "nodeListMembers", fileName),
    backing: m.backing,
    contract: m.contract,
  }));
  checkNoExtraAuditKeys(audit.reviewed.nodeListMembers, usedNodeList, "nodeListMembers", fileName);

  const usedViews = new Set<string>();
  const hostViews: HostView[] = overlay.hostViews.map(v => ({
    owner: v.owner,
    members: v.members.map(m => {
      const key = `${v.owner}.${m.name}`;
      const raw = requireAuditKey(audit.reviewed.hostViews, key, usedViews, "hostViews", fileName);
      let text: string;
      if (m.overloadIndex !== undefined) {
        if (!Array.isArray(raw)) {
          throw Error(`${fileName}: reviewed.hostViews[${JSON.stringify(key)}] must be an array of overload texts`);
        }
        const entry = raw[m.overloadIndex];
        if (entry === undefined) {
          throw Error(`${fileName}: reviewed.hostViews[${JSON.stringify(key)}] is missing overload index ${m.overloadIndex}`);
        }
        text = entry;
      } else {
        if (typeof raw !== "string") {
          throw Error(`${fileName}: reviewed.hostViews[${JSON.stringify(key)}] must be a single declaration string`);
        }
        text = raw;
      }
      return {
        name: m.name,
        ...(m.request ? { request: true } : {}),
        text,
        ...(m.fresh ? { fresh: true } : {}),
        ...(m.table ? { table: true } : {}),
      };
    }),
  }));
  checkNoExtraAuditKeys(audit.reviewed.hostViews, usedViews, "hostViews", fileName);

  const usedGuards = new Set<string>();
  const statedGuards = overlay.statedGuards.map(name => {
    const g = requireAuditKey(audit.reviewed.statedGuards, name, usedGuards, "statedGuards", fileName);
    return { name, text: g.text, implementation: g.implementation };
  });
  checkNoExtraAuditKeys(audit.reviewed.statedGuards, usedGuards, "statedGuards", fileName);

  const usedSync = new Set<string>();
  const auditedSyncMethods = overlay.auditedSyncMethods.map(m => ({
    owner: m.owner,
    name: m.name,
    implementation: requireAuditKey(audit.reviewed.auditedSyncMethods, `${m.owner}.${m.name}`, usedSync, "auditedSyncMethods", fileName),
  }));
  checkNoExtraAuditKeys(audit.reviewed.auditedSyncMethods, usedSync, "auditedSyncMethods", fileName);

  const family: FamilyDescription = {
    package: overlay.hostPackage,
    installation: audit.installation,
    marker: overlay.marker,
    root: { name: overlay.root.name, form: overlay.root.form, text: audit.reviewed.familyRoot },
    tag: overlay.tag,
    table: parseTableRulesSpec(overlay.tableRulesRaw, auditedShapes, `${fileName}:@tableRules`),
    corrections,
    omitted,
    footprints,
    stable: { excluded: stableExcluded },
    guards: audit.guards,
    undefinedInputs: overlay.undefinedInputs,
  };

  return {
    hostPackage: overlay.hostPackage,
    hostEnums: overlay.hostEnums,
    family,
    hostNodeBuilders: overlay.hostNodeBuilders,
    hostTypeRoots: overlay.hostTypeRoots,
    brandedTypes,
    hostViews,
    statedGuards,
    auditedSyncMethods,
    hostNodeList: overlay.hostNodeList,
    hostNodeListMembers,
    openReadKeys: overlay.openReadKeys,
    receiverOpenReadKeys: overlay.receiverOpenReadKeys,
  };
}

/** Load a host-family overlay `.d.ts` and its audit lockfile `.audit.json` via
 * `tools/files.mts`, failing closed on any missing, stale, or mismatched entry. */
export function loadHostFamilyContract(overlayPath: string, auditPath: string): HostFamilyContract {
  const overlay = loadHostFamilyOverlay(overlayPath);
  const audit = loadHostFamilyAudit(auditPath);
  return combineHostFamily(overlay, audit, overlayPath);
}


