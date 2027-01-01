/** The standard library's, DOM's, and Node's global values, loaded from the
 * declarative `.d.ts` contract files `tools/contracts/globals.d.ts` and
 * `tools/contracts/node-globals.d.ts` (SOURCE-CONTRACTS.md, "Library globals").
 *
 * Each entry pins its upstream declaration verbatim via `@reviewed`, states
 * the signature, effect, host classification, and trust metadata the host
 * meets, and (where a call triggers a built-in parser lowering) carries an
 * explicit `@lowering` tag. */
import { join } from "node:path";
import type { HostClass } from "./host-operations.mts";
import type { TypeDefinition, TypeTerm } from "./declaration-types.mts";
import type { Span } from "./span.mts";
import type { CallEffect } from "./type-graph.mts";
import { checkTrust, type BuiltinTrust, type ContractMeta } from "./builtin-trust.mts";
import { typeCompanions, typeRegistry, views } from "./library-types.mts";
import { loadGlobalContracts } from "./foreign-contracts.mts";
import { moduleLocation } from "./url-strings.mts";

type AtomName = Extract<TypeTerm, { k: "atom" }>["name"];

/** A signature the library spec states: its binders, its parameters, the element
 * type of its rest parameter where it has one, its result. */
export type Stated = {
  binders: string[];
  params: TypeTerm[];
  rest?: TypeTerm;
  result: TypeTerm;
  /** The effect of this form alone, where the forms of an entry only
   * constructed state different ones (`GlobalEntry.constructs`). */
  effect?: CallEffect;
};
/** A standard library interface applied to arguments, such as `Set<T>`. */
type LibraryReference = (name: string, args: TypeTerm[]) => TypeTerm;
/** A host collection's reading view applied to arguments (`NativeSetView<T>`,
 * `NativeMapView<K, V>`) or structural sync iterable (`SyncIterable<T>`,
 * `array-prototype.mts`). */
type CollectionViewReference = (kind: "Set" | "Map" | "SyncIterable", args: TypeTerm[]) => TypeTerm;
/** A host collection's native iterator applied to its element type,
 * `NativeCollectionIterator<T>` (`array-prototype.mts`). */
type CollectionIteratorReference = (element: TypeTerm) => TypeTerm;

export type GlobalEntry = {
  /** The trust fields of the global's call or member (`builtin-trust.mts`),
   * checked when the library spec is loaded. */
  trust: BuiltinTrust;
  /** The global variable, `declare var BigInt: BigIntConstructor`. */
  global: string;
  /** The member read, `Symbol.for`; absent for a call of the global itself. */
  member?: string;
  /** The declaration, exactly as reviewed. */
  signature: string;
  /** A parameter some declared arguments of which the host runs the client's
   * code on: it is stated as `safe`, the part on which it runs none. */
  admit?: { parameter: string; safe: AtomName[] };
  /** The call is a test of the calculus (`Tag.isArray`), not a call of the member. */
  test?: "isArray";
  /** The call signature holds of the global read as a value (`xs.map(String)`). */
  value?: true;
  /** The global is only constructed (`new X(…)`) at the stated forms. */
  constructs?: true;
  /** The call runs the global's construct steps (`Error(m)` → `new Error(m)`). */
  construct?: true;
  /** The call lowers to this verifier intrinsic (`intrinsics.mts`). */
  intrinsic?: string;
  /** The call freezes a fresh object literal of named fields (`%Freeze:K%`). */
  freezes?: true;
  /** Non-writable, non-configurable global constant (`Infinity`, `NaN`, `document`, `navigator`). */
  constant?: true;
  /** `typeof X` of a host-optional global lowers to this intrinsic. */
  typeOf?: string;
  /** Direct `new X(…).href` lowers to this intrinsic. */
  serialized?: string;
  /** Unescaped `new DataView(new ArrayBuffer(n))` lowers to private buffer/view intrinsics. */
  privateView?: { buffer: string; view: string };
  /** Direct `new Array<T>(n).fill(v)` lowers to length + fill intrinsics. */
  filled?: { length: string; fill: string };
  /** `X.m(e) === X.prototype` lowers to this intrinsic. */
  prototypeTest?: string;
  /** `Object.getOwnPropertyDescriptor(o, k)?.value` narrowed to string lowers to this intrinsic. */
  ownString?: string;
  /** `Reflect.apply`: lowers to receiver-application. */
  receiverApply?: true;
  /** Tagged template tag lowering (`String.raw`). */
  templateTag?: "raw";
  /** The signature read instead of the declared one. */
  stated?: Stated | ((library: LibraryReference, view: CollectionViewReference, iterator: CollectionIteratorReference) => Stated);
  /** Several signatures read instead of the declared one. */
  forms?: Stated[] | ((library: LibraryReference, view: CollectionViewReference, iterator: CollectionIteratorReference) => Stated[]);
  /** Declarations the stated signature names that no library declares. */
  definitions?: TypeDefinition[];
  /** The effect the read signature states, where reviewed. */
  effect?: CallEffect;
  /** The entry's classification against restricted values (`host-operations.mts`). */
  host: HostClass;
  /** Where the reviewed declaration comes from (`library` default, or `@types/node`, or `ambient`). */
  origin?: string;
  /** Source file, line, pin, and audit metadata parsed from the `.d.ts` contract. */
  meta?: ContractMeta;
};

/** What `Error` constructs, what a class extending it is beside its own
 * members, and what the library's `Error` interface is read as: an object
 * whose prototype link holds its `message` and its `name`, strings, keys no
 * copy takes. */
export function errorInstance(span: Span): TypeTerm {
  const text = (name: string): Extract<TypeTerm, { k: "object" }>["fields"][number] => ({
    name, optional: false, readonly: true, type: { k: "atom", name: "string", span }, span,
  });
  return {
    k: "object", fields: [], stringIndex: null, calls: [], span,
    prototype: { k: "object", fields: [text("message"), text("name")], stringIndex: null, calls: [], span },
  };
}

/** The members of the library's `Error` interface, as `errorInstance`
 * reads them: `name` and `message` on the link, and `stack` and `cause`
 * unstated, so that a read of either is refused. */
export const reviewedErrorMembers: readonly string[] =
  ["name: string;", "message: string;", "stack?: string;", "cause?: unknown;"];

/** What `Error` reads of its options: `undefined`, or an object whose `cause`
 * its type states, at any value, or absent. */
export function errorOptions(span: Span): Effects<{ values: "any"; spines: "grow" }, TypeTerm> {
  return {
    k: "union", span, parts: [
      { k: "object", stringIndex: null, calls: [], span, fields: [{
        name: "cause", optional: true, readonly: true, type: { k: "atom", name: "unknown", span }, span,
      }] },
      { k: "atom", name: "undefined", span },
    ],
  };
}

/** The name the entries of `import.meta`'s members are keyed by. No
 * identifier spells it. */
export const importMetaName = "import.meta";

const contractsDir = join(moduleLocation(import.meta.dirname), "contracts");
const loadOpts = { definitions: typeRegistry, companions: typeCompanions, viewsUnion: views };

/** All reviewed global contracts, loaded from `tools/contracts/node-globals.d.ts`
 * and `tools/contracts/globals.d.ts`. */
export const globalsSpec: readonly GlobalEntry[] = [
  ...loadGlobalContracts(join(contractsDir, "node-globals.d.ts"), loadOpts),
  ...loadGlobalContracts(join(contractsDir, "globals.d.ts"), loadOpts),
];

/** The library spec's trust fields, checked when it is loaded (`checkTrust`). */
const globalsTrust: void = globalsSpec.forEach(entry => {
  const placeholder = (): TypeTerm => ({ k: "atom", name: "unknown", span: [0, 0] });
  const stated = typeof entry.stated === "function" ? entry.stated(placeholder, placeholder, placeholder) : entry.stated;
  const forms = typeof entry.forms === "function" ? entry.forms(placeholder, placeholder, placeholder) : entry.forms;
  const signatures = [...(stated ? [stated] : []), ...(forms ?? [])];
  checkTrust(`${entry.global}${entry.member === undefined ? "" : `.${entry.member}`}`, entry.trust,
    signatures.length ? signatures.map(s => s.effect ?? entry.effect) : [entry.effect]);
});

/** A declaration-text matcher preserves array spines on normal return. */
export type GlobalSignatureMatcher = (signature: string) =>
  Effects<{ values: "any" }, boolean>;

/** Search entries by global, member (absent: its call), signature and origin. */
export function globalEntry(entries: readonly GlobalEntry[], global: string, member: string | undefined,
    matches: GlobalSignatureMatcher, origin: string): Effects<{ values: "any" }, GlobalEntry | undefined> {
  return entries.find(e => e.global === global && e.member === member && matches(e.signature) &&
    (e.origin ?? "library") === origin);
}

/** The origins a global's entries admit: a declaration of it from any other
 * is no declaration the library spec reviews. */
export function globalOrigins(entries: readonly GlobalEntry[], global: string): Set<string> {
  return new Set(entries.filter(e => e.global === global).map(e => e.origin ?? "library"));
}
