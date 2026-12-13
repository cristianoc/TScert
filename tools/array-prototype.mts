/** The contracts of the built-in prototypes a program reads members through:
 * `ArrayProto`, the contract of `Array.prototype`, and `StringProto`,
 * `NumberProto`, `BigIntProto` and `BooleanProto`, those of the prototypes a
 * primitive's members are read from (`"a".toUpperCase()`, `n.toString(16)`).
 * Each is TypeScript's own declarations, as the project's standard library
 * states them (`ReadonlyArray<T>` and `Array<T>`; `String`, `Number`, `BigInt`,
 * `Boolean`), through an audited library spec. Nothing is vendored. The spec
 * holds only what those declarations leave out and soundness needs
 * (DESIGN.md, "Trust surface"; SOURCE-CONTRACTS.md, "Prototype contracts"):
 *
 * - which members exist: any member not listed is refused, not trusted;
 * - each member's receiver: `readonly T[]` for one declared on
 *   `ReadonlyArray`, `T[]` for a mutator declared only on `Array`, the
 *   primitive itself for a primitive's member;
 * - parameters dropped (`thisArg?: any`, `locales`), which calls must then
 *   omit;
 * - which overload is kept, and any restriction or result correction needed
 *   when the native does not meet TypeScript's declared contract.
 *
 * A member that throws on some argument its declaration admits
 * (`toString(radix)` outside 2 to 36, a `RangeError`) is read as declared: a
 * throw is an outcome, never a wrong value (SOURCE-MODEL.md, "Throws").
 *
 * Each entry records the declaration text it was reviewed against. A member
 * is read only from a declaration with exactly that text, so a changed
 * library is refused here and reviewed again, never trusted silently. */
import { join } from "node:path";
import { SymbolFlags, type Checker } from "typescript/unstable/sync";
import * as ts from "typescript/unstable/ast";
import type { Node } from "typescript/unstable/ast";
import { oneTerm, signatures, typeTerm, type TermScope } from "./type-term.mts";
import { termText } from "./named-record.mts";
import type { JsonObject } from "./calculus.mts";
import type { DeclarationIdentity, PropertyKey, TypeDefinition, TypeTerm } from "./declaration-types.mts";
import { emptyEffect, ordinaryEffect } from "./type-graph.mts";
import type { CallEffect } from "./type-graph.mts";
import { checkTrust, type BuiltinTrust } from "./builtin-trust.mts";
import { loadForeignContracts, loadPrimitiveContracts } from "./foreign-contracts.mts";
import { moduleLocation } from "./url-strings.mts";

export type SpecEntry = {
  /** The trust fields of the member (`builtin-trust.mts`), checked when the
   * library spec is loaded. */
  trust: BuiltinTrust;
  /** The member's key on the prototype, as declared: a name, or a computed
   * key such as `[Symbol.iterator]`. */
  name: string;
  /** Where it is declared: `ReadonlyArray` for a member that only reads the
   * array, `Array` for a mutator; the primitive's own interface, or `Object`
   * for a member TypeScript reads there that the primitive's prototype owns
   * (`Boolean.prototype.toString`). */
  from: string;
  /** The declaration, exactly as reviewed. */
  signature: string;
  /** Parameters dropped by name: calls must omit them. */
  drop?: string[];
  /** The member's own binders a statement leaves out, each of which types
   * only what it drops (`flatMap`'s `This`, the type of `thisArg`). */
  unbound?: string[];
  /** The member's own binders, as its reviewed replacement signatures state
   * them, in place of the declaration's (`flat`'s `U`, the element type of
   * the receiver's arrays, for its `A` and `D`). */
  binders?: string[];
  /** The declared `this` result is the receiver. */
  resultIsReceiver?: boolean;
  /** The result stated as this standard library interface at the declared
   * result's one argument, which the declared result implies: a weaker
   * contract than the declaration's (`ArrayIterator<T>` read as `Iterator<T>`
   * or, keeping its `[Symbol.iterator]`, as `IterableIterator<T>`), or as
   * the native collection iterator (`NativeIterator`, a `Set`'s or a
   * `Map`'s `SetIterator<T>` or `MapIterator<T>`). */
  resultAs?: "Iterator" | "IterableIterator" | "NativeIterator";
  /** A reviewed restriction on a quantified parameter. Required when native
   * coercion could otherwise call an arbitrary client method. */
  bounds?: Map<string, TypeTerm>;
  /** A reviewed result contract replacing TypeScript's result. In particular,
   * map may produce holes and cannot promise a dense array. */
  result?: TypeTerm;
  /** A reviewed replacement signature: restrict implicit client hooks (e.g.
   * split on strings only), or correct explicit callback arguments (find
   * visits missing positions with undefined). The receiver is the prototype's. */
  stated?: readonly StatedSignature[];
  /** The effect the member's signatures state, where reviewed: the member,
   * called at them, runs no client code beyond callbacks whose own
   * signatures state the same effect, and writes no location the call did not
   * allocate. A stated signature's own effect overrides it. */
  effect?: Effect;
};
type Effect = CallEffect;
/** A reviewed replacement signature of a library-spec entry. */
type StatedSignature = { receiver?: TypeTerm; params: TypeTerm[]; rest?: TypeTerm; result: TypeTerm; effect?: Effect };

const at: [number, number] = [0, 0];
const atomOf = (name: "string" | "number" | "undefined" | "unknown" | "boolean" | "null" | "bigint" | "symbol"): TypeTerm => ({ k: "atom", name, span: at });
const contractsDir: string = join(moduleLocation(import.meta.dirname), "contracts");

// Native conversion of a primitive runs no client code. This is a bound on
// the receiver's element type, not a claim that a readonly alias is immutable.
const primitiveElements: TypeTerm = { k: "union", span: at, parts:
  [atomOf("string"), atomOf("number"), atomOf("boolean"), atomOf("null"),
   atomOf("undefined"), atomOf("bigint"), atomOf("symbol")] };
/** A regular recursive native contract, not a depth-limited tree of arrays. */
const stringConvertibleIdentity: DeclarationIdentity =
  { module: "tscert/array-conversion", name: "StringConvertible", span: [0, 0] };
const stringConvertible: TypeTerm = { k: "reference", args: [], span: at,
  reference: { name: "StringConvertible", span: at, arguments: [], target: stringConvertibleIdentity } };
const arrayOf = (value: TypeTerm, readonly: boolean): TypeTerm =>
  ({ k: "array", presence: "readable", readonly, element: value, span: at });

const loadedArrays = loadForeignContracts(join(contractsDir, "arrays.d.ts"));
const loadedCollections = loadForeignContracts(join(contractsDir, "collections.d.ts"));
const requireEntries = (map: ReadonlyMap<string, readonly SpecEntry[]>, name: string, file: string): readonly SpecEntry[] => {
  const entries = map.get(name);
  if (entries === undefined) throw Error(`${file}: missing interface ${name}`);
  return entries;
};

/** The contracts of `Array.prototype` and `ReadonlyArray.prototype`, loaded
 * from `tools/contracts/arrays.d.ts`. */
export const arraySpec: readonly SpecEntry[] = requireEntries(loadedArrays.interfaces, "Array", "arrays.d.ts");

/** The members of the primitive wrappers' prototypes, loaded from
 * `tools/contracts/primitives.d.ts`. */
export const primitiveSpec: Readonly<Record<string, readonly SpecEntry[]>> &
  Readonly<Record<PrimitiveKind, readonly SpecEntry[]>> =
  loadPrimitiveContracts(join(contractsDir, "primitives.d.ts"));

/** Standard library interfaces read through declarative contracts in
 * `tools/contracts/collections.d.ts` (`Set`, `WeakMap`, `Map`, `ReadonlySet`,
 * `ReadonlyMap`, `Date`). */
export const interfaceSpec: Map<string, readonly SpecEntry[]> = new Map<string, readonly SpecEntry[]>([
  ["Set", requireEntries(loadedCollections.interfaces, "Set", "collections.d.ts")],
  ["WeakMap", requireEntries(loadedCollections.interfaces, "WeakMap", "collections.d.ts")],
  ["Map", requireEntries(loadedCollections.interfaces, "Map", "collections.d.ts")],
  ["ReadonlySet", requireEntries(loadedCollections.interfaces, "ReadonlySet", "collections.d.ts")],
  ["ReadonlyMap", requireEntries(loadedCollections.interfaces, "ReadonlyMap", "collections.d.ts")],
  ["Date", requireEntries(loadedCollections.interfaces, "Date", "collections.d.ts")],
]);

/** The native collection iterator `NativeCollectionIterator<T>`, what a
 * `Set`'s or a `Map`'s `keys`, `values`, `entries` and `[Symbol.iterator]`
 * return: the library's `IterableIterator<T>`, its `[Symbol.iterator]`
 * `%IteratorPrototype%`'s, which returns the iterator, marked by `[⟨CollectionIterator⟩]:
 * undefined`, a key no source declaration, literal or class states. So only
 * those members give a value of it, and the host iteration intrinsic
 * `%Iterate:Iterator%`, which steps it as the built-in iterator does,
 * requires it: an `Iterator<T>` of any other source, a `ReadonlySet`'s
 * included, runs the iterator protocol or is refused there. */
export const collectionIteratorMark: DeclarationIdentity =
  { module: "tscert/collections", name: "CollectionIterator", span: [0, 0] };
export const nativeCollectionIteratorIdentity: DeclarationIdentity =
  { module: "tscert/collections", name: "NativeCollectionIterator", span: [0, 0] };
export function nativeCollectionIteratorDefinition(mark: number,
    iterator: (element: TypeTerm) => TypeTerm): TypeDefinition {
  return { declaration: nativeCollectionIteratorIdentity, bases: [],
    parameters: [{ name: "T", span: [0, 0], defaulted: false }],
    expression: { k: "intersection", span: [0, 0], parts: [iterator({ k: "parameter", index: 0, span: [0, 0] }),
      { k: "object", stringIndex: null, calls: [], span: [0, 0], fields: [{ name: { symbol: mark },
        optional: false, readonly: true, type: { k: "atom", name: "undefined", span: [0, 0] }, span: [0, 0] }] }] } };
}
/** The native collection iterator over `element`. */
export const nativeCollectionIterator = (element: TypeTerm): TypeTerm => ({ k: "reference", args: [element],
  span: [0, 0], reference: { name: nativeCollectionIteratorIdentity.name, span: [0, 0], arguments: [[0, 0]],
    target: nativeCollectionIteratorIdentity } });

/** The reading view of a host collection, `NativeSetView<T>` and
 * `NativeMapView<K, V>`: the members of the `Set<T>` and `Map<K, V>`
 * library specs above that take no element, `[Symbol.toStringTag]`, `size`,
 * `[Symbol.iterator]`, `keys`, `values` and `entries`, each as the library spec
 * reads it. So a `Set<T>` is a `NativeSetView<T>` and a `Map<K, V>` a
 * `NativeMapView<K, V>`, by width; the view is covariant in its parameters,
 * since it states no member taking one, and a value of it is written
 * nothing through it. Only a host collection meets it, as only one meets
 * the library spec: its iterators are the marked native collection iterator,
 * which no source value is, and its tag a well-known symbol key no object
 * the fragment builds writes. It is the parameter of `%Iterate:Set%` and
 * `%Iterate:Map%` and what `%InstanceOf:Set%` and `%InstanceOf:Map%`
 * promise of an operand answering `true` (`intrinsics.mts`). */
export type CollectionKind = "Set" | "Map";
export const nativeCollectionViewIdentity = (kind: CollectionKind): DeclarationIdentity =>
  ({ module: "tscert/collections", name: `Native${kind}View`, span: [0, 0] });
/** The keys the view reads by, the well-known symbols `Symbol.iterator`
 * and `Symbol.toStringTag`, by their indices among the listed symbols. */
export type CollectionViewKeys = { iterator: number; toStringTag: number };
export function nativeCollectionViewDefinition(kind: CollectionKind, keys: CollectionViewKeys,
    iterator: (element: TypeTerm) => TypeTerm): TypeDefinition {
  const span: [number, number] = [0, 0];
  const parameter = (index: number): TypeTerm => ({ k: "parameter", index, span });
  const pair = (first: TypeTerm, second: TypeTerm): TypeTerm =>
    ({ k: "tuple", presence: "dense", readonly: false, required: [first, second], optional: [], rest: null, span });
  // The elements each iterator steps through: a `Set`'s values, its entries
  // `[v, v]`; a `Map`'s entries `[k, v]`, its keys and its values.
  const [element, keyed, valued, entry]: [TypeTerm, TypeTerm, TypeTerm, TypeTerm] = kind === "Set"
    ? [parameter(0), parameter(0), parameter(0), pair(parameter(0), parameter(0))]
    : [pair(parameter(0), parameter(1)), parameter(0), parameter(1), pair(parameter(0), parameter(1))];
  const method = (name: PropertyKey, result: TypeTerm) => ({ name, optional: false, readonly: false, span,
    type: { k: "function", effect: emptyEffect, receiver: { k: "self", span }, params: [], rest: null,
      result: iterator(result), span } satisfies TypeTerm });
  const property = (name: PropertyKey, type: "string" | "number") =>
    ({ name, optional: false, readonly: true, type: { k: "atom", name: type, span } satisfies TypeTerm, span });
  return { declaration: nativeCollectionViewIdentity(kind), bases: [],
    parameters: (kind === "Set" ? ["T"] : ["K", "V"]).map(name => ({ name, span, defaulted: false })),
    expression: { k: "object", stringIndex: null, calls: [], span, fields: [
      property({ symbol: keys.toStringTag }, "string"), property("size", "number"),
      method({ symbol: keys.iterator }, element), method("keys", keyed), method("values", valued),
      method("entries", entry)] } };
}
/** The view of a host collection at its arguments. */
export const nativeCollectionView = (kind: CollectionKind, args: TypeTerm[]): TypeTerm => {
  const identity = nativeCollectionViewIdentity(kind);
  return { k: "reference", args, span: [0, 0], reference: { name: identity.name, span: [0, 0],
    arguments: args.map((): [number, number] => [0, 0]), target: identity } };
};

/** What the library spec reads through the declaration graph: the symbol a
 * computed key names, and a reference to a standard library interface, which
 * then joins the graph. */
export type SpecLibrary = {
  symbol: (written: ts.PropertyAccessExpression | ts.Identifier) => number;
  /** Identity from the standard library, never a synthetic identifier node. */
  wellKnownSymbol: (name: string) => number | null;
  reference: (node: ts.InterfaceDeclaration, args: TypeTerm[], span: [number, number]) => TypeTerm;
  /** Whether a file is one of the standard library's, by the compiler's own
   * library resolution. */
  libraryFile: (file: ts.SourceFile) => boolean;
  reviewed: ReviewedReader;
};

/** Read `body`, an interface's binders and members (`<T> { ... }`), as the
 * compiler parses an interface declaration of it: the library spec's reviewed
 * signatures, which the project's library may not declare. Only the syntax is
 * read, inside `read`. */
export type ReviewedReader = (body: string, read: (declaration: ts.InterfaceDeclaration) => void) => void;

/** The synthetic declaration the array types' prototype view names. */
const arrayProtoIdentity: DeclarationIdentity =
  { module: "tscert/array-prototype", name: "ArrayProto", span: [0, 0] };

/** A primitive whose members are read through its wrapper's prototype. */
export type PrimitiveKind = "string" | "number" | "bigint" | "boolean";
export const primitiveKinds: readonly PrimitiveKind[] = ["string", "number", "bigint", "boolean"];
const wrapperName: Record<PrimitiveKind, string> =
  { string: "String", number: "Number", bigint: "BigInt", boolean: "Boolean" };

/** The synthetic declaration of a primitive's prototype contract, and the
 * module value holding the built-in prototype at it, a name no source
 * identifier spells. */
const primitiveProtoIdentity = (kind: PrimitiveKind): DeclarationIdentity =>
  ({ module: `tscert/${kind}-prototype`, name: `${wrapperName[kind]}Proto`, span: [0, 0] });
export const primitivePrototypeName = (kind: PrimitiveKind): string =>
  `[[${wrapperName[kind]}.prototype]]`;

/** One prototype's contract: its declaration, its own binders (the array's
 * element `T`), and the receiver a member declared on an interface takes. */
type Prototype = {
  identity: DeclarationIdentity;
  binders: string[];
  receiver: (from: string) => TypeTerm;
  entries: readonly SpecEntry[];
  /** The effect a member's signatures state where its entry states none:
   * the empty footprint where every listed member, at each signature the
   * library spec reads, runs no client code and writes no location the call did
   * not allocate. */
  effect: Effect;
};

/** `ArrayProto` as a declaration: a record of readonly members, each a scheme
 * over the array's element binder `T` and the member's own binders, whose one
 * signature takes the array as its receiver. `at` locates a refusal. */
export function arrayPrototype(checker: Checker, at: Node, library: SpecLibrary,
    entries: readonly SpecEntry[] = arraySpec): TypeDefinition[] {
  const element: TypeTerm = { k: "binder", name: "T", span: [0, 0] };
  const result = prototype(checker, at, library, { identity: arrayProtoIdentity, binders: ["T"], entries,
    effect: ordinaryEffect,
    receiver: from => ({ k: "array", presence: "readable", readonly: from === "ReadonlyArray", element, span: [0, 0] }) });
  if (!entries.some(e => ["join", "toString", "sort"].includes(e.name))) return [result];
  const hook = library.wellKnownSymbol("toPrimitive");
  if (result.expression?.k !== "object") throw Error("a prototype contract must be an object");
  // Standard Array.prototype has no conversion hook. The optional undefined
  // view states this, and the existing array own-key invariant prevents an
  // array from shadowing it, toString or join. External arrays obey it too.
  if (hook !== null) result.expression.fields.push({ name: { symbol: hook }, optional: true,
    readonly: true, type: atomOf("undefined"), span: [0, 0] });
  const conversion: TypeDefinition = { declaration: stringConvertibleIdentity, parameters: [], bases: [],
    expression: hook === null ? primitiveElements : { k: "union", span: [0, 0], parts:
      [primitiveElements, arrayOf(stringConvertible, true)] } };
  return [result, conversion];
}

/** A primitive's prototype contract, `StringProto` for `String.prototype`: a
 * record of readonly members, each of whose signatures takes the primitive
 * as its receiver. */
/** The non-empty string literals written in the separator of a `split`
 * call of `source` that passes no limit. Which literals are collected bounds
 * only which calls the non-empty form serves: the form holds at any union of
 * non-empty separators. */
export function splitSeparators(source: Node): string[] {
  const found = new Set<string>();
  const literals = (n: Node): void => {
    if ((ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) && n.text !== "") found.add(n.text);
    n.forEachChild(literals);
  };
  const visit = (n: Node): void => {
    if (ts.isCallExpression(n) && n.arguments.length === 1 && ts.isPropertyAccessExpression(n.expression) &&
        n.expression.name.text === "split") {
      const [separator] = n.arguments;
      if (separator) literals(separator);
    }
    n.forEachChild(visit);
  };
  visit(source);
  return [...found].sort();
}

/** `split` at a union of non-empty string separators and no limit returns at
 * least one element (SOURCE-CONTRACTS.md, "a non-empty `split`"): ECMA-262's
 * `split` returns `[S]` where the separator does not occur, and `[]` only for
 * a limit whose `ToUint32` is 0 or an empty receiver at an empty separator. */
function nonEmptySplit(separators: readonly string[]): StatedSignature[] {
  if (!separators.length) return [];
  const parts: TypeTerm[] = [];
  for (const text of separators) parts.push({ k: "literal", name: "string", text, span: at });
  return [{
    params: [{ k: "union", span: at, parts }],
    result: { k: "tuple", presence: "dense", readonly: false, optional: [], span: at,
      required: [atomOf("string")], rest: atomOf("string") } }];
}

export function primitivePrototype(checker: Checker, at: Node, library: SpecLibrary,
    kind: PrimitiveKind, separators: readonly string[] = [],
    entries: readonly SpecEntry[] = primitiveSpec[kind]): TypeDefinition {
  // A string's own keys are its `length` and its indices: never the prototype's.
  for (const e of entries) {
    if (kind === "string" && (e.name === "length" || /^\d/.test(e.name)))
      throw Error(`a string owns '${e.name}'; String.prototype's does not answer for it`);
  }
  const updated: SpecEntry[] = [];
  for (const e of entries) {
    const existing = e.stated;
    if (kind === "string" && e.name === "split" && existing !== undefined) {
      const stated: StatedSignature[] = [...nonEmptySplit(separators), ...existing];
      const next: SpecEntry = { ...e, stated };
      updated.push(next);
    } else {
      updated.push(e);
    }
  }
  return prototype(checker, at, library, { identity: primitiveProtoIdentity(kind), binders: [], entries: updated,
    effect: emptyEffect, receiver: () => ({ k: "atom", name: kind, span: [0, 0] }) });
}

/** `FunctionProto`, the contract of `Function.prototype` a function's
 * `toString` is read from: `toString` alone, at the receiver `Function`.
 * ECMA-262's `Function.prototype.toString` (20.2.3.5) returns a string for a
 * callable receiver (its source text, or a `NativeFunction` string), reads no
 * property and calls no code, and throws a `TypeError` on any other receiver,
 * an outcome: the empty footprint. A function's lookup of `toString` reaches
 * it where the function owns no `toString` and no object of its chain before
 * `Function.prototype` holds one: the program's functions own none
 * (SOURCE-CONTRACTS.md, "Function.prototype.toString"), and external code's
 * are assumed to (DESIGN.md, "Trust surface"). */
const functionSpec: readonly SpecEntry[] =
  requireEntries(loadedCollections.interfaces, "Function", "collections.d.ts");
const functionProtoIdentity: DeclarationIdentity =
  { module: "tscert/function-prototype", name: "FunctionProto", span: [0, 0] };
export const functionPrototypeName = "[[Function.prototype]]";

export function functionPrototype(checker: Checker, at: Node, library: SpecLibrary,
    entries: readonly SpecEntry[] = functionSpec): TypeDefinition {
  return prototype(checker, at, library, { identity: functionProtoIdentity, binders: [], entries,
    effect: emptyEffect, receiver: () => ({ k: "callable", span: [0, 0] }) });
}

/** The interface declarations `name` resolves to. */
function interfacesOf(checker: Checker, name: Node): ts.InterfaceDeclaration[] {
  return (checker.getSymbolAtLocation(name)?.declarations ?? []).map(d => d.resolve())
    .filter((n): n is ts.InterfaceDeclaration => !!n && ts.isInterfaceDeclaration(n));
}

/** The refusal of a merge `mergeRefusal` reports into the interface `name`. */
export const mergeMessage = (name: string, refusal: string): string =>
  `${name} is not the standard library's alone: a declaration merges ${refusal} into it, ` +
  `which the standard library's ${name} does not declare at that contract`;

/** The library-spec entries reviewing the members of the standard library
 * interface `name`, from every prototype's spec. An `Array` is read at
 * `ArrayProto`, whose members `ReadonlyArray` declares too. */
function reviewedEntries(name: string): SpecEntry[] {
  const from = name === "Array" ? ["Array", "ReadonlyArray"] : [name];
  return [arraySpec, ...Object.values(primitiveSpec), ...interfaceSpec.values()]
    .flatMap(entries => entries.filter(entry => from.includes(entry.from)));
}

/** A merge into an interface: what it merges that the reviewed contract
 * does not state (`refusal`, `null` where nothing), and the members it
 * states that the reviewed contract does (`admitted`).
 *
 * Every value of the interface is read at TScert's reviewed interpretation
 * of the host's prototype, the library spec. A merged declaration (a global
 * augmentation, or a base it adds) states a member of every value of the
 * type, and a merge installs nothing at run time; so each member it gives the
 * interface must be one the library spec reviews at the same contract, which the
 * reviewed translation, its corrections and effects included, then
 * represents; any other would be erased. Node's `at` polyfill
 * (`RelativeIndexable<T>`) states the reviewed `at`; a `toJSON` stating that
 * every array holds a hook is no member the library spec reviews. Contracts are
 * compared as the TypeTerm reader reads them, the merged declaration and the
 * library spec's reviewed signature alike: the interfaces' binders by position, a
 * base at the arguments each heritage path gives it, a member's own binders
 * by position with their bounds, its optionality, and each declaration of an
 * overloaded member on its own; a parameter's name is no part of it. A form
 * the reader does not read here (a named type, a computed key, a call,
 * construct or index signature, a base outside the merge) is refused. */
export function mergeRefusal(checker: Checker, libraryFile: (file: ts.SourceFile) => boolean,
    parts: readonly ts.InterfaceDeclaration[], reviewed: ReviewedReader):
    { refusal: string | null; admitted: ReadonlySet<string> } {
  const isLibrary = (node: Node): boolean => libraryFile(node.getSourceFile());
  const none = { refusal: null, admitted: new Set<string>() };
  if (parts.every(isLibrary)) return none;
  type Member = ts.MethodSignatureDeclaration | ts.PropertySignatureDeclaration;
  type Binders = Map<string, TypeTerm>;
  const positional = (part: ts.InterfaceDeclaration): Binders => new Map((part.typeParameters ?? [])
    .map((p, i): [string, TypeTerm] => [p.name.text, { k: "binder", name: `$${i}`, span: [0, 0] }]));
  class Unread extends Error {}
  const scopeOf = (node: Node, binders: Binders, own: readonly string[] = []): TermScope => ({
    source: node.getSourceFile(),
    annotation: false,
    fail: (_node, message) => { throw new Unread(message); },
    named: (reference, span) => {
      if (ts.isIdentifier(reference.typeName) && !reference.typeArguments?.length) {
        const index = own.indexOf(reference.typeName.text);
        if (index >= 0) return { k: "binder", name: `#${index}`, span };
        const bound = binders.get(reference.typeName.text);
        if (bound) return bound;
      }
      throw new Unread("a named type");
    },
  });
  type ContractShape = (
    { k: "method"; optional: boolean; bounds: (string | null)[]; forms: string[] } |
    { k: "property"; optional: boolean; readonly: boolean; type: string }
  ) & JsonObject;
  // Type terms are compared by their semantic fields; the outer contract
  // records contain only fresh plain data and the terms' text.
  const contract = (member: Member, binders: Binders): string | null => {
    try {
      const own = ts.isMethodSignatureDeclaration(member) ? member.typeParameters ?? [] : [];
      if (own.some(p => p.defaultType)) return null;
      const scope = scopeOf(member, binders, own.map(p => p.name.text));
      let shape: ContractShape;
      if (ts.isMethodSignatureDeclaration(member)) {
        const bounds: (string | null)[] = [];
        for (const p of own) bounds.push(p.constraint ? termText(typeTerm(scope, p.constraint)) : null);
        shape = { k: "method", optional: member.postfixToken?.kind === ts.SyntaxKind.QuestionToken,
          bounds, forms: signatures(scope, member.parameters, member.type, member, [0, 0]).map(termText) };
      } else {
        shape = { k: "property", optional: member.postfixToken?.kind === ts.SyntaxKind.QuestionToken,
          readonly: !!member.modifiers?.some(m => m.kind === ts.SyntaxKind.ReadonlyKeyword),
          type: termText(typeTerm(scope, member.type, member)) };
      }
      return JSON.stringify(shape);
    } catch (error) {
      if (error instanceof Unread) return null;
      throw error;
    }
  };
  const nameOf = (member: Member): string | null => ts.isIdentifier(member.name) ? member.name.text : null;
  const merged: { member: Member; binders: Binders }[] = [];
  // Each declaration once at each substitution: a base two heritage paths
  // reach at different arguments is read at both. TypeScript refuses a
  // circular base, and the bound keeps the walk finite regardless.
  const seen = new Map<ts.InterfaceDeclaration, Set<string>>();
  let visits = 0;
  const visit = (part: ts.InterfaceDeclaration, binders: Binders): string | null => {
    const at = JSON.stringify([...binders.entries()].map(([name, type]) => [name, termText(type)]));
    const known = seen.get(part) ?? new Set<string>();
    if (known.has(at)) return null;
    known.add(at);
    seen.set(part, known);
    if (++visits > 256) return "a chain of bases the reader does not bound";
    for (const member of part.members) {
      if (!ts.isMethodSignatureDeclaration(member) && !ts.isPropertySignatureDeclaration(member))
        return "a call, construct or index signature";
      if (nameOf(member) === null) return "a member at a computed key";
      merged.push({ member, binders });
    }
    for (const clause of part.heritageClauses ?? [])
      for (const base of clause.types) {
        const bases = interfacesOf(checker, base.expression);
        if (!ts.isIdentifier(base.expression) || !bases.length || bases.some(isLibrary))
          return "a base outside the merge";
        const args: TypeTerm[] = [];
        try {
          const scope = scopeOf(part, binders);
          for (const t of base.typeArguments ?? []) args.push(typeTerm(scope, t));
        } catch (error) {
          if (error instanceof Unread) return "a base at arguments the reader does not read";
          throw error;
        }
        for (const declaration of bases) {
          const substitution = new Map<string, TypeTerm>();
          for (const [index, parameter] of (declaration.typeParameters ?? []).entries()) {
            const argument = args[index];
            if (!argument) return "a base at arguments the reader does not read";
            substitution.set(parameter.name.text, argument);
          }
          if (substitution.size !== args.length) return "a base at arguments the reader does not read";
          const refused = visit(declaration, substitution);
          if (refused) return refused;
        }
      }
    return null;
  };
  for (const part of parts) {
    if (isLibrary(part)) continue;
    const refused = visit(part, positional(part));
    if (refused) return { refusal: refused, admitted: new Set() };
  }
  if (!merged.length) return none;
  // The library spec's reviewed signatures, read as one interface over the
  // library declaration's binders.
  const entries = reviewedEntries(parts[0]?.name.text ?? "");
  let library: ts.InterfaceDeclaration | undefined;
  for (const part of parts) if (isLibrary(part)) { library = part; break; }
  const binderList = (library?.typeParameters ?? []).map(p => p.name.text).join(", ");
  const contracts: string[] = [];
  if (entries.length && library) {
    reviewed(`${binderList ? `<${binderList}>` : ""} {\n${entries.map(e => e.signature).join("\n")}\n}`, declaration => {
      for (const m of declaration.members) {
        if (!ts.isMethodSignatureDeclaration(m) && !ts.isPropertySignatureDeclaration(m)) continue;
        const name = nameOf(m);
        const stated = contract(m, positional(declaration));
        if (name !== null && stated !== null) contracts.push(`${name} ${stated}`);
      }
    });
  }
  const admitted = new Set<string>();
  for (const { member, binders } of merged) {
    const name = nameOf(member);
    const stated = contract(member, binders);
    if (name === null || stated === null || !contracts.includes(`${name} ${stated}`))
      return { refusal: `'${name}'`, admitted: new Set() };
    admitted.add(name);
  }
  return { refusal: null, admitted };
}

function prototype(checker: Checker, at: Node, library: SpecLibrary, proto: Prototype): TypeDefinition {
  const declared = (name: string) => {
    const symbol = checker.resolveName(name, SymbolFlags.Interface, at, false);
    const parts = (symbol?.declarations ?? []).map(d => d.resolve())
      .filter((n): n is ts.InterfaceDeclaration => !!n && ts.isInterfaceDeclaration(n));
    if (!parts.length) throw Error(`the standard library declares no ${name}`);
    return parts;
  };
  // The interfaces the contract reads, each with the standard library's
  // bases its declarations name, are validated once (`mergeRefusal`).
  const validated = new Set<ts.InterfaceDeclaration>();
  // The members a merge states at the reviewed contract, by interface.
  const admitted = new Map<string, ReadonlySet<string>>();
  const standard = (parts: readonly ts.InterfaceDeclaration[]): void => {
    const [first] = parts;
    if (!first || validated.has(first)) return;
    validated.add(first);
    const merge = mergeRefusal(checker, library.libraryFile, parts, library.reviewed);
    if (merge.refusal) throw Error(mergeMessage(first.name.text, merge.refusal));
    admitted.set(first.name.text, merge.admitted);
    // A merged part's bases are the merge's, which `mergeRefusal` reads.
    for (const part of parts.filter(p => library.libraryFile(p.getSourceFile())))
      for (const clause of part.heritageClauses ?? [])
        for (const base of clause.types) standard(interfacesOf(checker, base.expression));
  };
  const libraries = new Map<string, ts.InterfaceDeclaration[]>();
  const libraryOf = (name: string) => {
    const known = libraries.get(name);
    if (known) return known;
    const parts = declared(name);
    standard(parts);
    libraries.set(name, parts);
    return parts;
  };
  const interfaceOf = (name: "Iterator" | "IterableIterator") => {
    const parts = declared(name);
    standard(parts);
    const [first] = parts;
    if (!first) throw Error(`the standard library declares no ${name}`);
    return first;
  };

  // Each entry's trust fields are checked as the library spec is loaded, at the
  // effects its signatures state (`checkTrust`).
  for (const entry of proto.entries)
    checkTrust(`${entry.from}.prototype.${entry.name}`, entry.trust,
      entry.stated?.length ? entry.stated.map(s => s.effect ?? entry.effect) : [entry.effect]);
  const fields: Extract<TypeTerm, { k: "object" }>["fields"] = [];
  for (const entry of proto.entries) {
    // The reviewed declaration is the library's: a merged one is validated
    // by its contract (`mergeRefusal`), never selected by its spelling.
    const named: { member: ts.MethodSignatureDeclaration; source: ts.SourceFile }[] = [];
    for (const part of libraryOf(entry.from)) {
      if (!library.libraryFile(part.getSourceFile())) continue;
      for (const m of part.members) {
        if (!ts.isMethodSignatureDeclaration(m)) continue;
        const mName = ts.isIdentifier(m.name) ? m.name.text : m.name.getText(part.getSourceFile());
        if (mName === entry.name) named.push({ member: m, source: part.getSourceFile() });
      }
    }
    if (!named.length) {
      // A member the project's standard library does not declare, as `at`
      // before ES2022, is part of the prototype where a merge states it at
      // the reviewed contract: read from the reviewed signature.
      if (!admitted.get(entry.from)?.has(entry.name)) continue;
      library.reviewed(` {\n${entry.signature}\n}`, declaration => {
        const [member] = declaration.members;
        if (!member || !ts.isMethodSignatureDeclaration(member) || !ts.isIdentifier(member.name))
          throw Error(`${entry.from}.${entry.name}: its reviewed signature is no method`);
        fields.push(...field(entry, member, member.getSourceFile()));
      });
      continue;
    }
    const found = named.filter(({ member, source }) =>
      member.getText(source).trim() === entry.signature);
    const [only, ...more] = found;
    if (!only || more.length)
      throw Error(`${entry.from}.${entry.name} is not declared as reviewed: ${entry.signature}`);
    fields.push(...field(entry, only.member, only.source));
  }
  return { declaration: proto.identity, parameters: [], bases: [],
    expression: { k: "object", fields, stringIndex: null, calls: [], span: [0, 0] } };

  /** The prototype's field of `entry`, read from its declaration `member`. */
  function field(entry: SpecEntry, member: ts.MethodSignatureDeclaration, source: ts.SourceFile):
      Extract<TypeTerm, { k: "object" }>["fields"] {
    // The library's own result interface (`ArrayIterator<T>`), read as
    // `Iterator<T>`, is validated with its chain as the contract's.
    if (entry.resultAs && library.libraryFile(source) && member.type && ts.isTypeReferenceNode(member.type))
      standard(interfacesOf(checker, member.type.typeName));
    const span: [number, number] = [0, 0];
    const own = entry.binders ?? (member.typeParameters ?? []).map(p => p.name.text)
      .filter(name => !entry.unbound?.includes(name));
    // The member's own binders lead, as its declaration lists them, so an
    // explicit type argument list instantiates them in order; the
    // prototype's binders follow, fixed by the receiver.
    const binders = [...own, ...proto.binders];
    const scope: TermScope = {
      source,
      annotation: false,
      fail: (_node, message) => { throw Error(`${message} in ${entry.from}.${entry.name}`); },
      named: (node, pos) => {
        if (ts.isIdentifier(node.typeName) && binders.includes(node.typeName.text) &&
            !node.typeArguments?.length)
          return { k: "binder", name: node.typeName.text, span: pos };
        throw Error(`${entry.from}.${entry.name} names a type the library spec does not read`);
      },
    };
    const receiver = proto.receiver(entry.from);
    const nameOf = (p: ts.ParameterDeclaration) => ts.isIdentifier(p.name) ? p.name.text : "";
    const parameters = member.parameters.filter(p => !entry.drop?.includes(nameOf(p)));
    // The weaker result: the interface at the declared result's one argument
    // (`[number, T]` of `entries(): ArrayIterator<[number, T]>`).
    const resultArgument = (): TypeTerm => {
      const declared = member.type;
      const [argument, ...others] = declared && ts.isTypeReferenceNode(declared) ? declared.typeArguments ?? [] : [];
      if (!argument || others.length) throw Error(`${entry.from}.${entry.name} has no element type to state`);
      return typeTerm(scope, argument, member);
    };
    // A prototype's iterator is no collection's: its result is a library interface.
    if (entry.resultAs === "NativeIterator") throw Error(`${entry.from}.${entry.name}: a prototype states no collection iterator`);
    const stated = entry.result ?? (entry.resultAs
      ? library.reference(interfaceOf(entry.resultAs), [resultArgument()], span)
      : entry.resultIsReceiver ? receiver : undefined);
    const forms = entry.stated
      ? entry.stated.map(f => ({ k: "function", effect: f.effect ?? entry.effect ?? proto.effect, receiver: f.receiver ?? null,
          params: f.params, rest: f.rest ?? null, result: f.result,
          span } satisfies Extract<TypeTerm, { k: "function" }>))
      : signatures(scope, parameters, entry.resultAs ? undefined : member.type, member, span, false, stated)
          .map(f => ({ ...f, effect: entry.effect ?? proto.effect }));
    const [first] = forms;
    if (!first)
      throw Error(`${entry.from}.${entry.name} requires a nonempty supported signature family`);
    // Several forms of a member without binders are their intersection
    // (`split`'s non-empty form beside its general one).
    const type: TypeTerm = binders.length
      ? { k: "scheme", binders: binders.map(name => ({ name, bound: entry.bounds?.get(name) ?? null, resolution: null, default: null, span })),
          signatures: forms.map(f => ({ ...f, receiver: f.receiver ?? receiver })), span }
      : oneTerm(forms.map(f => ({ ...f, receiver: f.receiver ?? receiver })), span);
    const key = ts.isComputedPropertyName(member.name) &&
        (ts.isPropertyAccessExpression(member.name.expression) || ts.isIdentifier(member.name.expression))
      ? { symbol: library.symbol(member.name.expression) } : entry.name;
    return [{ name: key, optional: false, readonly: true, type, span }];
  }
}
