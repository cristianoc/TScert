/** `async`, `await`, `for...of`, argument spreads, array pattern slices and
 * `for...in` as trusted steps (SOURCE-CONTRACTS.md, "Async functions and
 * await"; SOURCE-ELABORATION.md, "Loops and spreads over iterables",
 * "Patterns" and "Statement forms"). Each is a
 * call of an intrinsic, a value no source name can denote: the parser writes
 * the async ones, and Lean compiles a `for...of` to its calls. The declaration
 * reader lists the intrinsics among the client's values at these signatures,
 * some over the standard library's `Promise`. Nothing checks them: like an
 * imported value's declared type, each is an assumption a result is relative
 * to.
 *
 * - `await e` is `%Await%(e)`: awaiting an awaitable value yields its
 *   observation (`X.Observed`): a stably non-thenable value itself, a native
 *   promise's fulfillment value, a value of its type argument, whatever that
 *   is. Other jobs may run in between, as they may during any call.
 * - `return e` in an async function is `return %AsyncReturn%(e)`: the promise
 *   the call returned settles to the fresh resolution of `e`
 *   (`X.Result`): `e` itself where it stays non-thenable, and what `e`
 *   settles to, resolved again, where it is a native promise. The lifetime
 *   `then` contract and the ordinary array invariant establish stability
 *   alongside primitives.
 * - Completing an async function is `return %AsyncComplete%()`: its promise
 *   settles to `undefined`, which `Promise<void>` admits.
 * - `for (const x of xs)` steps the iteration intrinsic the iterable's type
 *   picks (`iterationIntrinsic`): `%Iterate%(xs)` over an array, the array's
 *   iterator, which yields `{ value }` for each element in turn, reading the
 *   array's current length at each step, and then `null`. The others step
 *   the host's iterator of a string, a `Set`, a `Map` or a host collection
 *   iterator likewise. None of these iterators has a `return`, so a loop left
 *   early calls nothing.
 * - An argument spread `...x` of one of those others is `...%Spread:K%(x)`,
 *   the fresh array of what its iterator yields (`spreadName`).
 * - An array pattern's rest that is a slice, after `k` elements, is
 *   `%RestFrom:k%(xs)` (`restFromIntrinsic`).
 * - `for (const k in o)` is `for (const k of %ForIn%(o))`: the keys the loop
 *   visits, each a string, of any value (none for null or undefined).
 * - `for (const k in P) { const x = P[k]!; … }`, where the body reads the
 *   entry at the key before anything can change it and `P` still denotes the
 *   enumerated object there (`forInEntryReads` in the parser), steps
 *   `%Iterate:ForIn%(P)` instead, and the read is the step's value: over a
 *   dictionary, which
 *   holds no prototype, the keys the loop visits are its own, and each step
 *   yields a fresh `[key, value]` array, the value the one the dictionary
 *   holds under the key at the step. A plain object's prototype,
 *   `Object.prototype`, holds no enumerable key.
 * - `k in o` whose key TypeScript types as other than string literals is
 *   `%HasProperty%(k, o)`: whether `o`, an object, has the property the key
 *   converts to, its own or an inherited one, as the host answers it. The
 *   conversion of a string, a number or a symbol runs no code, and neither
 *   does the lookup on the objects a program holds (no proxy, DESIGN.md
 *   "Trust surface"); the answer is a Boolean, which narrows nothing.
 * - `b[k]` of a view of bytes at a key TypeScript types as `number` is
 *   `%ByteAt%(b, k)`, `b[k] = v` is `%ByteSet%(b, k, v)`, `b.length` is
 *   `%ByteLength%(b)`, and `b.subarray(begin, end)` is
 *   `%ByteSubarray%(b, begin, end)` (`library-types.mts`): the host's element
 *   read, element write, `length` getter and bounded `subarray` view.
 * - `o.k` and `o.k = v` of a 2D context at a key its host getter or setter
 *   reads or writes are `%CanvasGet:k%(o)` and `%CanvasSet:k%(o, v)`
 *   (`library-types.mts`), and `typeof X` of a DOM global some hosts do not
 *   define is `%TypeOf:X%()` (`library-globals.mts`).
 * - `xs[k]` of an array or a tuple at a key TypeScript types as `number` (no
 *   literal) is `%ElementAt%(xs, k)`: the property the number names, an
 *   element where it is an index below the length, an own property of
 *   another numeric key, which `Array<T>`'s declared `[n: number]: T` says
 *   holds a `T`, else `undefined`, since the built-in `Array.prototype` and
 *   `Object.prototype` own no numeric key. The read runs no code (no
 *   accessor or proxy, DESIGN.md "Trust surface").
 * - `o.k` where TypeScript types `o` as `object` narrowed by `"k" in o`
 *   tests (`object & Record<"k", unknown>`, also expressible by annotation),
 *   or a read a test `"k" in o` makes syntactically eligible where an arm
 *   of `o`'s type at the test states no `k`, at a key in
 *   `auditedOpenReadKeys` or, on a receiver each arm of which states the key
 *   or is of the host package, `receiverOpenReadKeys`, is `%Read:k%(o)` (`openReadIntrinsic`):
 *   the value the lookup of `k` on `o` finds, at `unknown`. It preserves the
 *   modeled heap by the cross-family key audit and open-read restriction
 *   (SOURCE-CONTRACTS.md, "Open reads"): along every receiver's chain the
 *   key finds absence, a data property or an audited transparent host getter.
 *
 * The audited library-globals spec (`library-globals.mts`) reads some
 * members as these: `Promise.resolve(v)` is `%PromiseResolve%(v)`, which
 * retains a native promise through its constructor identity path or freshly
 * resolves a stably non-thenable value: a promise of `v`'s observation, what
 * awaiting `v` yields. `Promise.resolve()` is
 * `%AsyncComplete%()`, and
 * `Promise.all(ps)` is `%PromiseAll%(ps)`: a promise of the array of what
 * the promises settle to, in order, settling once each has. The array is
 * fresh and owns no `then`, so it is not adopted. `Promise.reject(r)` is
 * `%PromiseReject%(r)`, a promise rejected with `r`, whose await throws, and
 * `new Promise(executor)` is `%NewPromise%(executor)`: the executor is
 * called at once with the promise's resolving functions, and resolving
 * settles the promise to a primitive. `Symbol.for(k)` is `%SymbolFor%(k)`,
 * the registry's symbol for the string `k`, and `Symbol.keyFor(s)` is
 * `%SymbolKeyFor%(s)`, the string the registry holds `s` under, or
 * `undefined`: neither reads its receiver, and a string or a symbol argument
 * converts without running code. */
import { join } from "node:path";
import type { SourceTypeParameter, TypeDefinition, TypeTerm } from "./declaration-types.mts";
import { resolutionSlots, resolvableSlots } from "./type-term.mts";
import { emptyFootprint, emptyEffect, exactWritePre, footprintEffect, frameEffect, ordinaryEffect, viewBufferWriteFrame } from "./type-graph.mts";
import { viewKinds, views, canvasContext, canvasGetters, canvasSetters, domSetters, segmentData, segments, typeCompanions, typeRegistry } from "./library-types.mts";
import { nativeBounds } from "./named-record.mts";
import { loadIntrinsicContracts, type IntrinsicContract } from "./foreign-contracts.mts";
import { moduleLocation } from "./url-strings.mts";
import { checkTrust, signatureEffects, throwBound, withinB, type BuiltinTrust } from "./builtin-trust.mts";

export const intrinsicModule = "tscert/intrinsics";
export const awaitName = "%Await%";
export const asyncReturnName = "%AsyncReturn%";
export const promiseResolveName = "%PromiseResolve%";
/** The file declaring `Resolvable`, the bound that makes a type parameter
 * resolution-qualified, recognized by this declaration's identity. Every
 * project a program writing it is checked in lists the file. */
export const resolvableDeclaration: string = join(moduleLocation(import.meta.dirname), "resolvable.d.ts");
/** The intrinsics typed through a resolution descriptor, which need the
 * stable family `%Stable%` and the native `Promise`. */
export const resolutionIntrinsics: readonly string[] = ["%Await%", "%AsyncReturn%", "%PromiseResolve%"];
export const asyncCompleteName = "%AsyncComplete%";
export const iterateName = "%Iterate%";
const iteratePrefix = "%Iterate:";
const spreadPrefix = "%Spread:";
export const iterateStringName = "%Iterate:string%";
export const iterateSetName = "%Iterate:Set%";
export const iterateMapName = "%Iterate:Map%";
export const iterateIteratorName = "%Iterate:Iterator%";
export const iterateRegExpStringName = "%Iterate:RegExpString%";
export const iterateSegmentsName = "%Iterate:Segments%";
export const forInName = "%ForIn%";
export const iterateForInName = "%Iterate:ForIn%";
export const hasPropertyName = "%HasProperty%";
export const elementAtName = "%ElementAt%";
export const byteAtName = "%ByteAt%";
export const byteLengthName = "%ByteLength%";
export const byteSetName = "%ByteSet%";
export const byteSubarrayName = "%ByteSubarray%";
export const byteFillName = "%ByteFill%";
export const byteCopyWithinName = "%ByteCopyWithin%";
export const byteCopyName = "%ByteCopy%";
export const typeOfDocumentName = "%TypeOf:document%";
export const typeOfNavigatorName = "%TypeOf:navigator%";
export const typeOfOffscreenCanvasName = "%TypeOf:OffscreenCanvas%";
export const promiseAllName = "%PromiseAll%";
export const promiseRejectName = "%PromiseReject%";
export const newPromiseName = "%NewPromise%";
export const newDateTimeFormatName = "%NewDateTimeFormat%";
export const newSegmenterName = "%NewSegmenter%";
export const newPrivateBufferName = "%NewPrivateBuffer%";
export const newPrivateDataViewName = "%NewPrivateDataView%";
export const symbolForName = "%SymbolFor%";
export const symbolKeyForName = "%SymbolKeyFor%";
/** `e instanceof C` of a class `C` a block declares: whether the prototype
 * object this evaluation of the declaration allocated is on `e`'s prototype
 * chain, a Boolean that states nothing of `e` (SOURCE-ELABORATION.md, "A
 * class declared in a block"). */
export const ordinaryHasInstanceName = "%OrdinaryHasInstance%";
/** `e instanceof Error`: whether `Error.prototype` is on `e`'s prototype
 * chain, a Boolean that states nothing of `e`. */
export const instanceOfErrorName = "%InstanceOf:Error%";
/** `e instanceof Map` and `e instanceof Set`: whether the realm's
 * `Map.prototype` or `Set.prototype` is on `e`'s prototype chain, a Boolean
 * that, `true`, promises `e` the host collection's reading view, by the host
 * assumption that a value passing the test is a host collection
 * (`instanceOfCollection`). */
export const instanceOfMapName = "%InstanceOf:Map%";
export const instanceOfSetName = "%InstanceOf:Set%";
/** `Reflect.ownKeys(o)` of a value that is no host object: its
 * [[OwnPropertyKeys]], which runs no code on an ordinary object and on
 * ECMAScript's exotic objects but a proxy (none is held), as a fresh dense
 * array of strings and symbols; a primitive is a TypeError (SOURCE-CONTRACTS.md, "`Object` and `Reflect`"). */
export const ownKeysName = "%OwnKeys%";
/** `Object.getPrototypeOf(o) === Object.prototype` of a value that is no host
 * object: whether its [[GetPrototypeOf]] (after ToObject: a TypeError of
 * `null` or `undefined`), which runs no code on such a value, answers the realm's
 * `Object.prototype`, a Boolean that hands the program no prototype and
 * states nothing of `o`; `!==` is its negation. */
export const prototypeIsObjectName = "%PrototypeIs:Object%";
/** `Object.getOwnPropertyDescriptor(o, k)?.value` bound to a `const` read
 * only through `typeof … === "string"`: the string `o` holds at its own
 * key `k` as a data property, `undefined` where `o` owns no data property
 * there or holds another value (SOURCE-CONTRACTS.md, "`Object` and
 * `Reflect`"). ToObject of `o` (a TypeError of `null` or `undefined`), the
 * key's conversion, which runs no code of a string, number or symbol, and
 * [[GetOwnProperty]], which calls no getter and runs no code (no object is
 * a proxy): no value of `o`'s fields reaches the program but a string. */
export const ownStringName = "%OwnString%";
/** A failing `assert(v, m)` of `node:assert/strict`, lowered as `if (!v)
 * throw %AssertionFailure%(m)`: the fresh `AssertionError`. */
export const assertionFailureName = "%AssertionFailure%";
/** A checked access of an early binding that finds it uninitialized
 * (SOURCE-ELABORATION.md, "Lexical bindings before initialization"): allocates a
 * `ReferenceError` by the realm's intrinsic constructor, whatever a source
 * binding of that name holds, and throws it. */
export const throwUninitializedName = "%ThrowUninitialized%";
/** `import.meta.url`, `.dirname` and `.filename` read, and
 * `import.meta.resolve(s)` called (SOURCE-CONTRACTS.md, "Module
 * metadata"): each a value at `unknown`, stating no effect. */
export const importMetaUrlName = "%ImportMeta:url%";
export const importMetaDirnameName = "%ImportMeta:dirname%";
export const importMetaFilenameName = "%ImportMeta:filename%";
export const importMetaResolveName = "%ImportMeta:resolve%";
/** `new URL(input, base).href` and `pathToFileURL(path).href`, the `href`
 * read directly on the URL the call makes (SOURCE-CONTRACTS.md, "Node's
 * `URL`"): the URL's serialization, a string. The URL reaches no other
 * code, so its `href` getter is `URL.prototype`'s and serializes the parsed
 * record. The construction's effect is the entry's: empty on normal return
 * for `new URL`, none stated for `pathToFileURL`. */
/** `new Array<T>(n).fill(v)`, the construct written directly as the
 * receiver of a `fill` of one argument (SOURCE-CONTRACTS.md, "`new Array`
 * filled at once"): `%ArrayFilled%(%ArrayLength%(n), v)`. `%ArrayLength%` is
 * ArrayCreate's check of the length, a RangeError where `n` is no array
 * length, and otherwise `n`; `%ArrayFilled%` allocates the array and defines
 * each of its indices as `v`, a fresh dense array no code reached before. */
export const arrayLengthName = "%ArrayLength%";
export const arrayFilledName = "%ArrayFilled%";
export const urlHrefName = "%URL:href%";
export const pathToFileHrefName = "%PathToFileURL:href%";

type Signature = Extract<TypeTerm, { k: "function" }>;
type AtomName = Extract<TypeTerm, { k: "atom" }>["name"];
const span: [number, number] = [0, 0];
const atom = (name: AtomName): Effects<{ values: "any"; spines: "grow" }, TypeTerm> => ({ k: "atom", name, span });
const binder: TypeTerm = { k: "binder", name: "T", span };
const either = (...parts: TypeTerm[]): TypeTerm => ({ k: "union", span, parts });
const fn = (params: TypeTerm[], result: TypeTerm): Effects<{ values: "any"; spines: "grow" }, Signature> =>
  ({ k: "function", effect: ordinaryEffect, receiver: null, params, rest: null, result, span });
/** The values no object is: a promise resolved with one settles to it. */
const primitives: AtomName[] = ["null", "undefined", "boolean", "number", "string", "bigint", "symbol"];
const primitive: TypeTerm = { k: "union", span, parts: primitives.map(atom) };
/** The types no thenable inhabits: primitives, arrays (whose prototype holds
 * no `then`, and to which no step adds one), and objects whose `then` reads
 * a primitive or nothing. Fresh resolution preserves its literal payload
 * type at these types; resolving a thenable adopts its result. */
export const nonThenable: TypeTerm = { k: "union", span, parts: [...primitives.map(atom),
  { k: "object", span, stringIndex: null, calls: [],
    fields: [{ name: "then", optional: true, readonly: true, type: primitive, span }] },
  { k: "array", presence: "readable", readonly: true, element: atom("unknown"), span }] };

/** `%Stable%`, the stable non-thenable family `N` resolution descriptors are
 * relative to: a stable input is its own observation and result
 * (SOURCE-CONTRACTS.md, "Implied bounds"). Listed as a type of the intrinsic
 * module wherever a descriptor is checked; Lean reads it by this identity. */
export const stableDefinition: TypeDefinition = {
  declaration: { module: "tscert/intrinsics", name: "%Stable%", span },
  parameters: [], bases: [], expression: nonThenable };

/** `() => { readonly value: E } | null`: an iterator step, `null` at the end. */
/** A step of an iterator, called with the iterator as its receiver. */
const stepOf = (element: TypeTerm): Signature => ({ ...fn([], { k: "union", span, parts: [
  { k: "object", span, stringIndex: null, calls: [],
    fields: [{ name: "value", optional: false, readonly: true, type: element, span }] },
  atom("null")] }), receiver: atom("unknown") });
const step: Signature = stepOf(binder);

/** An iteration intrinsic beyond arrays, which a `for...of` steps where
 * TypeScript types its iterable as a string, a `Set`, a `Map`, or a host
 * collection iterator (`SetIterator`, `MapIterator`, which a `Set`'s or a
 * `Map`'s library-spec members return as the marked native collection iterator,
 * `nativeCollection`, the parameter of `%Iterate:Iterator%`): each yields `{ value }` for what the host's iterator yields,
 * in turn, and then `null`, and none has a `return`.
 *
 * - A string's iterator yields its code points, each a string of one or two
 *   code units (the model's strings hold no lone surrogate, and the result
 *   is claimed only at `string`).
 * - A `Set`'s yields its elements in insertion order, one added during the
 *   loop included; a `Map`'s a fresh `[key, value]` array per entry. Each
 *   takes the collection at its reading view (`NativeSetView<T>`,
 *   `NativeMapView<K, V>`, `array-prototype.mts`), which a `Set<T>` and a
 *   `Map<K, V>` meet, and which states the native collection iterator its
 *   `[Symbol.iterator]` returns.
 * - A collection iterator is its own iterator (`%IteratorPrototype%`'s
 *   `[Symbol.iterator]` returns it) and steps its collection.
 *
 * - A native regex's match iterator (`%Iterate:RegExpString%`), which
 *   `[Symbol.matchAll]` of a native regex returns, marked as such
 *   (`regexp.mts`): it steps a private clone of the regex with the standard
 *   `exec`, yielding each match. A structural iterator meets no marked type,
 *   so it is never stepped as this one.
 * - An `Intl.Segments`' iterator (`%Iterate:Segments%`), which its
 *   `[Symbol.iterator]`, `%IntlSegmentsPrototype%`'s, returns (ECMA-402,
 *   CreateSegmentIterator): it finds each next boundary of the string the
 *   `Segments` holds under the segmenter's granularity and yields a fresh
 *   `SegmentData` (`library-types.mts`); `%IntlSegmentIteratorPrototype%`
 *   and `%IteratorPrototype%` hold no `return`. The `Segments` type is a
 *   host object's, so no program object is stepped as one.
 *
 * A spread form, `%Spread:K%` for `%Iterate:K%` (`spreadName`), takes the
 * same parameter and gives the fresh array of what the step yields.
 *
 * Each runs no client code. Creating a step allocates it: the empty
 * footprint, with `freshObject` for the kinds whose `GetIterator` creates a
 * fresh iterator (`freshIteratorKinds`). A step of those kinds changes only
 * the iterator's own internal state (`receiverFields`); a step of any other
 * kind (and a spread, which steps to the end) writes only the iterator's own
 * position and, for a match iterator, its clone's `lastIndex`, each a number,
 * and allocates what it yields: `{value: any, spine: keep}`
 * (SOURCE-CONTRACTS.md, "Native footprints").
 * `view` gives a host collection's reading view at arguments,
 * `nativeMatches` the native match iterator of an element type.
 * Each is listed only for a file that iterates such a value. */
export function iterationIntrinsic(name: string, view: (kind: "Set" | "Map", args: TypeTerm[]) => TypeTerm,
    nativeMatches: (element: TypeTerm) => TypeTerm, nativeCollection: (element: TypeTerm) => TypeTerm):
    { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: Signature } {
  const spread = name.startsWith(spreadPrefix);
  const kind = spread ? iteratePrefix + name.slice(spreadPrefix.length) : name;
  // One kind's quantifiers, parameter and element, its binders named with
  // `suffix`, so that the kinds of a union's iteration bind apart.
  const part = (kind: string, suffix: string): [SourceTypeParameter<TypeTerm>[], TypeTerm, TypeTerm] => {
    const quantified = (name: string): [SourceTypeParameter<TypeTerm>, TypeTerm] =>
      [{ name: name + suffix, bound: null, resolution: null }, { k: "binder", name: name + suffix, span }];
    const [tq, t] = quantified("T");
    const [kq, key] = quantified("K");
    const [vq, value] = quantified("V");
    return kind === iterateStringName ? [[], atom("string"), atom("string")]
      : kind === iterateName ? [[tq], { k: "array", presence: "readable", readonly: true, element: t, span }, t]
      : kind === iterateSetName ? [[tq], view("Set", [t]), t]
      : kind === iterateMapName ? [[kq, vq], view("Map", [key, value]),
        { k: "tuple", presence: "dense", readonly: false, required: [key, value], optional: [], rest: null, span }]
      : kind === iterateIteratorName ? [[tq], nativeCollection(t), t]
      : kind === iterateRegExpStringName ? [[tq], nativeMatches(t), t]
      : kind === iterateSegmentsName ? [[], segments, segmentData]
      : (() => { throw Error(`no iteration intrinsic ${name}`); })();
  };
  // A union's iteration (`unionIterationName`) takes any of its kinds'
  // iterables and steps it as that kind's intrinsic does.
  const kinds = spread ? [kind] : unionIterationKinds(kind) ?? [kind];
  // Each kind's part, its suffix its position among several.
  const parts: [SourceTypeParameter<TypeTerm>[], TypeTerm, TypeTerm][] = [];
  for (const k of kinds) parts.push(part(k, kinds.length > 1 ? String(parts.length) : ""));
  const typeParams = parts.flatMap(([q]) => q);
  const only = parts.length === 1 ? parts[0] : undefined;
  const param = only ? only[1] : either(...parts.map(([, p]) => p));
  const element = only ? only[2] : either(...parts.map(([, , e]) => e));
  // The step, or, for a spread, the fresh array of what the step yields until
  // it yields `null`, as `...` collects it.
  const changesValues = footprintEffect({ value: "any", spine: "keep" });
  const freshIterator = !spread && kinds.every(k => freshIteratorKinds.has(k));
  const fieldsStep = !spread && !freshIterator && kinds.every(k => freshIteratorKinds.has(k) || k === iterateIteratorName);
  const createEffect = freshIterator ? footprintEffect(emptyFootprint, { freshObject: true, preservesPublic: true, preservesPublicHeap: true }) : emptyEffect;
  const stepEffect = freshIterator
    ? footprintEffect(emptyFootprint, { receiverFields: true, preservesPublic: true, preservesPublicHeap: true })
    : fieldsStep
      ? footprintEffect(emptyFootprint, { preservesPublic: true, preservesPublicHeap: true })
      : changesValues;
  const type: Signature = spread
    ? { ...fn([param], { k: "array", presence: "dense", readonly: false, element, span }), effect: changesValues }
    : { ...fn([param], { ...stepOf(element), effect: stepEffect }), effect: createEffect };
  // Creating a step allocates it and a spread writes only what it allocates
  // and the position of an iterator it creates: each kind within row (b),
  // `onThrow` as the stated effects bound a throw (`throwBound`).
  checkTrust(name, withinB(kinds.map(k => iterationSpecs.get(k) ?? "").every(Boolean)
    ? kinds.map(k => iterationSpecs.get(k)).join("; ") : "", throwBound(signatureEffects(type))), signatureEffects(type));
  return { name, typeParams, type };
}

/** Iteration kinds whose `GetIterator` allocates a fresh iterator object and
 * whose step updates only that iterator's own internal state
 * (SOURCE-CONTRACTS.md, "Native footprints"). Excludes `%Iterate:Iterator%`
 * (returns `this`, the existing iterator) and `%Iterate:RegExpString%`
 * (returns `this` and steps its private cloned regex's `lastIndex`). */
const freshIteratorKinds: ReadonlySet<string> = new Set([
  iterateName, iterateStringName, iterateSetName, iterateMapName, iterateSegmentsName,
]);

/** The section of the specification each iteration kind's step follows,
 * against which its trust fields are checked (`builtin-trust.mts`). */
const iterationSpecs: ReadonlyMap<string, string> = new Map([
  [iterateName, "ECMA-262 sec-createarrayiterator, sec-%arrayiteratorprototype%.next"],
  [iterateStringName, "ECMA-262 sec-string.prototype-%symbol.iterator%, sec-%stringiteratorprototype%.next"],
  [iterateSetName, "ECMA-262 sec-set.prototype.values, sec-%setiteratorprototype%.next"],
  [iterateMapName, "ECMA-262 sec-map.prototype.entries, sec-%mapiteratorprototype%.next"],
  [iterateIteratorName, "ECMA-262 sec-%iteratorprototype%-%symbol.iterator%, sec-%arrayiteratorprototype%.next, sec-%setiteratorprototype%.next, sec-%mapiteratorprototype%.next"],
  [iterateRegExpStringName, "ECMA-262 sec-%regexpstringiteratorprototype%.next, sec-regexpexec"],
  [iterateSegmentsName, "ECMA-402 sec-%intlsegmentsprototype%-%symbol.iterator%, sec-%intlsegmentiteratorprototype%.next"],
]);

/** The iteration of a `for...of` over a union of host kinds no one
 * intrinsic steps (an array beside a `Map`, a `Set` beside its iterator):
 * the kinds' intrinsics' names, joined by `|` in the order given. JavaScript
 * steps whichever iterator GetIterator gives, each one its kind's, so the
 * union intrinsic takes the union of the kinds' parameters, each kind's
 * binders apart, and steps what the value is as that kind's intrinsic does,
 * yielding the union of their elements; none has a `return`. Where every kind
 * is in `freshIteratorKinds`, creation states `freshObject` and the step
 * `receiverFields`; where every kind is in `freshIteratorKinds` or
 * `%Iterate:Iterator%`, creation and the step state the empty footprint;
 * otherwise creation states the empty footprint and the step
 * `{value: any, spine: keep}`. */
export const unionIterationName = (kinds: readonly string[]): string => kinds.join("|");
/** The kinds of a union's iteration, or `undefined` for one kind's. */
export function unionIterationKinds(name: string): string[] | undefined {
  const kinds = name.split("|");
  return kinds.length > 1 && kinds.every(k => unionIterationParts.includes(k)) ? kinds : undefined;
}
/** The kinds a union's iteration may join: those whose intrinsic steps a
 * value of its parameter without client code. */
export const unionIterationParts: readonly string[] =
  [iterateName, iterateStringName, iterateSetName, iterateMapName, iterateIteratorName, iterateRegExpStringName,
    iterateSegmentsName];

/** The spread form of an iteration intrinsic: `...x` in an argument list, over
 * a value the step intrinsic `step` iterates, is `...%Spread:K%(x)`, a fresh
 * array of the elements the step yields, in order. */
export const spreadName = (step: string): string => spreadPrefix + step.slice(iteratePrefix.length);

/** The intrinsic an array pattern's rest after `k` elements steps where it is
 * a slice, a rest TypeScript types as no one tuple of required positions. */
const restFromName = (k: number): string => `%RestFrom:${k}%`;

/** `%RestFrom:k%<T>(xs: readonly [unknown?, …, unknown?, ...T[]]): T[]`, with
 * `k` optional positions: a fresh array of `xs`'s elements from `k` to its
 * current length. JavaScript steps the array's iterator on after the
 * pattern's `k` elements to the end, reading the length at each step; the
 * call, made after their reads and defaults, reads the current length as
 * that step does. The parameter states what the elements from `k` on are
 * whatever the first `k` hold, so a union of tuples of different lengths
 * meets it arm by arm: `[number] | [number, string]` at `T = string`.
 * The array invariant excludes own prototype members, including
 * `Symbol.iterator`, and numeric accessors; the standard array iterator
 * reads data elements and allocates its result without changing an old
 * location. The result is fresh, with an own position even for a hole in
 * the source (whose read yields undefined). */
export function restFromIntrinsic(k: number):
    { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: Signature } {
  const type: Signature = { ...fn([{ k: "tuple", presence: "readable", readonly: true, required: [], optional: Array.from({ length: k }, () => atom("unknown")),
      rest: binder, span }], { k: "array", presence: "readable", readonly: false, element: binder, span }),
      effect: footprintEffect(emptyFootprint, { fresh: true }) };
  checkTrust(restFromName(k), withinB("ECMA-262 sec-runtime-semantics-iteratorbindinginitialization, sec-createarrayiterator",
    throwBound(signatureEffects(type))), signatureEffects(type));
  return { name: restFromName(k), typeParams: [{ name: "T", bound: null, resolution: null }], type };
}

/** The string keys `Object.prototype` holds (Lean's `objectProtoKeys`): an
 * open read at one of them stays the model's read, which refuses it. */
export const objectProtoKeys: ReadonlySet<string> = new Set(["constructor", "__defineGetter__", "__defineSetter__",
  "hasOwnProperty", "__lookupGetter__", "__lookupSetter__", "isPrototypeOf", "propertyIsEnumerable", "toString",
  "valueOf", "__proto__", "toLocaleString"]);
export const openReadPrefix = "%Read:";
/** The intrinsic of an open read at `key`. */
export const openReadName = (key: string): string => `${openReadPrefix}${key}%`;
/** `%Read:k%(o: {} | typed array): unknown` within the empty footprint: the
 * value the lookup of the string key `k` on an object without call code
 * finds, its own or an inherited property's, or `undefined`; a typed array of
 * any format is such an object. The open-read restriction
 * (SOURCE-CONTRACTS.md, "Open reads") and the cross-family key audit justify
 * its empty effect, including when an audited getter executes. */
export function openReadIntrinsic(key: string):
    { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: Signature } {
  const typedArrays = (["uint8", "uint16", "int32", "float64"] as const).map((view): TypeTerm =>
    ({ k: "object", fields: [], stringIndex: null, calls: [], view, span }));
  const receiver: TypeTerm = { k: "union", parts: [{ k: "object", fields: [], stringIndex: null, calls: [], span }, ...typedArrays], span };
  const type: Signature = { ...fn([receiver], atom("unknown")), effect: footprintEffect(emptyFootprint, { noPrivLeak: true }) };
  checkTrust(openReadName(key), withinB("ECMA-262 sec-ordinaryget", throwBound(signatureEffects(type))), signatureEffects(type));
  return { name: openReadName(key), typeParams: [], type };
}

export const freezePrefix = "%Freeze:";
/** The intrinsic of `Object.freeze` of a fresh literal of the named fields
 * `keys`, in order. */
export const freezeName = (keys: readonly string[]): string => `${freezePrefix}${JSON.stringify(keys)}%`;
/** `%Freeze:[k₁,…,kₙ]%`, `∀A₁…Aₙ. ({readonly k₁: A₁, …, readonly kₙ: Aₙ})
 * => {readonly k₁: A₁, …, readonly kₙ: Aₙ}`: `Object.freeze` of a fresh
 * object literal of those named fields (SOURCE-CONTRACTS.md, "Library
 * globals"). On an ordinary object the host makes every own property
 * non-writable and non-configurable and the object non-extensible, runs no
 * code, and returns the object. The literal is the call's argument, so the
 * result is the only reference to it, at a type of views alone: no write
 * the model performs reaches it. No effect is stated. */
export function freezeIntrinsic(name: string):
    { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: Signature } {
  const written: unknown = JSON.parse(name.slice(freezePrefix.length, -1));
  if (!Array.isArray(written)) throw Error(`no freeze intrinsic ${name}`);
  const keys: string[] = [];
  for (const k of written) {
    if (typeof k !== "string") throw Error(`no freeze intrinsic ${name}`);
    keys.push(k);
  }
  const typeParams = keys.map((_, i): SourceTypeParameter<TypeTerm> => ({ name: `A${i}`, bound: null, resolution: null }));
  const record = (): TypeTerm => ({ k: "object", stringIndex: null, calls: [], span,
    fields: keys.map((key, i) => ({ name: key, optional: false, readonly: true, type: { k: "binder", name: `A${i}`, span }, span })) });
  return { name, typeParams, type: fn([record()], record()) };
}

/** A number's spelling as a literal: its `Number::toString`, which reads back
 * as the same double, and `-0` for negative zero, which that spells `0`. */
export function numberText(value: number): Effects<{ values: "any"; spines: "grow" }, string> {
  return Object.is(value, -0) ? "-0" : String(value);
}

/** The literal type of an enum member's value. */
export function literalTerm(value: string | number, at: [number, number]): Effects<{ values: "any"; spines: "grow" }, TypeTerm> {
  return typeof value === "string"
    ? { k: "literal", name: "string", text: value, span: at }
    : { k: "literal", name: "number", text: numberText(value), span: at };
}

/** An enum's members: each one's name, and its value where TypeScript
 * computes one (`getConstantValue`), `undefined` where it is known only at
 * run time. */
export type EnumMemberValue = { name: string; value: string | number | undefined };

/** Whether an enum's object holds the reverse mapping at its numeric values'
 * keys (SOURCE-CONTRACTS.md, "Enums"): `stated` where TypeScript's emit
 * builds it or its runtime object is checked to hold it, `none` for the
 * environment's object, of which the members alone are assumed. */
export type EnumReverse = "stated" | "none";

/** The object type of an enum one of whose members' values is known only at
 * run time, or of an enum another module or the environment declares: each
 * member a readonly field at its value's literal type, or at `number` where
 * its value is known only at run time (TypeScript requires such a member to
 * be a number); with `reverse` stated, O^ρ(E), also each
 * numeric value TypeScript computes a readonly field at `string` under its
 * `ToString`, which holds the name of a member with that value. The keys are
 * in JavaScript's order where they are known: array index keys ascending,
 * then the others as the emit creates them. A reverse key of a value known
 * only at run time is no field. */
export function enumMembersTerm(members: readonly EnumMemberValue[], at: [number, number], reverse: EnumReverse): Effects<{ values: "any"; spines: "grow" }, TypeTerm> {
  const fields = new Map<string, Extract<TypeTerm, { k: "object" }>["fields"][number]>();
  const names = new Set(members.map(m => m.name));
  for (const m of members) {
    fields.set(m.name, { name: m.name, optional: false, readonly: true,
      type: m.value === undefined ? { k: "atom", name: "number", span: at } : literalTerm(m.value, at), span: at });
    if (reverse === "none" || typeof m.value !== "number") continue;
    const key = String(m.value);
    // No member is named by a canonical numeric string (TS2452; `NaN` and
    // `Infinity` are no finite value's key), so a reverse key replaces none.
    if (names.has(key)) throw Error(`an enum member named ${key} would be replaced by a reverse mapping`);
    if (!fields.has(key))
      fields.set(key, { name: key, optional: false, readonly: true, type: { k: "atom", name: "string", span: at }, span: at });
  }
  const index = (k: string) => /^(0|[1-9][0-9]*)$/.test(k) && Number(k) < 4294967295;
  const keyed = [...fields].map(([key, field]) => ({ key, field }));
  return { k: "object", span: at, stringIndex: null, calls: [], fields: [
    ...keyed.filter(f => index(f.key)).sort((a, b) => Number(a.key) - Number(b.key)).map(f => f.field),
    ...keyed.filter(f => !index(f.key)).map(f => f.field),
  ] };
}

/** The intrinsic building the object of the enum `name` one of whose
 * members' values is known only at run time. */
export const enumIntrinsicName = (name: string): string => `%Enum:${name}%`;

/** `%Enum:E%(o: O°): O^ρ`, with `O°` and `O^ρ` the enum's `enumMembersTerm`
 * without and with its reverse keys: given the fresh object of its members
 * at their values, it returns that object with the reverse mapping
 * TypeScript's emit adds, for each numeric member in turn the property its
 * value's `ToString` names, holding the member's name. Those keys are
 * canonical numeric strings, none a member's name (the parser refuses a
 * member named `NaN` or `Infinity`, and TypeScript any other numeric name),
 * so every member keeps its field, and each key of a value TypeScript
 * computes holds the name of the last member with that value, a string. */
export function enumIntrinsic(name: string, members: readonly EnumMemberValue[]):
    { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: Signature } {
  const type: Signature = fn([enumMembersTerm(members, span, "none")], enumMembersTerm(members, span, "stated"));
  // TypeScript's emit stores member names, strings, into the object it is
  // passed: within row (b).
  checkTrust(enumIntrinsicName(name), withinB("TypeScript enum emit; ECMA-262 sec-ordinaryset", throwBound(signatureEffects(type))), signatureEffects(type));
  return { name: enumIntrinsicName(name), typeParams: [], type };
}

/** Static/fixed-signature verifier intrinsics loaded from the declarative
 * contract file `tools/contracts/intrinsics.d.ts`. */
const staticIntrinsics: readonly IntrinsicContract[] = loadIntrinsicContracts(
  join(moduleLocation(import.meta.dirname), "contracts", "intrinsics.d.ts"),
  { definitions: typeRegistry, companions: typeCompanions, viewsUnion: views },
);
const staticIntrinsicsByName: ReadonlyMap<string, IntrinsicContract> = new Map(
  staticIntrinsics.map(c => [c.name, c]),
);

/** **The intrinsics' trust fields** (`builtin-trust.mts`), by name: the 38
 * static intrinsics from `tools/contracts/intrinsics.d.ts`, the 9 host
 * accessors from `tools/contracts/types.d.ts`, and the 7 built-in calculus
 * primitives below (`%Await%`, `%AsyncReturn%`, `%PromiseResolve%`,
 * `%Iterate%`, `%ElementAt%`, `%ByteAt%`, `%ByteSet%`). */
export const intrinsicTrust: ReadonlyMap<string, BuiltinTrust> = new Map<string, BuiltinTrust>([
  // Built-in resolution intrinsics (bound to Lean's Resolvable/Awaitable descriptors)
  [awaitName, { onThrow: "footprint", stores: "other", callsArgs: "during", passesOwnAllocations: false,
    spec: "ECMA-262 sec-await, sec-performpromisethen" }],
  [asyncReturnName, { onThrow: "footprint", stores: "other", callsArgs: "during", passesOwnAllocations: false,
    spec: "ECMA-262 sec-promise-resolve-functions, sec-newpromiseresolvethenablejob" }],
  [promiseResolveName, withinB("ECMA-262 sec-promise-resolve", "footprint")],
  // Built-in array iterator primitive (paired with parametric iterationIntrinsic)
  [iterateName, withinB("ECMA-262 sec-createarrayiterator, sec-%arrayiteratorprototype%.next", "top")],
  // Built-in indexed element read/write primitives (emit IndexFact.element / bound / exactWritePre)
  [elementAtName, withinB("ECMA-262 sec-array-exotic-objects, sec-ordinaryget", "top")],
  [byteAtName, withinB("ECMA-262 sec-typedarray-exotic-objects-get-p-receiver, sec-typedarraygetelement", "top")],
  [byteSetName, withinB("ECMA-262 sec-typedarray-exotic-objects-set-p-v-receiver, sec-typedarraysetelement", "top")],
  // Declarative static intrinsics (`tools/contracts/intrinsics.d.ts`)
  ...staticIntrinsics.map((c): [string, BuiltinTrust] => [c.name, c.trust]),
  // Declarative host getters/setters (`tools/contracts/types.d.ts`)
  ...canvasGetters.map((g): [string, BuiltinTrust] => [g.intrinsic, g.trust]),
  ...canvasSetters.map((g): [string, BuiltinTrust] => [g.intrinsic, g.trust]),
  ...domSetters.map((g): [string, BuiltinTrust] => [g.intrinsic, g.trust]),
]);

/** The intrinsics' binders and signatures, given the standard library's
 * `Promise` applied to an argument and a host collection's reading view at
 * arguments. Static intrinsics come from `tools/contracts/intrinsics.d.ts` and
 * host accessors from `tools/contracts/types.d.ts`; only the built-in
 * resolution, array-iterator, and indexed element/byte primitives are
 * constructed here (`tools/contracts/README.md`, "Built-in exceptions"). */
export function intrinsics(promise: (argument: TypeTerm) => TypeTerm, needed: ReadonlySet<string>,
    view: (kind: "Set" | "Map" | "SyncIterable", args: TypeTerm[]) => TypeTerm):
  { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: TypeTerm }[] {
  // `X : Resolvable`: a binder owning its observation and result;
  // `X : Awaitable`: a binder owning its observation.
  const resolvedSlots = resolvableSlots("X");
  const awaitableSlots = resolutionSlots("X", "awaitable");
  const resolvable: SourceTypeParameter<TypeTerm> = { name: "X", bound: null, resolution: resolutionSlots("X", "resolvable") };
  const awaitable: SourceTypeParameter<TypeTerm> = { name: "X", bound: null, resolution: awaitableSlots };
  const input: TypeTerm = { k: "binder", name: "X", span };
  const observed: TypeTerm = { k: "binder", name: awaitableSlots.observation, span };
  const result: TypeTerm = { k: "binder", name: resolvedSlots.result, span };

  const builtinDefinitions: Record<string, () => { typeParams: SourceTypeParameter<TypeTerm>[]; type: TypeTerm }> = {
    // Built-in resolution intrinsics (`Resolvable`/`Awaitable` descriptors)
    [awaitName]: () => ({ typeParams: [awaitable], type: fn([input], observed) }),
    [asyncReturnName]: () => ({ typeParams: [resolvable], type: fn([input], promise(result)) }),
    [promiseResolveName]: () => ({ typeParams: [awaitable], type: fn([input], promise(observed)) }),
    // Built-in array iterator (`receiverFields` on freshly allocated iterator)
    [iterateName]: () => ({ typeParams: [{ name: "T", bound: null, resolution: null }],
      type: { ...fn([{ k: "array", presence: "readable", readonly: true, element: binder, span }],
        { ...step, effect: footprintEffect(emptyFootprint, { receiverFields: true, preservesPublic: true, preservesPublicHeap: true }) }),
        effect: footprintEffect(emptyFootprint, { freshObject: true, preservesPublic: true, preservesPublicHeap: true }) } }),
    // Built-in indexed element read (`IndexFact.bound` + `IndexFact.element`, plus clean-array bounds)
    [elementAtName]: () => {
      const arrayType: TypeTerm = { k: "array", presence: "readable", readonly: true, element: binder, span };
      const params: TypeTerm[] = [arrayType, atom("number")];
      return { typeParams: [{ name: "T", bound: null, resolution: null }],
        type: { k: "intersection", span, parts: [
          { ...fn(params, either(binder, atom("undefined"))), effect: footprintEffect(emptyFootprint, { noPrivLeak: true }) },
          { ...fn(params, binder), effect: footprintEffect(emptyFootprint, { preservesPublic: true, noPrivLeak: true, pre: [{ bound: { array: 1, index: 2, strict: true } }],
            ensures: [{ element: { value: 0, array: 2, index: { terms: [[{ kind: "value", slot: 3, path: [] }, 1]], offset: 0 } } }] }) },
          { ...fn(params, either(binder, atom("undefined"))),
            effect: footprintEffect(emptyFootprint, { noPrivLeak: true, preClean: [1], ...nativeBounds({
              params: [["array", arrayType], ["index", atom("number")]],
              result: either(binder, atom("undefined")),
              ensures: ["result === undefined || (safeInteger(index) && 0 <= index && index < array.length)"],
            }) }) },
        ] } };
    },
    // Built-in typed-array indexed read (`IndexFact.element` per view format)
    [byteAtName]: () => {
      const bounded = (viewType: TypeTerm, range: readonly [number, number] | null): TypeTerm => {
        const bounds = nativeBounds({
          params: [["view", viewType], ["index", atom("number")]],
          result: atom("number"),
          requires: ["safeInteger(index) && 0 <= index && index < view.length"],
          ensures: range === null ? [] : [`safeInteger(result) && ${range[0]} <= result && result <= ${range[1]}`],
        });
        return { ...fn([viewType, atom("number")], atom("number")),
          effect: footprintEffect(emptyFootprint, {
            noPrivLeak: true,
            pre: bounds.pre,
            ensures: [...bounds.ensures, { element: { value: 0, array: 2, index: { terms: [[{ kind: "value", slot: 3, path: [] }, 1]], offset: 0 } } }],
          }) };
      };
      return { typeParams: [], type: { k: "intersection", span, parts: [
        { ...fn([views, atom("number")], either(atom("number"), atom("undefined"))),
          effect: footprintEffect(emptyFootprint, { noPrivLeak: true, ...nativeBounds({
            params: [["view", views], ["index", atom("number")]],
            result: either(atom("number"), atom("undefined")),
            ensures: ["result === undefined || (safeInteger(index) && 0 <= index && index < view.length)"],
          }) }) },
        ...viewKinds.flatMap(({ type, range }): TypeTerm[] => range === null ? [] : [bounded(type, range)]),
        bounded(views, null),
      ] } };
    },
    // Built-in typed-array indexed write (`CallEffects.ElementKind` / `exactWritePre`)
    [byteSetName]: () => {
      const byteWriteFrame = viewBufferWriteFrame(1);
      return { typeParams: [], type: { k: "intersection", span, parts: [
        { ...fn([views, atom("number"), atom("number")], atom("number")),
          effect: frameEffect(byteWriteFrame, { elementWrite: "assign", preservesPublic: true, preservesPublicHeap: true, noPrivLeak: true }) },
        ...viewKinds.map(({ type, write }): TypeTerm => ({ ...fn([type, atom("number"), atom("number")], atom("number")),
          effect: frameEffect(byteWriteFrame, { elementWrite: write, preservesPublic: true, preservesPublicHeap: true, noPrivLeak: true, pre: exactWritePre(write) }) })),
      ] } };
    },
  };

  // Each needed name is looked up in a Map, which holds no inherited member.
  const byName = new Map<string, () => { typeParams: SourceTypeParameter<TypeTerm>[]; type: TypeTerm }>(
    Object.entries(builtinDefinitions),
  );
  for (const [name, contract] of staticIntrinsicsByName) {
    byName.set(name, () => ({ typeParams: contract.typeParams, type: contract.build(promise, view) }));
  }
  for (const g of canvasGetters)
    byName.set(g.intrinsic, () => ({ typeParams: [], type: { ...fn([canvasContext], g.type), effect: emptyEffect } }));
  for (const s of domSetters)
    byName.set(s.intrinsic, () => ({ typeParams: [], type: { ...fn([s.receiver, s.value], s.value), effect: emptyEffect } }));
  for (const s of canvasSetters)
    byName.set(s.intrinsic, () => ({ typeParams: [], type: { ...fn([canvasContext, s.value], s.value), effect: emptyEffect } }));

  const names = [...needed];
  const made: { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: TypeTerm }[] = [];
  for (const name of names) {
    const make = byName.get(name) ?? (name.startsWith(freezePrefix) ? () => freezeIntrinsic(name) : undefined);
    if (!make) throw Error(`no intrinsic ${name}`);
    const { typeParams, type } = make();
    checkTrust(name, name.startsWith(freezePrefix) ? withinB("ECMA-262 sec-object.freeze", throwBound(signatureEffects(type))) : intrinsicTrust.get(name),
      signatureEffects(type));
    made.push({ name, typeParams, type });
  }
  return made;
}
