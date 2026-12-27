// Internal type wrappers used only inside declarative foreign contract files
// (`tools/contracts/*.d.ts`). User-facing annotation types stay in
// `tools/resolvable.d.ts`.
//
// Each alias erases to a standard TypeScript type so `tsc` checks every
// contract file strictly while `tools/foreign-contracts.mts` reads the wrapper
// names into TScert's internal contract terms (`TypeTerm` and `CallEffect`).

/** An array whose spine may hold holes (`presence: "sparse"`). */
export type Sparse<T> = T;

/** An object whose own keys are exactly its declared fields (`ownKeysT ⟨true, keys⟩`),
 * excluding extra properties such as `[Symbol.iterator]`. */
export type Exact<T> = T;

/** Return wrapper stating `fresh: true` and `freshRegion: true` (a newly
 * allocated array whose spine and region are fresh). */
export type FreshRegion<T> = T;

/** Return wrapper stating `freshObject: true` (a newly allocated object). */
export type FreshObject<T> = T;

/** Return wrapper stating `freshBuffer: true` (a newly allocated backing
 * ArrayBuffer for a typed array view). */
export type FreshBuffer<T> = T;

/** Values excluding host objects (`atom("nonHost")`). */
export type NonHost = unknown;

/** Ordinary objects excluding host objects (`atom("nonHostObject")`). */
export type NonHostObject = object;

/** Any callable value (`{ k: "callable" }`, receiver of `Function.prototype`). */
export type Callable = (...args: never[]) => unknown;

/** A host collection iterator (`NativeCollectionIterator<T>`), mapped to
 * `resultAs: "NativeIterator"` on collection interface contracts. */
export type NativeIterator<T> = IterableIterator<T, undefined>;

/** Covariant reading view of a host `Set<T>` (`NativeSetView<T>`). */
export type NativeSetView<T> = ReadonlySet<T>;

/** Covariant reading view of a host `Map<K, V>` (`NativeMapView<K, V>`). */
export type NativeMapView<K, V> = ReadonlyMap<K, V>;

/** Structural sync iterable consumed at top effect (`SyncIterable<T>`). */
export type SyncIterable<T> = Iterable<T>;

/** Return wrapper for a type-guard promise about parameter `Index` (0-based),
 * usable inside `Effects<E, Guards<0, S>>`. */
export type Guards<Index extends number, T> = boolean;

/** Return wrapper for an assertion promise about parameter `Index` (0-based),
 * usable inside `Effects<E, Asserts<0, T>>`. */
export type Asserts<Index extends number, T> = void;

/** Self-receiver return type (`{ k: "self" }`), usable inside object-type
 * global declarations where TypeScript forbids `this`. */
export type Self = unknown;

/** Marks picked host-view methods as sync requests (`{ values: "any", spines: "grow" }`
 * on normal return). */
export type HostRequests<T> = T;

/** Marks picked host-view methods as symbol-table requests (`request: true`,
 * `table: true`: `ReadonlyMap<BrandedString, V>` read with `string` keys). */
export type HostTables<T> = T;

/** Effect footprint for a host method whose only mutations are those of its
 * callback arguments (`footprint: "callbacks"`, `onThrow: "top"`). */
export type Callbacks = { readonly values: "any"; readonly spines: "any" };
