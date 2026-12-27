// Declarative contracts for the standard library's collection, `Date`, and
// `Function.prototype` interfaces (`Set`, `WeakMap`, `Map`, `ReadonlySet`,
// `ReadonlyMap`, `Date`, `Function`; SOURCE-CONTRACTS.md, "Prototype contracts").
//
// Each member is checked verbatim against TypeScript's `lib.es*.d.ts` via
// `@reviewed` (or the member's own text when omitted).
import type { NativeIterator } from "./helpers.d.ts";

interface Set<T> {
  /**
   * @spec ECMA-262 sec-set.prototype.add
   * @reviewed add(value: T): this;
   * @preservesPublic
   */
  add(value: T): Effects<{ "this.size": "scalar" }, this>;

  /**
   * @spec ECMA-262 sec-set.prototype.clear
   * @reviewed clear(): void;
   * @preservesPublic
   * @preservesPublicHeap
   */
  clear(): Effects<{ "this.size": "scalar" }, void>;

  /**
   * @spec ECMA-262 sec-set.prototype.delete
   * @reviewed delete(value: T): boolean;
   * @preservesPublic
   * @preservesPublicHeap
   */
  delete(value: T): Effects<{ "this.size": "scalar" }, boolean>;

  /**
   * @spec ECMA-262 sec-set.prototype.foreach
   * @drop thisArg
   * @reviewed forEach(callbackfn: (value: T, value2: T, set: Set<T>) => void, thisArg?: any): void;
   */
  forEach(callbackfn: (value: T, value2: T, set: Set<T>) => void): void;

  /**
   * @spec ECMA-262 sec-set.prototype.has
   * @reviewed has(value: T): boolean;
   * @preservesPublicHeap
   */
  has(value: T): Effects<{}, boolean>;

  /** @spec ECMA-262 sec-get-set.prototype.size */
  readonly size: number;

  /** @spec ECMA-262 sec-set.prototype-%symbol.tostringtag% */
  readonly [Symbol.toStringTag]: string;

  /**
   * @spec ECMA-262 sec-set.prototype-%symbol.iterator%
   * @reviewed [Symbol.iterator](): SetIterator<T>;
   */
  [Symbol.iterator](): Effects<{}, NativeIterator<T>>;

  /**
   * @spec ECMA-262 sec-set.prototype.keys
   * @reviewed keys(): SetIterator<T>;
   */
  keys(): Effects<{}, NativeIterator<T>>;

  /**
   * @spec ECMA-262 sec-set.prototype.values
   * @reviewed values(): SetIterator<T>;
   */
  values(): Effects<{}, NativeIterator<T>>;

  /**
   * @spec ECMA-262 sec-set.prototype.entries
   * @reviewed entries(): SetIterator<[T, T]>;
   */
  entries(): Effects<{}, NativeIterator<[T, T]>>;
}

interface WeakMap<K, V> {
  /**
   * @spec ECMA-262 sec-weakmap.prototype.get
   * @reviewed get(key: K): V | undefined;
   * @preservesPublic
   * @preservesPublicHeap
   */
  get(key: K): Effects<{}, V | undefined>;

  /**
   * @spec ECMA-262 sec-weakmap.prototype.has
   * @reviewed has(key: K): boolean;
   * @preservesPublic
   * @preservesPublicHeap
   */
  has(key: K): Effects<{}, boolean>;

  /**
   * Writes only `[[WeakMapData]]` (no `size` property).
   * @spec ECMA-262 sec-weakmap.prototype.set
   * @reviewed set(key: K, value: V): this;
   * @preservesPublic
   */
  set(key: K, value: V): Effects<{}, this>;

  /**
   * @spec ECMA-262 sec-weakmap.prototype.delete
   * @reviewed delete(key: K): boolean;
   * @preservesPublic
   * @preservesPublicHeap
   */
  delete(key: K): Effects<{}, boolean>;

  /** @spec ECMA-262 sec-weakmap.prototype-%symbol.tostringtag% */
  readonly [Symbol.toStringTag]: string;
}

interface Map<K, V> {
  /**
   * @spec ECMA-262 sec-map.prototype.clear
   * @reviewed clear(): void;
   * @preservesPublic
   * @preservesPublicHeap
   */
  clear(): Effects<{ "this.size": "scalar" }, void>;

  /**
   * @spec ECMA-262 sec-map.prototype.delete
   * @reviewed delete(key: K): boolean;
   * @preservesPublic
   * @preservesPublicHeap
   */
  delete(key: K): Effects<{ "this.size": "scalar" }, boolean>;

  /**
   * @spec ECMA-262 sec-map.prototype.foreach
   * @drop thisArg
   * @reviewed forEach(callbackfn: (value: V, key: K, map: Map<K, V>) => void, thisArg?: any): void;
   */
  forEach(callbackfn: (value: V, key: K, map: Map<K, V>) => void): void;

  /**
   * @spec ECMA-262 sec-map.prototype.get
   * @reviewed get(key: K): V | undefined;
   * @preservesPublicHeap
   */
  get(key: K): Effects<{}, V | undefined>;

  /**
   * @spec ECMA-262 sec-map.prototype.has
   * @reviewed has(key: K): boolean;
   * @preservesPublicHeap
   */
  has(key: K): Effects<{}, boolean>;

  /**
   * @spec ECMA-262 sec-map.prototype.set
   * @reviewed set(key: K, value: V): this;
   * @preservesPublic
   */
  set(key: K, value: V): Effects<{ "this.size": "scalar" }, this>;

  /** @spec ECMA-262 sec-get-map.prototype.size */
  readonly size: number;

  /** @spec ECMA-262 sec-map.prototype-%symbol.tostringtag% */
  readonly [Symbol.toStringTag]: string;

  /**
   * @spec ECMA-262 sec-map.prototype-%symbol.iterator%
   * @reviewed [Symbol.iterator](): MapIterator<[K, V]>;
   */
  [Symbol.iterator](): Effects<{}, NativeIterator<[K, V]>>;

  /**
   * @spec ECMA-262 sec-map.prototype.keys
   * @reviewed keys(): MapIterator<K>;
   */
  keys(): Effects<{}, NativeIterator<K>>;

  /**
   * @spec ECMA-262 sec-map.prototype.values
   * @reviewed values(): MapIterator<V>;
   */
  values(): Effects<{}, NativeIterator<V>>;

  /**
   * @spec ECMA-262 sec-map.prototype.entries
   * @reviewed entries(): MapIterator<[K, V]>;
   */
  entries(): Effects<{}, NativeIterator<[K, V]>>;
}

interface ReadonlySet<T> {
  /**
   * @spec ECMA-262 sec-set.prototype.foreach
   * @drop thisArg
   * @reviewed forEach(callbackfn: (value: T, value2: T, set: ReadonlySet<T>) => void, thisArg?: any): void;
   */
  forEach(callbackfn: (value: T, value2: T, set: ReadonlySet<T>) => void): void;

  /** @spec ECMA-262 sec-set.prototype.has */
  has(value: T): boolean;

  /** @spec ECMA-262 sec-get-set.prototype.size */
  readonly size: number;

  /**
   * @spec ECMA-262 sec-set.prototype-%symbol.iterator%
   * @reviewed [Symbol.iterator](): SetIterator<T>;
   */
  [Symbol.iterator](): Iterator<T, undefined>;

  /**
   * @spec ECMA-262 sec-set.prototype.keys
   * @reviewed keys(): SetIterator<T>;
   */
  keys(): IterableIterator<T, undefined>;

  /**
   * @spec ECMA-262 sec-set.prototype.values
   * @reviewed values(): SetIterator<T>;
   */
  values(): IterableIterator<T, undefined>;

  /**
   * @spec ECMA-262 sec-set.prototype.entries
   * @reviewed entries(): SetIterator<[T, T]>;
   */
  entries(): IterableIterator<[T, T], undefined>;
}

interface ReadonlyMap<K, V> {
  /**
   * @spec ECMA-262 sec-map.prototype.foreach
   * @drop thisArg
   * @reviewed forEach(callbackfn: (value: V, key: K, map: ReadonlyMap<K, V>) => void, thisArg?: any): void;
   */
  forEach(callbackfn: (value: V, key: K, map: ReadonlyMap<K, V>) => void): void;

  /** @spec ECMA-262 sec-map.prototype.get */
  get(key: K): V | undefined;

  /** @spec ECMA-262 sec-map.prototype.has */
  has(key: K): boolean;

  /** @spec ECMA-262 sec-get-map.prototype.size */
  readonly size: number;

  /**
   * @spec ECMA-262 sec-map.prototype-%symbol.iterator%
   * @reviewed [Symbol.iterator](): MapIterator<[K, V]>;
   */
  [Symbol.iterator](): Iterator<[K, V], undefined>;

  /**
   * @spec ECMA-262 sec-map.prototype.keys
   * @reviewed keys(): MapIterator<K>;
   */
  keys(): IterableIterator<K, undefined>;

  /**
   * @spec ECMA-262 sec-map.prototype.values
   * @reviewed values(): MapIterator<V>;
   */
  values(): IterableIterator<V, undefined>;

  /**
   * @spec ECMA-262 sec-map.prototype.entries
   * @reviewed entries(): MapIterator<[K, V]>;
   */
  entries(): IterableIterator<[K, V], undefined>;
}

interface Date {
  /**
   * @spec ECMA-262 sec-date.prototype.valueof
   * @reviewed valueOf(): number;
   */
  valueOf(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.gettime
   * @reviewed getTime(): number;
   */
  getTime(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getfullyear
   * @reviewed getFullYear(): number;
   */
  getFullYear(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getutcfullyear
   * @reviewed getUTCFullYear(): number;
   */
  getUTCFullYear(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getmonth
   * @reviewed getMonth(): number;
   */
  getMonth(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getutcmonth
   * @reviewed getUTCMonth(): number;
   */
  getUTCMonth(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getdate
   * @reviewed getDate(): number;
   */
  getDate(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getutcdate
   * @reviewed getUTCDate(): number;
   */
  getUTCDate(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getday
   * @reviewed getDay(): number;
   */
  getDay(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getutcday
   * @reviewed getUTCDay(): number;
   */
  getUTCDay(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.gethours
   * @reviewed getHours(): number;
   */
  getHours(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getutchours
   * @reviewed getUTCHours(): number;
   */
  getUTCHours(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getminutes
   * @reviewed getMinutes(): number;
   */
  getMinutes(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getutcminutes
   * @reviewed getUTCMinutes(): number;
   */
  getUTCMinutes(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getseconds
   * @reviewed getSeconds(): number;
   */
  getSeconds(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getutcseconds
   * @reviewed getUTCSeconds(): number;
   */
  getUTCSeconds(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getmilliseconds
   * @reviewed getMilliseconds(): number;
   */
  getMilliseconds(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.getutcmilliseconds
   * @reviewed getUTCMilliseconds(): number;
   */
  getUTCMilliseconds(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.gettimezoneoffset
   * @reviewed getTimezoneOffset(): number;
   */
  getTimezoneOffset(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.settime
   * @reviewed setTime(time: number): number;
   */
  setTime(time: number): Effects<{ values: "scalar"; spines: "keep" }, number>;
  /**
   * @spec ECMA-262 sec-date.prototype.tostring
   * @reviewed toString(): string;
   */
  toString(): Effects<{}, string>;
  /**
   * @spec ECMA-262 sec-date.prototype.toisostring
   * @reviewed toISOString(): string;
   */
  toISOString(): Effects<{}, string>;
}

interface Function {
  /** @spec ECMA-262 sec-function.prototype.tostring */
  toString(): string;
}

/**
 * Unforgeable brand symbol marking native `Set`/`Map` iterators so
 * `%Iterate:Iterator%` accepts only iterators returned by host collections.
 * @symbolMark tscert/collections
 */
declare const CollectionIterator: unique symbol;

/**
 * Marked native collection iterator returned by `Array`, `Set`, and `Map`'s
 * `keys`, `values`, `entries`, and `[Symbol.iterator]`. Under ECMA-262, these
 * host iterators complete with `CreateIterResultObject(undefined, true)`, so
 * their done value (`TReturn`) is `undefined` (matching `BuiltinIteratorReturn`).
 * @typeModule tscert/collections
 */
export type NativeCollectionIterator<T> = IterableIterator<T, undefined> & {
  readonly [CollectionIterator]: undefined;
};

/**
 * Covariant reading view of a host `Set<T>` (`%Iterate:Set%`, `%InstanceOf:Set%`).
 * @typeModule tscert/collections
 */
export interface NativeSetView<T> {
  readonly [Symbol.toStringTag]: string;
  readonly size: number;
  [Symbol.iterator](): Effects<{}, NativeCollectionIterator<T>>;
  keys(): Effects<{}, NativeCollectionIterator<T>>;
  values(): Effects<{}, NativeCollectionIterator<T>>;
  entries(): Effects<{}, NativeCollectionIterator<[T, T]>>;
}

/**
 * Covariant reading view of a host `Map<K, V>` (`%Iterate:Map%`, `%InstanceOf:Map%`).
 * @typeModule tscert/collections
 */
export interface NativeMapView<K, V> {
  readonly [Symbol.toStringTag]: string;
  readonly size: number;
  [Symbol.iterator](): Effects<{}, NativeCollectionIterator<[K, V]>>;
  keys(): Effects<{}, NativeCollectionIterator<K>>;
  values(): Effects<{}, NativeCollectionIterator<V>>;
  entries(): Effects<{}, NativeCollectionIterator<[K, V]>>;
}

/**
 * Structural sync iterable consumed by host collection constructors (`new Set`,
 * `new Map`) at top effect (`any`): `[Symbol.iterator]()` yields an iterator
 * whose `next()` produces `{ readonly done?: false | undefined; readonly value: T } | { readonly done: true }`.
 * Under TScert's caller and array invariants (`DESIGN.md`, "Trust surface"),
 * yielded `readonly [K, V]` pairs are ordinary dense arrays with plain data
 * elements at `0` and `1` and `Set.prototype.add` / `Map.prototype.set` on the
 * fresh collection never throw, so `IteratorClose` is not entered.
 * @typeModule tscert/collections
 */
export interface SyncIterable<T> {
  [Symbol.iterator](): {
    next():
      | { readonly done?: false | undefined; readonly value: T }
      | { readonly done: true };
  };
}
