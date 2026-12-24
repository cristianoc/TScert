// Declarative contracts for `Array.prototype` and `ReadonlyArray.prototype`
// (SOURCE-CONTRACTS.md, "Prototype contracts").
//
// Each member is checked verbatim against TypeScript's `lib.es*.d.ts` via
// `@reviewed`, typechecked by `tools/tsconfig.json`, and every bounded member
// is enforced against live Node execution by `tests/native-contracts.mts`.
import type {
  FreshRegion,
  Guards,
  NativeIterator,
  Sparse,
} from "./helpers.d.ts";

/** Primitives whose standard string conversion runs no client code. */
type PrimitiveElement =
  | string
  | number
  | boolean
  | null
  | undefined
  | bigint
  | symbol;

/** Regular recursive contract of values whose array conversion (`join`,
 * `toString`, default `sort`) runs no client code.
 * @nominal tscert/array-conversion
 */
export type StringConvertible = PrimitiveElement | readonly StringConvertible[];

/** Callback footprints that may mutate values while keeping or only growing array spines. */
type KeepSpines = { values: "any"; spines: "keep" };
type GrowSpines = { values: "any"; spines: "grow" };

interface Array<T> {
  /**
   * Appends readable ordinary arrays (for any element type) or mixes primitive
   * items (`T & PrimitiveElement`, which skip `Symbol.isConcatSpreadable`
   * lookup) with readable ordinary arrays.
   * @spec ECMA-262 sec-array.prototype.concat
   * @from ReadonlyArray
   * @reviewed concat(...items: (T | ConcatArray<T>)[]): T[];
   */
  concat(...items: (readonly T[])[]): Effects<{}, Fresh<T[]>>;
  concat(
    ...items: ((T & PrimitiveElement) | readonly T[])[]
  ): Effects<{}, Fresh<T[]>>;

  /**
   * Reads length once and present elements (data properties); writes nothing
   * beside its callback's calls.
   * @spec ECMA-262 sec-array.prototype.foreach
   * @from ReadonlyArray
   * @reviewed forEach(callbackfn: (value: T, index: number, array: readonly T[]) => void, thisArg?: any): void;
   */
  forEach<E extends Footprint>(
    callbackfn: (
      value: T,
      index: number,
      array: readonly T[],
    ) => Effects<E, unknown>,
  ): Effects<E, undefined>;
  forEach<E extends Footprint>(
    this: Sparse<readonly T[]>,
    callbackfn: (
      value: T,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<E, unknown>,
  ): Effects<E, undefined>;

  /**
   * Allocates at the captured length. Density-preserving callbacks (`spines <= grow`)
   * preserve density on a dense receiver; `spines === keep` keeps exact length,
   * `spines === grow` keeps an upper bound on length. Element-kind overloads
   * pass refined element types when the receiver's elements share one kind.
   * @spec ECMA-262 sec-array.prototype.map
   * @from ReadonlyArray
   * @reviewed map<U>(callbackfn: (value: T, index: number, array: readonly T[]) => U, thisArg?: any): U[];
   * @ensures result.length === this.length
   * @resultElementsFrom callbackfn
   */
  map<U, E extends AtMost<KeepSpines>>(
    this: Dense<readonly T[]>,
    callbackfn: (value: T, index: number, array: readonly T[]) => Effects<E, U>,
  ): Effects<E, FreshRegion<U[]>>;
  /**
   * @minSpine grow
   * @ensures result.length <= this.length
   */
  map<U, E extends AtMost<GrowSpines>>(
    this: Dense<readonly T[]>,
    callbackfn: (value: T, index: number, array: readonly T[]) => Effects<E, U>,
  ): Effects<E, FreshRegion<U[]>>;
  map<U>(
    callbackfn: (value: T, index: number, array: readonly T[]) => U,
  ): Effects<Footprint, FreshRegion<Sparse<U[]>>>;
  /** @ensures result.length === this.length */
  map<U, E extends AtMost<KeepSpines>>(
    this: Sparse<readonly T[]>,
    callbackfn: (
      value: T,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<E, U>,
  ): Effects<E, FreshRegion<Sparse<U[]>>>;
  /**
   * @minSpine grow
   * @ensures result.length <= this.length
   */
  map<U, E extends AtMost<GrowSpines>>(
    this: Sparse<readonly T[]>,
    callbackfn: (
      value: T,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<E, U>,
  ): Effects<E, FreshRegion<Sparse<U[]>>>;
  /** @minSpine any */
  map<U, E extends Footprint>(
    this: Sparse<readonly T[]>,
    callbackfn: (
      value: T,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<E, U>,
  ): Effects<E, FreshRegion<Sparse<U[]>>>;
  /**
   * @requiresElements string
   * @ensures result.length === this.length
   */
  map<U>(
    this: Dense<readonly T[]>,
    callbackfn: (
      value: string,
      index: number,
      array: readonly T[],
    ) => Effects<{}, U>,
  ): Effects<{}, FreshRegion<U[]>>;
  /**
   * @requiresElements string
   * @ensures result.length === this.length
   */
  map<U>(
    callbackfn: (
      value: string,
      index: number,
      array: readonly T[],
    ) => Effects<{}, U>,
  ): Effects<{}, FreshRegion<Sparse<U[]>>>;
  /**
   * @requiresElements string
   * @ensures result.length === this.length
   */
  map<U>(
    this: Sparse<readonly T[]>,
    callbackfn: (
      value: string,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<{}, U>,
  ): Effects<{}, FreshRegion<Sparse<U[]>>>;
  /**
   * @requiresElements number
   * @ensures result.length === this.length
   */
  map<U>(
    this: Dense<readonly T[]>,
    callbackfn: (
      value: number,
      index: number,
      array: readonly T[],
    ) => Effects<{}, U>,
  ): Effects<{}, FreshRegion<U[]>>;
  /**
   * @requiresElements number
   * @ensures result.length === this.length
   */
  map<U>(
    callbackfn: (
      value: number,
      index: number,
      array: readonly T[],
    ) => Effects<{}, U>,
  ): Effects<{}, FreshRegion<Sparse<U[]>>>;
  /**
   * @requiresElements number
   * @ensures result.length === this.length
   */
  map<U>(
    this: Sparse<readonly T[]>,
    callbackfn: (
      value: number,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<{}, U>,
  ): Effects<{}, FreshRegion<Sparse<U[]>>>;
  /**
   * @requiresElements boolean
   * @ensures result.length === this.length
   */
  map<U>(
    this: Dense<readonly T[]>,
    callbackfn: (
      value: boolean,
      index: number,
      array: readonly T[],
    ) => Effects<{}, U>,
  ): Effects<{}, FreshRegion<U[]>>;
  /**
   * @requiresElements boolean
   * @ensures result.length === this.length
   */
  map<U>(
    callbackfn: (
      value: boolean,
      index: number,
      array: readonly T[],
    ) => Effects<{}, U>,
  ): Effects<{}, FreshRegion<Sparse<U[]>>>;
  /**
   * @requiresElements boolean
   * @ensures result.length === this.length
   */
  map<U>(
    this: Sparse<readonly T[]>,
    callbackfn: (
      value: boolean,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<{}, U>,
  ): Effects<{}, FreshRegion<Sparse<U[]>>>;

  /**
   * Stated at callbacks returning an array (whose holes are skipped) so `U`
   * itself cannot silently flatten nested arrays; `thisArg` is omitted.
   * @spec ECMA-262 sec-array.prototype.flatmap
   * @from ReadonlyArray
   * @unbound This
   * @reviewed flatMap<U, This = undefined>(
   *         callback: (this: This, value: T, index: number, array: T[]) => U | ReadonlyArray<U>,
   *         thisArg?: This,
   *     ): U[];
   */
  flatMap<U, E extends Footprint>(
    this: Sparse<readonly T[]>,
    callback: (
      value: T,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<E, Sparse<readonly U[]>>,
  ): Effects<E, Fresh<U[]>>;

  /**
   * Only the overload with an initial value is admitted.
   * @spec ECMA-262 sec-array.prototype.reduce
   * @from ReadonlyArray
   * @reviewed reduce<U>(callbackfn: (previousValue: U, currentValue: T, currentIndex: number, array: readonly T[]) => U, initialValue: U): U;
   */
  reduce<U, E extends Footprint>(
    callbackfn: (
      previousValue: U,
      currentValue: T,
      currentIndex: number,
      array: readonly T[],
    ) => Effects<E, U>,
    initialValue: U,
  ): Effects<E, U>;

  /**
   * @spec ECMA-262 sec-array.prototype.reduceright
   * @from ReadonlyArray
   * @reviewed reduceRight<U>(callbackfn: (previousValue: U, currentValue: T, currentIndex: number, array: readonly T[]) => U, initialValue: U): U;
   */
  reduceRight<U, E extends Footprint>(
    callbackfn: (
      previousValue: U,
      currentValue: T,
      currentIndex: number,
      array: readonly T[],
    ) => Effects<E, U>,
    initialValue: U,
  ): Effects<E, U>;

  /**
   * Visits only present positions; pure type guards establish element-kind
   * facts on a `true` return.
   * @spec ECMA-262 sec-array.prototype.every
   * @from ReadonlyArray
   * @reviewed every(predicate: (value: T, index: number, array: readonly T[]) => unknown, thisArg?: any): boolean;
   */
  every<E extends Footprint>(
    predicate: (
      value: T,
      index: number,
      array: readonly T[],
    ) => Effects<E, unknown>,
  ): Effects<E, boolean>;
  /** @elements string */
  every(
    predicate: (
      value: T,
      index: number,
      array: readonly T[],
    ) => Effects<{}, Guards<0, string>>,
  ): Effects<{}, boolean>;
  /** @elements number */
  every(
    predicate: (
      value: T,
      index: number,
      array: readonly T[],
    ) => Effects<{}, Guards<0, number>>,
  ): Effects<{}, boolean>;
  /** @elements boolean */
  every(
    predicate: (
      value: T,
      index: number,
      array: readonly T[],
    ) => Effects<{}, Guards<0, boolean>>,
  ): Effects<{}, boolean>;
  every<E extends Footprint>(
    this: Sparse<readonly T[]>,
    predicate: (
      value: T,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<E, unknown>,
  ): Effects<E, boolean>;
  /** @elements string */
  every(
    this: Sparse<readonly T[]>,
    predicate: (
      value: T,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<{}, Guards<0, string>>,
  ): Effects<{}, boolean>;
  /** @elements number */
  every(
    this: Sparse<readonly T[]>,
    predicate: (
      value: T,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<{}, Guards<0, number>>,
  ): Effects<{}, boolean>;
  /** @elements boolean */
  every(
    this: Sparse<readonly T[]>,
    predicate: (
      value: T,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<{}, Guards<0, boolean>>,
  ): Effects<{}, boolean>;

  /**
   * Visits only present positions, including on a sparse receiver.
   * @spec ECMA-262 sec-array.prototype.some
   * @from ReadonlyArray
   * @reviewed some(predicate: (value: T, index: number, array: readonly T[]) => unknown, thisArg?: any): boolean;
   */
  some<E extends Footprint>(
    this: Sparse<readonly T[]>,
    predicate: (
      value: T,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<E, unknown>,
  ): Effects<E, boolean>;

  /**
   * Reviewed against the guard overload (binding `S`); states both predicate
   * and type-guard overloads across all closed footprints and presences.
   * @spec ECMA-262 sec-array.prototype.filter
   * @from ReadonlyArray
   * @reviewed filter<S extends T>(predicate: (value: T, index: number, array: readonly T[]) => value is S, thisArg?: any): S[];
   */
  filter<S, E extends Footprint>(
    predicate: (
      value: T,
      index: number,
      array: readonly T[],
    ) => Effects<E, unknown>,
  ): Effects<E, Fresh<T[]>>;
  filter<S, E extends Footprint>(
    predicate: (
      value: T,
      index: number,
      array: readonly T[],
    ) => Effects<E, Guards<0, S>>,
  ): Effects<E, Fresh<S[]>>;
  filter<S, E extends Footprint>(
    this: Sparse<readonly T[]>,
    predicate: (
      value: T,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<E, unknown>,
  ): Effects<E, Fresh<T[]>>;
  filter<S, E extends Footprint>(
    this: Sparse<readonly T[]>,
    predicate: (
      value: T,
      index: number,
      array: Sparse<readonly T[]>,
    ) => Effects<E, Guards<0, S>>,
  ): Effects<E, Fresh<S[]>>;

  /**
   * Default depth 1 over an array of arrays, producing a fresh dense array.
   * @spec ECMA-262 sec-array.prototype.flat
   * @from ReadonlyArray
   * @binders U
   * @reviewed flat<A, D extends number = 1>(
   *         this: A,
   *         depth?: D,
   *     ): FlatArray<A, D>[];
   */
  flat<U>(
    this: Sparse<readonly Sparse<readonly U[]>[]>,
  ): Effects<{}, Fresh<Dense<U[]>>>;

  /**
   * Zero-argument `slice()` is a shallow copy preserving presence and exact
   * length; ranged `slice(start?, end?)` produces a fresh readable array.
   * @spec ECMA-262 sec-array.prototype.slice
   * @from ReadonlyArray
   * @reviewed slice(start?: number, end?: number): T[];
   * @shallowCopy
   * @preservesPublic
   * @ensures result.length === this.length
   */
  slice(this: Dense<readonly T[]>): Effects<{}, FreshRegion<Dense<T[]>>>;
  /**
   * @shallowCopy
   * @preservesPublic
   * @ensures result.length === this.length
   */
  slice(this: readonly T[]): Effects<{}, FreshRegion<T[]>>;
  /**
   * @shallowCopy
   * @preservesPublic
   * @ensures result.length === this.length
   */
  slice(this: Sparse<readonly T[]>): Effects<{}, FreshRegion<Sparse<T[]>>>;
  /** @preservesPublic */
  slice(start?: number): Effects<{}, Fresh<T[]>>;
  /** @preservesPublic */
  slice(start?: number, end?: number): Effects<{}, Fresh<T[]>>;

  /**
   * Receiver elements must meet `StringConvertible` so conversion runs no
   * client code; holes convert as `undefined` → `""`.
   * @spec ECMA-262 sec-array.prototype.join
   * @from ReadonlyArray
   * @bound T: StringConvertible
   * @reviewed join(separator?: string): string;
   */
  join(this: Sparse<readonly T[]>): Effects<{}, string>;
  join(this: Sparse<readonly T[]>, separator?: string): Effects<{}, string>;

  /**
   * @spec ECMA-262 sec-array.prototype.tostring
   * @from ReadonlyArray
   * @bound T: StringConvertible
   * @reviewed toString(): string;
   */
  toString(): Effects<{}, string>;

  /**
   * Strict equality runs no conversion; result is in `[-1, this.length)`.
   * @spec ECMA-262 sec-array.prototype.indexof
   * @from ReadonlyArray
   * @reviewed indexOf(searchElement: T, fromIndex?: number): number;
   * @ensures safeInteger(result) && -1 <= result && result < this.length
   */
  indexOf(searchElement: T, fromIndex?: number): Effects<{}, number>;

  /**
   * @spec ECMA-262 sec-array.prototype.lastindexof
   * @from ReadonlyArray
   * @reviewed lastIndexOf(searchElement: T, fromIndex?: number): number;
   */
  lastIndexOf(searchElement: T, fromIndex?: number): Effects<{}, number>;

  /**
   * @spec ECMA-262 sec-array.prototype.includes
   * @from ReadonlyArray
   * @reviewed includes(searchElement: T, fromIndex?: number): boolean;
   */
  includes(searchElement: T, fromIndex?: number): Effects<{}, boolean>;

  /**
   * @spec ECMA-262 sec-array.prototype.at
   * @from ReadonlyArray
   * @reviewed at(index: number): T | undefined;
   * @ensures result === undefined || 1 <= this.length
   */
  at(index: number): Effects<{}, T | undefined>;
  /**
   * @requires safeInteger(index) && 0 <= index
   * @ensures result === undefined || (1 <= this.length && index < this.length)
   */
  at(index: number): Effects<{}, T | undefined>;
  /**
   * @requires safeInteger(index) && index < 0
   * @ensures result === undefined || (1 <= this.length && 0 <= this.length + index)
   */
  at(index: number): Effects<{}, T | undefined>;

  /**
   * Visits every index below the captured length, present or not: callbacks
   * keeping spines (or growing spines on a dense receiver) receive `T`;
   * callbacks that may shrink spines receive `T | undefined`.
   * @spec ECMA-262 sec-array.prototype.find
   * @from ReadonlyArray
   * @reviewed find<S extends T>(predicate: (value: T, index: number, obj: readonly T[]) => value is S, thisArg?: any): S | undefined;
   */
  find<S, E extends AtMost<KeepSpines>>(
    predicate: (
      value: T,
      index: number,
      obj: readonly T[],
    ) => Effects<E, unknown>,
  ): Effects<E, T | undefined>;
  /** @minSpine grow */
  find<S, E extends Footprint>(
    predicate: (
      value: T | undefined,
      index: number,
      obj: readonly T[],
    ) => Effects<E, unknown>,
  ): Effects<E, T | undefined>;
  /** @minSpine grow */
  find<S, E extends AtMost<GrowSpines>>(
    this: Dense<readonly T[]>,
    predicate: (
      value: T,
      index: number,
      obj: readonly T[],
    ) => Effects<E, unknown>,
  ): Effects<E, T | undefined>;
  find<S, E extends AtMost<KeepSpines>>(
    predicate: (
      value: T,
      index: number,
      obj: readonly T[],
    ) => Effects<E, Guards<0, S>>,
  ): Effects<E, S | undefined>;
  /** @minSpine grow */
  find<S, E extends AtMost<GrowSpines>>(
    this: Dense<readonly T[]>,
    predicate: (
      value: T,
      index: number,
      obj: readonly T[],
    ) => Effects<E, Guards<0, S>>,
  ): Effects<E, S | undefined>;

  /**
   * @spec ECMA-262 sec-array.prototype.findindex
   * @from ReadonlyArray
   * @reviewed findIndex(predicate: (value: T, index: number, obj: readonly T[]) => unknown, thisArg?: any): number;
   */
  findIndex<E extends AtMost<KeepSpines>>(
    predicate: (
      value: T,
      index: number,
      obj: readonly T[],
    ) => Effects<E, unknown>,
  ): Effects<E, number>;
  /** @minSpine grow */
  findIndex<E extends Footprint>(
    predicate: (
      value: T | undefined,
      index: number,
      obj: readonly T[],
    ) => Effects<E, unknown>,
  ): Effects<E, number>;
  /** @minSpine grow */
  findIndex<E extends AtMost<GrowSpines>>(
    this: Dense<readonly T[]>,
    predicate: (
      value: T,
      index: number,
      obj: readonly T[],
    ) => Effects<E, unknown>,
  ): Effects<E, number>;

  /**
   * Explicit comparator avoids element coercion; on a dense array a pure
   * comparator permutes existing elements in place without changing `this`'s
   * spine (`this.length`), while a `GrowSpines` comparator may grow spines;
   * omitted comparator requires `StringConvertible` elements.
   * @spec ECMA-262 sec-array.prototype.sort
   * @from Array
   * @reviewed sort(compareFn?: (a: T, b: T) => number): this;
   */
  sort(
    this: Dense<T[]>,
    compareFn: (a: T, b: T) => Effects<{}, number>,
  ): Effects<{ "this[*]": "any" }, T[]>;
  sort<E extends AtMost<GrowSpines>>(
    compareFn: (a: T, b: T) => Effects<E, number>,
  ): Effects<GrowSpines, T[]>;
  sort(compareFn: (a: T, b: T) => number): T[];
  sort(this: T[] & readonly StringConvertible[], compareFn: undefined): T[];

  /**
   * Extends only the receiver's spine and preserves public heap invariants.
   * @spec ECMA-262 sec-array.prototype.push
   * @from Array
   * @reviewed push(...items: T[]): number;
   * @receiverGrows
   * @preservesPublic
   */
  push(...items: T[]): Effects<{ "this[#]": "extend" }, number>;

  /**
   * Changes only the receiver's element cells and spine.
   * @spec ECMA-262 sec-array.prototype.pop
   * @from Array
   * @reviewed pop(): T | undefined;
   * @preservesPublic
   */
  pop(): Effects<{ "this[*]": "any"; "this[#]": "any" }, T | undefined>;

  /**
   * @spec ECMA-262 sec-array.prototype.shift
   * @from Array
   * @reviewed shift(): T | undefined;
   * @preservesPublic
   */
  shift(): Effects<{ "this[*]": "any"; "this[#]": "any" }, T | undefined>;

  /**
   * Grows the receiver's spine and updates its element cells.
   * @spec ECMA-262 sec-array.prototype.unshift
   * @from Array
   * @reviewed unshift(...items: T[]): number;
   * @preservesPublic
   */
  unshift(
    ...items: T[]
  ): Effects<{ "this[#]": "grow"; "this[*]": "any" }, number>;

  /**
   * @spec ECMA-262 sec-array.prototype.reverse
   * @from Array
   * @reviewed reverse(): T[];
   * @preservesPublic
   */
  reverse(): Effects<{ "this[*]": "any"; "this[#]": "any" }, T[]>;

  /**
   * One variadic contract covers both omission of `deleteCount` and explicit
   * `undefined`; returns a fresh array of the removed elements.
   * @spec ECMA-262 sec-array.prototype.splice
   * @from Array
   * @reviewed splice(start: number, deleteCount: number, ...items: T[]): T[];
   */
  splice(
    start: number,
    deleteCount?: number,
    ...items: T[]
  ): Effects<{ "this[*]": "any"; "this[#]": "any" }, Fresh<T[]>>;

  /**
   * @spec ECMA-262 sec-array.prototype-%symbol.iterator%
   * @from ReadonlyArray
   * @reviewed [Symbol.iterator](): ArrayIterator<T>;
   */
  [Symbol.iterator](): Effects<{}, Iterator<T>>;

  /**
   * @spec ECMA-262 sec-array.prototype.values
   * @from ReadonlyArray
   * @reviewed values(): ArrayIterator<T>;
   */
  values(): Effects<{}, NativeIterator<T>>;

  /**
   * @spec ECMA-262 sec-array.prototype.keys
   * @from ReadonlyArray
   * @reviewed keys(): ArrayIterator<number>;
   */
  keys(): Effects<{}, NativeIterator<number>>;

  /**
   * @spec ECMA-262 sec-array.prototype.entries
   * @from ReadonlyArray
   * @reviewed entries(): ArrayIterator<[number, T]>;
   */
  entries(): Effects<{}, NativeIterator<[number, T]>>;

  /**
   * Standard `Array.prototype` defines no `[Symbol.toPrimitive]` conversion
   * hook; the array own-key invariant prevents arrays from shadowing it.
   * @spec ECMA-262 sec-properties-of-the-array-prototype-object
   * @absentHook toPrimitive
   * @requiredBy join, toString, sort
   */
  readonly [Symbol.toPrimitive]?: undefined;

  /**
   * The receiver must spread its indices, not append itself as one item.
   * @spec ECMA-262 sec-isconcatspreadable
   * @absentHook isConcatSpreadable
   * @requiredBy concat
   */
  readonly [Symbol.isConcatSpreadable]?: undefined;
}
