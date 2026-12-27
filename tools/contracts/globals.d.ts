// Declarative contracts for ECMA-262 and DOM global values, constructors,
// functions, and namespaces (`tools/library-globals.mts`; SOURCE-CONTRACTS.md,
// "Library globals").
//
// Checked verbatim against TypeScript's `lib.es*.d.ts` and `lib.dom.d.ts` via
// `@reviewed`, strictly typechecked by `tools/contracts/tsconfig.json`, and
// bounded entries enforced under Node by `tests/native-contracts.mts`.
import type {
  Exact,
  FreshBuffer,
  FreshObject,
  FreshRegion,
  NativeIterator,
  NativeMapView,
  NativeSetView,
  NonHost,
  NonHostObject,
  SyncIterable,
} from "./helpers.d.ts";
import type {
  ArrayBuffer,
  CSSStyleDeclaration,
  DataView,
  DateTimeFormat,
  Document,
  Element,
  Float64Array,
  Int32Array,
  Navigator,
  OffscreenCanvas,
  Segmenter,
  Uint16Array,
  Uint8Array,
} from "./types.d.ts";

type Primitive = null | undefined | boolean | number | string | bigint | symbol;
type PropertyKey = string | number | symbol;
type ErrorOptions = { readonly cause?: unknown } | undefined;
type KeepSpines = { values: "any"; spines: "keep" };

/** What `Error` constructs: `message` and `name` sit on its prototype link
 * so object spread does not copy them. */
type ErrorInstance = {
  /** @prototype */
  readonly message: string;
  /**
   * @prototype
   * @openRead
   */
  readonly name: string;
};

type PropertyDescriptorView = {
  readonly configurable: boolean;
  readonly enumerable: boolean;
  readonly value?: unknown;
  readonly writable?: boolean;
  readonly get?: unknown;
  readonly set?: unknown;
};

type FreshPropertyDescriptor = {
  configurable: boolean;
  enumerable: boolean;
  value?: unknown;
  writable?: boolean;
  get?: unknown;
  set?: unknown;
};

/** Recursive contract of values `JSON.stringify` serializes to a string
 * without running client code.
 * @nominal tscert/json
 */
export type JsonValue =
  | null
  | boolean
  | number
  | string
  | readonly (JsonValue | undefined)[]
  | { readonly [k: string]: JsonValue | undefined };

/** Recursive contract of fresh values `JSON.parse` constructs without a reviver.
 * @nominal tscert/json
 */
export type ParsedJson =
  | null
  | boolean
  | number
  | string
  | ParsedJson[]
  | { [k: string]: ParsedJson };

type JsonRootObject = {
  readonly toJSON?: undefined;
  readonly [k: string]: unknown;
};

// ---------------------------------------------------------------------------
// Typed arrays, ArrayBuffer, DataView
// ---------------------------------------------------------------------------

/**
 * @globalName Uint8Array
 * @constructs
 * @spec ECMA-262 sec-typedarray-constructors
 * @host a length or an array of numbers, which no node list is
 * @reviewed Uint8Array: Uint8ArrayConstructor
 */
declare const Uint8ArrayGlobal: {
  /**
   * @preservesPublic
   * @preservesPublicHeap
   * @viewLengthPre length
   * @seedViewSpine
   * @ensures safeInteger(length) && result.length === length
   */
  new (length: number): Effects<{}, FreshBuffer<FreshObject<Uint8Array>>>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  new (
    source: number | readonly number[],
  ): Effects<{}, FreshBuffer<FreshObject<Uint8Array>>>;
};

/**
 * @globalName Uint16Array
 * @constructs
 * @spec ECMA-262 sec-typedarray-constructors
 * @host a length or an array of numbers, which no node list is
 * @reviewed Uint16Array: Uint16ArrayConstructor
 */
declare const Uint16ArrayGlobal: {
  /**
   * @preservesPublic
   * @preservesPublicHeap
   * @viewLengthPre length
   * @seedViewSpine
   * @ensures safeInteger(length) && result.length === length
   */
  new (length: number): Effects<{}, FreshBuffer<FreshObject<Uint16Array>>>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  new (
    source: number | readonly number[],
  ): Effects<{}, FreshBuffer<FreshObject<Uint16Array>>>;
};

/**
 * @globalName Int32Array
 * @constructs
 * @spec ECMA-262 sec-typedarray-constructors
 * @host a length or an array of numbers, which no node list is
 * @reviewed Int32Array: Int32ArrayConstructor
 */
declare const Int32ArrayGlobal: {
  /**
   * @preservesPublic
   * @preservesPublicHeap
   * @viewLengthPre length
   * @seedViewSpine
   * @ensures safeInteger(length) && result.length === length
   */
  new (length: number): Effects<{}, FreshBuffer<FreshObject<Int32Array>>>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  new (
    source: number | readonly number[],
  ): Effects<{}, FreshBuffer<FreshObject<Int32Array>>>;
};

/**
 * @globalName Float64Array
 * @constructs
 * @spec ECMA-262 sec-typedarray-constructors
 * @host a length or an array of numbers, which no node list is
 * @reviewed Float64Array: Float64ArrayConstructor
 */
declare const Float64ArrayGlobal: {
  /**
   * @preservesPublic
   * @preservesPublicHeap
   * @viewLengthPre length
   * @seedViewSpine
   * @ensures safeInteger(length) && result.length === length
   */
  new (length: number): Effects<{}, FreshBuffer<FreshObject<Float64Array>>>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  new (
    source: number | readonly number[],
  ): Effects<{}, FreshBuffer<FreshObject<Float64Array>>>;
};

/**
 * @globalName ArrayBuffer
 * @constructs
 * @spec ECMA-262 sec-arraybuffer-length
 * @reviewed ArrayBuffer: ArrayBufferConstructor
 */
declare const ArrayBufferGlobal: {
  new (byteLength: number): Effects<{}, ArrayBuffer>;
};

/**
 * @globalName DataView
 * @constructs
 * @spec ECMA-262 sec-dataview-buffer-byteoffset-bytelength
 * @lowering privateView:%NewPrivateBuffer%,%NewPrivateDataView%
 * @reviewed DataView: DataViewConstructor
 */
declare const DataViewGlobal: {
  new (
    buffer: ArrayBuffer,
    byteOffset?: number,
    byteLength?: number,
  ): Effects<{}, DataView>;
};

// ---------------------------------------------------------------------------
// Intl
// ---------------------------------------------------------------------------

declare namespace Intl {
  /**
   * @spec ECMA-402 sec-intl-datetimeformat-constructor
   * @lowering intrinsic:%NewDateTimeFormat%
   * @reviewed new (locales?: string | string[], options?: DateTimeFormatOptions): DateTimeFormat;
   * @reviewed new (locales?: LocalesArgument, options?: DateTimeFormatOptions): DateTimeFormat;
   */
  function DateTimeFormat(): DateTimeFormat;

  /**
   * @spec ECMA-402 sec-intl-segmenter-constructor
   * @host a locale and a record of string options, which no node list is
   * @lowering intrinsic:%NewSegmenter%
   * @reviewed new (locales?: LocalesArgument, options?: SegmenterOptions): Segmenter;
   */
  function Segmenter(): Segmenter;
}

// ---------------------------------------------------------------------------
// DOM globals
// ---------------------------------------------------------------------------

/**
 * @globalName OffscreenCanvas
 * @constructs
 * @spec WHATWG HTML OffscreenCanvas
 * @lowering typeOf:%TypeOf:OffscreenCanvas%
 * @reviewed OffscreenCanvas: {
 *     prototype: OffscreenCanvas;
 *     new(width: number, height: number): OffscreenCanvas;
 * }
 */
declare const OffscreenCanvasGlobal: {
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  new (
    width: number,
    height: number,
  ): Effects<{}, FreshObject<OffscreenCanvas>>;
};

/**
 * @spec WHATWG HTML document
 * @constant
 * @lowering typeOf:%TypeOf:document%
 * @reviewed document: Document
 */
declare const document: Document;

/**
 * @spec WHATWG HTML navigator
 * @constant
 * @lowering typeOf:%TypeOf:navigator%
 * @reviewed navigator: Navigator
 */
declare const navigator: Navigator;

/**
 * @spec CSSOM getComputedStyle
 * @reviewed declare function getComputedStyle(elt: Element, pseudoElt?: string | null): CSSStyleDeclaration;
 */
declare function getComputedStyle(
  elt: Element,
): Effects<{}, CSSStyleDeclaration>;

// ---------------------------------------------------------------------------
// Console (DOM/standard library overloads)
// ---------------------------------------------------------------------------

declare namespace console {
  /**
   * @spec WHATWG Console.error(...data: any[]): void;
   * @host obligated each argument: the host formats every reachable key of an object argument
   * @reviewed error(...data: any[]): void;
   */
  function error(...data: Primitive[]): undefined;

  /**
   * @spec WHATWG Console.log
   * @host obligated each argument: the host formats every reachable key of an object argument
   * @reviewed log(...data: any[]): void;
   */
  function log(...data: Primitive[]): undefined;
}

// ---------------------------------------------------------------------------
// Primitive conversions & Symbol
// ---------------------------------------------------------------------------

/**
 * @spec ECMA-262 sec-bigint-constructor-number-value
 * @reviewed (value: bigint | boolean | number | string): bigint;
 */
declare function BigInt(
  value: bigint | boolean | number | string,
): Effects<{}, bigint>;

declare const Symbol: {
  /**
   * @spec ECMA-262 sec-symbol-description
   * @reviewed (description?: string | number): symbol;
   */
  (description?: string | number): symbol;
  /**
   * @spec ECMA-262 sec-symbol.for
   * @lowering intrinsic:%SymbolFor%
   * @reviewed for(key: string): symbol;
   */
  for(key: string): symbol;
  /**
   * @spec ECMA-262 sec-symbol.keyfor
   * @lowering intrinsic:%SymbolKeyFor%
   * @reviewed keyFor(sym: symbol): string | undefined;
   */
  keyFor(sym: symbol): string | undefined;
  /**
   * @spec ECMA-262 sec-symbol.iterator
   * @reviewed readonly iterator: unique symbol;
   */
  readonly iterator: symbol;
  /**
   * @spec ECMA-262 sec-symbol.asynciterator
   * @reviewed readonly asyncIterator: unique symbol;
   */
  readonly asyncIterator: symbol;
  /**
   * @spec ECMA-262 sec-symbol.hasinstance
   * @reviewed readonly hasInstance: unique symbol;
   */
  readonly hasInstance: symbol;
  /**
   * @spec ECMA-262 sec-symbol.toprimitive
   * @reviewed readonly toPrimitive: unique symbol;
   */
  readonly toPrimitive: symbol;
  /**
   * @spec ECMA-262 sec-symbol.tostringtag
   * @reviewed readonly toStringTag: unique symbol;
   */
  readonly toStringTag: symbol;
};

declare const String: {
  /**
   * @spec ECMA-262 sec-string-constructor-string-value
   * @value
   * @reviewed (value?: any): string;
   */
  (value: Primitive, ...rest: unknown[]): Effects<{}, string>;
  /**
   * @spec ECMA-262 sec-string.fromcodepoint
   * @reviewed fromCodePoint(...codePoints: number[]): string;
   */
  fromCodePoint(...codePoints: Primitive[]): Effects<{}, string>;
  /**
   * @spec ECMA-262 sec-string.fromcharcode
   * @reviewed fromCharCode(...codes: number[]): string;
   */
  fromCharCode(...codes: Primitive[]): Effects<{}, string>;
  /**
   * @spec ECMA-262 sec-string.raw
   * @lowering templateTag:raw
   * @reviewed raw(template: { raw: readonly string[] | ArrayLike<string>; }, ...substitutions: any[]): string;
   */
  raw(): Effects<{}, string>;
};

declare const Number: {
  /**
   * @spec ECMA-262 sec-number-constructor-number-value
   * @value
   * @reviewed (value?: any): number;
   */
  (value: Primitive, ...rest: unknown[]): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-number.isfinite
   * @reviewed isFinite(number: unknown): boolean;
   */
  isFinite(number: unknown): Effects<{}, boolean>;
  /**
   * @spec ECMA-262 sec-number.isinteger
   * @reviewed isInteger(number: unknown): boolean;
   */
  isInteger(number: unknown): Effects<{}, boolean>;
  /**
   * @spec ECMA-262 sec-number.issafeinteger
   * @reviewed isSafeInteger(number: unknown): boolean;
   * @ensures result === false || safeInteger(number)
   */
  isSafeInteger(number: unknown): Effects<{}, boolean>;
  /**
   * @spec ECMA-262 sec-number.isnan
   * @reviewed isNaN(number: unknown): boolean;
   */
  isNaN(number: unknown): Effects<{}, boolean>;
  /**
   * @spec ECMA-262 sec-number.epsilon
   * @reviewed readonly EPSILON: number;
   */
  readonly EPSILON: number;
  /**
   * @spec ECMA-262 sec-number.max_safe_integer
   * @reviewed readonly MAX_SAFE_INTEGER: number;
   */
  readonly MAX_SAFE_INTEGER: number;
  /**
   * @spec ECMA-262 sec-number.min_safe_integer
   * @reviewed readonly MIN_SAFE_INTEGER: number;
   */
  readonly MIN_SAFE_INTEGER: number;
  /**
   * @spec ECMA-262 sec-number.max_value
   * @reviewed readonly MAX_VALUE: number;
   */
  readonly MAX_VALUE: number;
  /**
   * @spec ECMA-262 sec-number.min_value
   * @reviewed readonly MIN_VALUE: number;
   */
  readonly MIN_VALUE: number;
  /**
   * @spec ECMA-262 sec-number.nan
   * @reviewed readonly NaN: number;
   */
  readonly NaN: number;
  /**
   * @spec ECMA-262 sec-number.negative_infinity
   * @reviewed readonly NEGATIVE_INFINITY: number;
   */
  readonly NEGATIVE_INFINITY: number;
  /**
   * @spec ECMA-262 sec-number.positive_infinity
   * @reviewed readonly POSITIVE_INFINITY: number;
   */
  readonly POSITIVE_INFINITY: number;
};

/**
 * @spec ECMA-262 sec-boolean-constructor-boolean-value
 * @value
 * @reviewed <T>(value?: T): boolean;
 */
declare function Boolean(
  value: unknown,
  ...rest: unknown[]
): Effects<{}, boolean>;

/**
 * @spec ECMA-262 sec-value-properties-of-the-global-object-infinity
 * @constant
 * @reviewed Infinity: number
 */
declare const Infinity: number;

/**
 * @spec ECMA-262 sec-value-properties-of-the-global-object-nan
 * @constant
 * @reviewed NaN: number
 */
declare const NaN: number;

// ---------------------------------------------------------------------------
// Math & numeric/base64 global functions
// ---------------------------------------------------------------------------

declare namespace Math {
  /**
   * @spec ECMA-262 sec-math.e
   * @reviewed readonly E: number;
   */
  const E: number;
  /**
   * @spec ECMA-262 sec-math.ln10
   * @reviewed readonly LN10: number;
   */
  const LN10: number;
  /**
   * @spec ECMA-262 sec-math.ln2
   * @reviewed readonly LN2: number;
   */
  const LN2: number;
  /**
   * @spec ECMA-262 sec-math.log2e
   * @reviewed readonly LOG2E: number;
   */
  const LOG2E: number;
  /**
   * @spec ECMA-262 sec-math.log10e
   * @reviewed readonly LOG10E: number;
   */
  const LOG10E: number;
  /**
   * @spec ECMA-262 sec-math.pi
   * @reviewed readonly PI: number;
   */
  const PI: number;
  /**
   * @spec ECMA-262 sec-math.sqrt1_2
   * @reviewed readonly SQRT1_2: number;
   */
  const SQRT1_2: number;
  /**
   * @spec ECMA-262 sec-math.sqrt2
   * @reviewed readonly SQRT2: number;
   */
  const SQRT2: number;
  /**
   * @spec ECMA-262 sec-math.max
   * @reviewed max(...values: number[]): number;
   */
  function max(...values: Primitive[]): Effects<{}, number>;
  function max(a: number, b: number): Effects<{}, number>;
  /**
   * @requires safeInteger(a) && safeInteger(b)
   * @ensures safeInteger(result) && a <= result && b <= result
   */
  function max(a: number, b: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.min
   * @reviewed min(...values: number[]): number;
   */
  function min(...values: Primitive[]): Effects<{}, number>;
  function min(a: number, b: number): Effects<{}, number>;
  /**
   * @requires safeInteger(a) && safeInteger(b)
   * @ensures safeInteger(result) && result <= a && result <= b
   */
  function min(a: number, b: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.abs
   * @reviewed abs(x: number): number;
   */
  function abs(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.acos
   * @reviewed acos(x: number): number;
   */
  function acos(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.acosh
   * @reviewed acosh(x: number): number;
   */
  function acosh(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.asin
   * @reviewed asin(x: number): number;
   */
  function asin(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.asinh
   * @reviewed asinh(x: number): number;
   */
  function asinh(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.atan
   * @reviewed atan(x: number): number;
   */
  function atan(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.atanh
   * @reviewed atanh(x: number): number;
   */
  function atanh(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.atan2
   * @reviewed atan2(y: number, x: number): number;
   */
  function atan2(y: number, x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.cbrt
   * @reviewed cbrt(x: number): number;
   */
  function cbrt(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.ceil
   * @reviewed ceil(x: number): number;
   */
  function ceil(x: number): Effects<{}, number>;
  /**
   * @requires safeInteger(x)
   * @ensures safeInteger(result) && result === x
   */
  function ceil(x: number): Effects<{}, number>;
  /**
   * @requires safeInteger(Math.ceil(x))
   * @ensures safeInteger(result) && result === Math.ceil(x)
   */
  function ceil(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.clz32
   * @reviewed clz32(x: number): number;
   */
  function clz32(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.cos
   * @reviewed cos(x: number): number;
   */
  function cos(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.cosh
   * @reviewed cosh(x: number): number;
   */
  function cosh(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.exp
   * @reviewed exp(x: number): number;
   */
  function exp(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.expm1
   * @reviewed expm1(x: number): number;
   */
  function expm1(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.floor
   * @reviewed floor(x: number): number;
   */
  function floor(x: number): Effects<{}, number>;
  /**
   * @requires safeInteger(x)
   * @ensures safeInteger(result) && result === x
   */
  function floor(x: number): Effects<{}, number>;
  /**
   * @requires safeInteger(Math.floor(x))
   * @ensures safeInteger(result) && result === Math.floor(x)
   */
  function floor(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.fround
   * @reviewed fround(x: number): number;
   */
  function fround(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.hypot
   * @reviewed hypot(...values: number[]): number;
   */
  function hypot(...values: Primitive[]): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.imul
   * @reviewed imul(x: number, y: number): number;
   */
  function imul(x: number, y: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.log
   * @reviewed log(x: number): number;
   */
  function log(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.log1p
   * @reviewed log1p(x: number): number;
   */
  function log1p(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.log10
   * @reviewed log10(x: number): number;
   */
  function log10(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.log2
   * @reviewed log2(x: number): number;
   */
  function log2(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.pow
   * @reviewed pow(x: number, y: number): number;
   */
  function pow(x: number, y: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.random
   * @reviewed random(): number;
   */
  function random(): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.round
   * @reviewed round(x: number): number;
   */
  function round(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.sign
   * @reviewed sign(x: number): number;
   */
  function sign(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.sin
   * @reviewed sin(x: number): number;
   */
  function sin(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.sinh
   * @reviewed sinh(x: number): number;
   */
  function sinh(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.sqrt
   * @reviewed sqrt(x: number): number;
   */
  function sqrt(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.tan
   * @reviewed tan(x: number): number;
   */
  function tan(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.tanh
   * @reviewed tanh(x: number): number;
   */
  function tanh(x: number): Effects<{}, number>;
  /**
   * @spec ECMA-262 sec-math.trunc
   * @reviewed trunc(x: number): number;
   */
  function trunc(x: number): Effects<{}, number>;
  /**
   * @requires safeInteger(x)
   * @ensures safeInteger(result) && result === x
   */
  function trunc(x: number): Effects<{}, number>;
  /**
   * @requires safeInteger(Math.trunc(x))
   * @ensures safeInteger(result) && result === Math.trunc(x)
   */
  function trunc(x: number): Effects<{}, number>;
}

/**
 * @spec ECMA-262 sec-parseint-string-radix
 * @reviewed declare function parseInt(string: string, radix?: number): number;
 */
declare function parseInt(string: string, radix?: number): Effects<{}, number>;

/**
 * @spec ECMA-262 sec-isfinite-number
 * @reviewed declare function isFinite(number: number): boolean;
 */
declare function isFinite(number: number): Effects<{}, boolean>;

/**
 * @spec WHATWG HTML atob
 * @onThrow footprint
 * @reviewed declare function atob(data: string): string;
 */
declare function atob(data: string): Effects<{ onThrow: true }, string>;

/**
 * @spec ECMA-262 sec-parsefloat-string
 * @reviewed declare function parseFloat(string: string): number;
 */
declare function parseFloat(string: string): Effects<{}, number>;

// ---------------------------------------------------------------------------
// Object & Reflect
// ---------------------------------------------------------------------------

declare namespace Object {
  /**
   * @spec ECMA-262 sec-object.is
   * @reviewed is(value1: any, value2: any): boolean;
   */
  function is(value1: unknown, value2: unknown): Effects<{}, boolean>;

  /**
   * @spec ECMA-262 sec-object.isfrozen
   * @host obligated the operand: runs its [[IsExtensible]] and [[OwnPropertyKeys]], code of a host exotic object
   * @reviewed isFrozen(o: any): boolean;
   */
  function isFrozen(o: NonHost): Effects<{}, boolean>;

  /**
   * @spec ECMA-262 sec-object.freeze
   * @host a fresh object literal, no host value
   * @lowering freezes
   * @reviewed freeze<T extends { [idx: string]: U | null | undefined | object; }, U extends string | bigint | number | boolean | symbol>(o: T): Readonly<T>;
   * @reviewed freeze<T>(o: T): Readonly<T>;
   */
  function freeze(o: unknown): unknown;

  /**
   * @spec ECMA-262 sec-object.hasown
   * @host the dictionary overload admits no host object; the general `object` overload exposes no property value
   * @ensures result === false || ownKey(o, v)
   * @reviewed hasOwn(o: object, v: PropertyKey): boolean;
   */
  function hasOwn(
    o: { readonly [k: string]: unknown },
    v: PropertyKey,
  ): Effects<{}, boolean>;
  function hasOwn(o: object, v: PropertyKey): Effects<{}, boolean>;

  /**
   * @spec ECMA-262 sec-object.getprototypeof
   * @host obligated the operand: runs its [[GetPrototypeOf]], code of a host exotic object
   * @lowering prototypeTest:%PrototypeIs:Object%
   * @reviewed getPrototypeOf(o: any): any;
   */
  function getPrototypeOf(o: unknown): unknown;

  /**
   * @spec ECMA-262 sec-object.keys
   * @host a fresh array of strings, which is all its contract states
   * @reviewed keys(o: object): string[];
   * @reviewed keys(o: {}): string[];
   */
  function keys(o: object): Effects<{}, string[]>;

  /**
   * @spec ECMA-262 sec-object.values
   * @host obligated the object: hands the values of its own fields to the program
   * @reviewed values(o: {}): any[];
   */
  function values(o: NonHost): unknown[];

  /**
   * @spec ECMA-262 sec-object.values
   * @host the parameter is a dictionary, whose family admits no host object
   * @reviewed values<T>(o: { [s: string]: T; } | ArrayLike<T>): T[];
   */
  function values<T>(o: { readonly [k: string]: T }): Effects<{}, T[]>;

  /**
   * @spec ECMA-262 sec-object.entries
   * @host obligated the object: hands the values of its own fields to the program
   * @reviewed entries(o: {}): [string, any][];
   */
  function entries(o: NonHost): [string, unknown][];

  /**
   * @spec ECMA-262 sec-object.entries
   * @host the parameter is a dictionary, whose family admits no host object
   * @reviewed entries<T>(o: { [s: string]: T; } | ArrayLike<T>): [string, T][];
   */
  function entries<T>(o: {
    readonly [k: string]: T;
  }): Effects<{}, [string, T][]>;

  /**
   * @spec ECMA-262 sec-object.getownpropertydescriptor
   * @host obligated the object: hands the values of its own fields to the program
   * @lowering ownString:%OwnString%
   * @reviewed getOwnPropertyDescriptor(o: any, p: PropertyKey): PropertyDescriptor | undefined;
   */
  function getOwnPropertyDescriptor(
    o: NonHost,
    p: PropertyKey,
  ): PropertyDescriptorView | undefined;

  /**
   * @spec ECMA-262 sec-object.getownpropertydescriptors
   * @host obligated the object: hands the values of its own fields to the program
   * @reviewed getOwnPropertyDescriptors<T>(o: T): { [P in keyof T]: TypedPropertyDescriptor<T[P]>; } & { [x: string]: PropertyDescriptor; };
   */
  function getOwnPropertyDescriptors(o: NonHost): {
    [k: string]: FreshPropertyDescriptor;
  };

  /**
   * @spec ECMA-262 sec-object.fromentries
   * @host an array of pairs, which no node list is
   * @reviewed fromEntries<T = any>(entries: Iterable<readonly [PropertyKey, T]>): { [k: string]: T; };
   */
  function fromEntries<T>(
    entries: readonly (readonly [string, T])[],
  ): Effects<{}, { [k: string]: T }>;
}

declare namespace Reflect {
  /**
   * @spec ECMA-262 sec-reflect.apply
   * @lowering receiverApply
   * @reviewed function apply<T, A extends readonly any[], R>(
   *         target: (this: T, ...args: A) => R,
   *         thisArgument: T,
   *         argumentsList: Readonly<A>,
   *     ): R;
   * @reviewed function apply(target: Function, thisArgument: any, argumentsList: ArrayLike<any>): any;
   */
  function apply(
    target: unknown,
    thisArgument: unknown,
    argumentsList: unknown,
  ): unknown;

  /**
   * @spec ECMA-262 sec-reflect.ownkeys
   * @host obligated the operand: runs its [[OwnPropertyKeys]], code of a host exotic object
   * @lowering intrinsic:%OwnKeys%
   * @reviewed function ownKeys(target: object): (string | symbol)[];
   */
  function ownKeys(target: object): (string | symbol)[];
}

// ---------------------------------------------------------------------------
// Array
// ---------------------------------------------------------------------------

/**
 * `e instanceof Array` lowers to calculus `Tag.isArray`.
 * @globalName Array
 * @spec ECMA-262 sec-array
 * @lowering isArray
 * @reviewed Array: ArrayConstructor
 */
declare const ArrayInstanceof: unknown;

declare const Array: {
  /**
   * @spec ECMA-262 sec-array.isarray
   * @lowering isArray
   * @reviewed isArray(arg: any): arg is any[];
   */
  isArray(arg: unknown): boolean;

  /**
   * Empty `new Array<T>()` only.
   * @spec ECMA-262 sec-array
   * @reviewed new (arrayLength?: number): any[];
   * @reviewed new <T>(...items: T[]): T[];
   */
  new <T>(): T[];

  /**
   * `new Array<T>(n).fill(v)` lowers to `%ArrayFilled%(%ArrayLength%(n), v)`.
   * @spec ECMA-262 sec-array
   * @lowering filled:%ArrayLength%,%ArrayFilled%
   * @reviewed new <T>(arrayLength: number): T[];
   */
  new <T>(arrayLength: number): T[];

  /**
   * @spec ECMA-262 sec-array.from
   * @host the array's spine: a node list's table
   * @reviewed from<T>(arrayLike: ArrayLike<T>): T[];
   * @reviewed from<T>(iterable: Iterable<T> | ArrayLike<T>): T[];
   */
  from<T>(items: readonly T[]): Effects<{}, T[]>;
  from<T>(items: string): Effects<{}, string[]>;
  from<T>(items: NativeSetView<T>): Effects<{}, T[]>;
  from<T>(items: NativeIterator<T>): T[];

  /**
   * @spec ECMA-262 sec-array.from
   * @host the record's length or its iterator, whose values the callback takes at unknown
   * @reviewed from<T, U>(arrayLike: ArrayLike<T>, mapfn: (v: T, k: number) => U, thisArg?: any): U[];
   * @reviewed from<T, U>(iterable: Iterable<T> | ArrayLike<T>, mapfn: (v: T, k: number) => U, thisArg?: any): U[];
   * @resultElementsFrom mapfn
   */
  from<V, U>(
    items: Exact<{ readonly length: number }>,
    mapfn: (v: undefined, k: number) => Effects<{}, U>,
  ): Effects<{}, FreshRegion<U[]>>;
  /**
   * @requires safeInteger(items.length) && 0 <= items.length
   * @ensures result.length === items.length
   * @resultElementsFrom mapfn
   */
  from<V, U>(
    items: Exact<{ readonly length: number }>,
    mapfn: (v: undefined, k: number) => Effects<{}, U>,
  ): Effects<{}, FreshRegion<U[]>>;
  /**
   * @resultElementsFrom mapfn
   */
  from<V, U, E extends AtMost<KeepSpines>>(
    items: Exact<{ readonly length: number }>,
    mapfn: (v: undefined, k: number) => Effects<E, U>,
  ): Effects<E, FreshRegion<U[]>>;
  /**
   * @ensures result.length === items.length
   * @resultElementsFrom mapfn
   */
  from<V, U, E extends AtMost<KeepSpines>>(
    items: Dense<readonly V[]>,
    mapfn: (v: V, k: number) => Effects<E, U>,
  ): Effects<E, FreshRegion<U[]>>;
  from<V, U>(
    items: { readonly length: number },
    mapfn: (v: unknown, k: number) => U,
  ): U[];
  from<V, U>(items: string, mapfn: (v: string, k: number) => U): U[];
  from<V, U>(items: readonly V[], mapfn: (v: V, k: number) => U): U[];
  from<V, U>(items: NativeSetView<V>, mapfn: (v: V, k: number) => U): U[];
  from<V, U>(items: NativeIterator<V>, mapfn: (v: V, k: number) => U): U[];
};

// ---------------------------------------------------------------------------
// Error & NativeError constructors + instanceof
// ---------------------------------------------------------------------------

declare const Error: {
  /**
   * @spec ECMA-262 sec-error-message
   * @onThrow footprint
   * @reviewed new (message?: string): Error;
   */
  new (
    message: string,
  ): Effects<{ onThrow: true }, FreshObject<ErrorInstance & NonHostObject>>;
  /**
   * @spec ECMA-262 sec-error-message
   * @onThrow footprint
   * @reviewed new (message?: string, options?: ErrorOptions): Error;
   */
  new (
    message: string,
    options: ErrorOptions,
  ): Effects<{ onThrow: true }, FreshObject<ErrorInstance & NonHostObject>>;
  /**
   * @spec ECMA-262 sec-error-message
   * @onThrow footprint
   * @construct
   * @reviewed (message?: string): Error;
   */
  (
    message: string,
  ): Effects<{ onThrow: true }, FreshObject<ErrorInstance & NonHostObject>>;
  /**
   * @spec ECMA-262 sec-error-message
   * @onThrow footprint
   * @construct
   * @reviewed (message?: string, options?: ErrorOptions): Error;
   */
  (
    message: string,
    options: ErrorOptions,
  ): Effects<{ onThrow: true }, FreshObject<ErrorInstance & NonHostObject>>;
};

declare const TypeError: {
  /**
   * @spec ECMA-262 sec-nativeerror
   * @onThrow footprint
   * @reviewed new (message?: string): TypeError;
   */
  new (message: string): Effects<{ onThrow: true }, ErrorInstance>;
  /**
   * @spec ECMA-262 sec-nativeerror
   * @onThrow footprint
   * @reviewed new (message?: string, options?: ErrorOptions): TypeError;
   */
  new (
    message: string,
    options: ErrorOptions,
  ): Effects<{ onThrow: true }, ErrorInstance>;
};

declare const RangeError: {
  /**
   * @spec ECMA-262 sec-nativeerror
   * @onThrow footprint
   * @reviewed new (message?: string): RangeError;
   */
  new (message: string): Effects<{ onThrow: true }, ErrorInstance>;
  /**
   * @spec ECMA-262 sec-nativeerror
   * @onThrow footprint
   * @reviewed new (message?: string, options?: ErrorOptions): RangeError;
   */
  new (
    message: string,
    options: ErrorOptions,
  ): Effects<{ onThrow: true }, ErrorInstance>;
};

/**
 * @globalName Error
 * @spec ECMA-262 sec-instanceofoperator
 * @lowering intrinsic:%InstanceOf:Error%
 * @reviewed Error: ErrorConstructor
 */
declare const ErrorInstanceof: unknown;
/**
 * @globalName EvalError
 * @spec ECMA-262 sec-instanceofoperator
 * @lowering intrinsic:%InstanceOf:Error%
 * @reviewed EvalError: EvalErrorConstructor
 */
declare const EvalErrorInstanceof: unknown;
/**
 * @globalName RangeError
 * @spec ECMA-262 sec-instanceofoperator
 * @lowering intrinsic:%InstanceOf:Error%
 * @reviewed RangeError: RangeErrorConstructor
 */
declare const RangeErrorInstanceof: unknown;
/**
 * @globalName ReferenceError
 * @spec ECMA-262 sec-instanceofoperator
 * @lowering intrinsic:%InstanceOf:Error%
 * @reviewed ReferenceError: ReferenceErrorConstructor
 */
declare const ReferenceErrorInstanceof: unknown;
/**
 * @globalName SyntaxError
 * @spec ECMA-262 sec-instanceofoperator
 * @lowering intrinsic:%InstanceOf:Error%
 * @reviewed SyntaxError: SyntaxErrorConstructor
 */
declare const SyntaxErrorInstanceof: unknown;
/**
 * @globalName TypeError
 * @spec ECMA-262 sec-instanceofoperator
 * @lowering intrinsic:%InstanceOf:Error%
 * @reviewed TypeError: TypeErrorConstructor
 */
declare const TypeErrorInstanceof: unknown;
/**
 * @globalName URIError
 * @spec ECMA-262 sec-instanceofoperator
 * @lowering intrinsic:%InstanceOf:Error%
 * @reviewed URIError: URIErrorConstructor
 */
declare const URIErrorInstanceof: unknown;
/**
 * @globalName AggregateError
 * @spec ECMA-262 sec-instanceofoperator
 * @lowering intrinsic:%InstanceOf:Error%
 * @reviewed AggregateError: AggregateErrorConstructor
 */
declare const AggregateErrorInstanceof: unknown;

// ---------------------------------------------------------------------------
// RegExp, Collections, Promise, Date, JSON
// ---------------------------------------------------------------------------

declare const RegExp: {
  /**
   * @spec ECMA-262 sec-regexp-pattern-flags
   * @onThrow footprint
   * @preservesPublic
   * @preservesPublicHeap
   * @reviewed new (pattern: RegExp | string, flags?: string): RegExp;
   * @reviewed new (pattern: string, flags?: string): RegExp;
   */
  new (
    pattern: string,
    flags?: string,
  ): Effects<{ onThrow: true }, FreshObject<RegExp>>;
  /**
   * @spec ECMA-262 sec-regexp-pattern-flags
   * @onThrow footprint
   * @preservesPublic
   * @preservesPublicHeap
   * @reviewed new (pattern: RegExp | string): RegExp;
   */
  new (pattern: string): Effects<{ onThrow: true }, FreshObject<RegExp>>;
};

/**
 * @globalName Map
 * @spec ECMA-262 sec-instanceofoperator
 * @lowering intrinsic:%InstanceOf:Map%
 * @reviewed Map: MapConstructor
 */
declare const MapInstanceof: unknown;

/**
 * @globalName Set
 * @spec ECMA-262 sec-instanceofoperator
 * @lowering intrinsic:%InstanceOf:Set%
 * @reviewed Set: SetConstructor
 */
declare const SetInstanceof: unknown;

declare const Set: {
  /**
   * @spec ECMA-262 sec-set-iterable
   * @host the array's spine: a node list's table
   * @preservesPublic
   * @preservesPublicHeap
   * @reviewed new <T = any>(values?: readonly T[] | null): Set<T>;
   */
  new <T>(values?: readonly T[]): Effects<{}, FreshObject<Set<T>>>;
  /**
   * @spec ECMA-262 sec-set-iterable
   * @host the array's spine: a node list's table
   * @preservesPublic
   * @preservesPublicHeap
   * @reviewed new <T>(iterable?: Iterable<T> | null): Set<T>;
   */
  new <T>(values?: readonly T[]): Effects<{}, FreshObject<Set<T>>>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  new <T>(values: string): Effects<{}, FreshObject<Set<string>>>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  new <T>(values: NativeSetView<T>): Effects<{}, FreshObject<Set<T>>>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  new <T>(
    values: readonly T[] | NativeSetView<T>,
  ): Effects<{}, FreshObject<Set<T>>>;
  new <T>(values: SyncIterable<T>): FreshObject<Set<T>>;
  new <T>(values?: readonly T[] | SyncIterable<T> | null): FreshObject<Set<T>>;
};

declare const WeakMap: {
  /**
   * Empty construction only.
   * @spec ECMA-262 sec-weakmap-iterable
   * @host empty native collection allocation
   * @preservesPublic
   * @preservesPublicHeap
   * @reviewed new <K extends WeakKey = WeakKey, V = any>(entries?: readonly (readonly [K, V])[] | null): WeakMap<K, V>;
   * @reviewed new <K extends WeakKey = WeakKey, V = any>(iterable?: Iterable<readonly [K, V]> | null): WeakMap<K, V>;
   */
  new <K extends object, V>(): Effects<{}, FreshObject<WeakMap<K, V>>>;
};

declare const Map: {
  /**
   * @spec ECMA-262 sec-map-iterable
   * @host an array of pairs, which no node list is
   * @preservesPublic
   * @preservesPublicHeap
   * @reviewed new (): Map<any, any>;
   * @reviewed new <K, V>(entries?: readonly (readonly [K, V])[] | null): Map<K, V>;
   */
  new <K, V>(
    entries?: readonly (readonly [K, V])[],
  ): Effects<{}, FreshObject<Map<K, V>>>;
  /**
   * @spec ECMA-262 sec-map-iterable
   * @host an array of pairs, which no node list is
   * @preservesPublic
   * @preservesPublicHeap
   * @reviewed new <K, V>(iterable?: Iterable<readonly [K, V]> | null): Map<K, V>;
   */
  new <K, V>(
    entries?: readonly (readonly [K, V])[],
  ): Effects<{}, FreshObject<Map<K, V>>>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  new <K, V>(entries: NativeMapView<K, V>): Effects<{}, FreshObject<Map<K, V>>>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  new <K, V>(
    entries?: NativeMapView<K, V>,
  ): Effects<{}, FreshObject<Map<K, V>>>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  new <K, V>(
    entries?: readonly (readonly [K, V])[] | NativeMapView<K, V>,
  ): Effects<{}, FreshObject<Map<K, V>>>;
  new <K, V>(entries: SyncIterable<readonly [K, V]>): FreshObject<Map<K, V>>;
  new <K, V>(
    entries?:
      | readonly (readonly [K, V])[]
      | SyncIterable<readonly [K, V]>
      | null,
  ): FreshObject<Map<K, V>>;
};

declare const Promise: {
  /**
   * @spec ECMA-262 sec-promise.resolve
   * @lowering intrinsic:%PromiseResolve%
   * @reviewed resolve<T>(value: T): Promise<Awaited<T>>;
   */
  resolve<T>(value: T): unknown;
  /**
   * @spec ECMA-262 sec-promise.resolve
   * @lowering intrinsic:%AsyncComplete%
   * @reviewed resolve(): Promise<void>;
   */
  resolve(): unknown;
  /**
   * @spec ECMA-262 sec-promise.all, sec-performpromiseall, sec-performpromisethen
   * @host elements at Promise types: realm promises by the await assumption
   * @stores other
   * @lowering intrinsic:%PromiseAll%
   * @reviewed all<T extends readonly unknown[] | []>(values: T): Promise<{ -readonly [P in keyof T]: Awaited<T[P]>; }>;
   */
  all(values: unknown): unknown;
  /**
   * @spec ECMA-262 sec-promise.reject
   * @lowering intrinsic:%PromiseReject%
   * @reviewed reject<T = never>(reason?: any): Promise<T>;
   */
  reject(reason?: unknown): unknown;
  /**
   * @spec ECMA-262 sec-promise-executor, sec-createresolvingfunctions
   * @passesOwnAllocations
   * @lowering intrinsic:%NewPromise%
   * @reviewed new <T>(executor: (resolve: (value: T | PromiseLike<T>) => void, reject: (reason?: any) => void) => void): Promise<T>;
   */
  new (executor: unknown): unknown;
};

declare const Date: {
  /**
   * @spec ECMA-262 sec-date
   * @reviewed new (): Date;
   */
  new (): Date;
  /**
   * @spec ECMA-262 sec-date
   * @reviewed new (value: number | string): Date;
   * @reviewed new (value: number | string | Date): Date;
   */
  new (value: number | string): Date;
  /**
   * @spec ECMA-262 sec-date
   * @reviewed new (year: number, monthIndex: number, date?: number, hours?: number, minutes?: number, seconds?: number, ms?: number): Date;
   */
  new (
    year: number,
    monthIndex: number,
    date?: number,
    hours?: number,
    minutes?: number,
    seconds?: number,
    ms?: number,
  ): Date;
  /**
   * @spec ECMA-262 sec-date.now
   * @reviewed now(): number;
   */
  now(): number;
};

declare namespace JSON {
  /**
   * @spec ECMA-262 sec-json.parse, sec-internalizejsonproperty
   * @onThrow footprint
   * @passesOwnAllocations
   * @reviewed parse(text: string, reviver?: (this: any, key: string, value: any) => any): any;
   */
  function parse(text: string): Effects<{ onThrow: true }, ParsedJson>;

  /**
   * @spec ECMA-262 sec-json.stringify, sec-serializejsonproperty
   * @onThrow footprint
   * @passesOwnAllocations
   * @host without a replacer, JSON.stringify returns only a primitive string or undefined and exposes no host object reference (ECMA-262 sec-json.stringify); the empty-footprint form takes JsonValue, which enumerates no host object
   * @reviewed stringify(value: any, replacer?: (this: any, key: string, value: any) => any, space?: string | number): string;
   */
  function stringify(
    value: JsonValue,
    replacer?: null,
    space?: number | string,
  ): Effects<{ onThrow: true }, string>;
  function stringify(
    value: JsonRootObject,
    replacer?: null,
    space?: number | string,
  ): string;
  function stringify(
    value: unknown,
    replacer?: null,
    space?: number | string,
  ): string | undefined;

  /**
   * @spec ECMA-262 sec-json.stringify
   * @onThrow footprint
   * @host the parameter is JsonValue, whose serialization enumerates the keys of no host object (HOST-FAMILIES.md, Excluding host values)
   * @reviewed stringify(value: any, replacer?: (number | string)[] | null, space?: string | number): string;
   */
  function stringify(
    value: JsonValue,
    replacer?: null | readonly (number | string)[],
    space?: number | string,
  ): Effects<{ onThrow: true }, string>;
}
