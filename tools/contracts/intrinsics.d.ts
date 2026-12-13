// Declarative contracts for static/fixed-signature verifier intrinsics
// (`tools/intrinsics.mts`; SOURCE-CONTRACTS.md, "Declarative foreign contracts").
//
// Parametric/AST-indexed calculus intrinsics (`%Await%`, `%AsyncReturn%`,
// `%PromiseResolve%`, `%Iterate:*%`, `%Spread:*%`, `%RestFrom:k%`,
// `%Freeze:K%`, `%Enum:E%`, `%Read:k%`, `%ElementAt%`, `%ByteAt%`,
// `%ByteSet%`) stay in `tools/intrinsics.mts` as documented built-in
// exceptions (`tools/contracts/README.md`).
import type {
  FreshObject,
  FreshRegion,
  Guards,
  NativeMapView,
  NativeSetView,
  NonHost,
} from "./helpers.d.ts";
import type {
  Buffer,
  DateTimeFormat,
  Float64Array,
  Int32Array,
  PrivateArrayBuffer,
  PrivateDataView,
  Segmenter,
  Uint16Array,
  Uint8Array,
} from "./types.d.ts";

type Views = Uint8Array | Uint16Array | Int32Array | Float64Array;
type Primitive = null | undefined | boolean | number | string | bigint | symbol;
type PropertyKey = string | number | symbol;

type SegmenterOptions = {
  readonly localeMatcher?: "best fit" | "lookup" | undefined;
  readonly granularity?: "grapheme" | "word" | "sentence" | undefined;
};

declare namespace Intrinsics {
  /**
   * @intrinsic %AsyncComplete%
   * @spec ECMA-262 sec-promise.resolve
   * @onThrow footprint
   */
  function asyncComplete(): Promise<void>;

  /**
   * @intrinsic %PromiseAll%
   * @spec ECMA-262 sec-promise.all, sec-performpromiseall, sec-performpromisethen
   * @onThrow footprint
   * @stores other
   */
  function promiseAll<T>(values: readonly Promise<T>[]): Promise<Dense<T[]>>;

  /**
   * @intrinsic %PromiseReject%
   * @spec ECMA-262 sec-promise.reject
   * @onThrow footprint
   */
  function promiseReject<T>(reason: unknown): Promise<T>;

  /**
   * @intrinsic %NewPromise%
   * @spec ECMA-262 sec-promise-executor, sec-createresolvingfunctions
   * @onThrow footprint
   * @passesOwnAllocations
   */
  function newPromise<T extends Primitive>(
    executor: (
      resolve: (value: T) => void,
      reject: (reason: unknown) => void,
    ) => void,
  ): Promise<T>;

  /**
   * @intrinsic %NewDateTimeFormat%
   * @spec ECMA-402 sec-intl-datetimeformat-constructor
   */
  function newDateTimeFormat(): Effects<{}, DateTimeFormat>;

  /**
   * @intrinsic %NewPrivateBuffer%
   * @spec ECMA-262 sec-arraybuffer-length
   */
  function newPrivateBuffer(
    byteLength: number,
  ): Effects<{}, PrivateArrayBuffer>;

  /**
   * @intrinsic %NewPrivateDataView%
   * @spec ECMA-262 sec-dataview-buffer-byteoffset-bytelength
   */
  function newPrivateDataView(
    buffer: PrivateArrayBuffer,
    byteOffset?: number,
    byteLength?: number,
  ): Effects<{}, PrivateDataView>;

  /**
   * @intrinsic %NewSegmenter%
   * @spec ECMA-402 sec-intl-segmenter-constructor
   * @preservesPublic
   */
  function newSegmenter(
    locales: undefined | string,
    options: SegmenterOptions | undefined,
  ): Effects<{}, FreshObject<Segmenter>>;

  /**
   * @intrinsic %Iterate:ForIn%
   * @spec ECMA-262 sec-enumerate-object-properties, sec-createlistiteratorrecord
   * @onThrow footprint
   */
  function iterateForIn<V>(dict: {
    readonly [k: string]: V;
  }): (this: unknown) => { readonly value: [string, V] } | null;

  /**
   * @intrinsic %ForIn%
   * @spec ECMA-262 sec-enumerate-object-properties
   * @onThrow footprint
   */
  function forIn(target: unknown): readonly string[];

  /**
   * @intrinsic %HasProperty%
   * @spec ECMA-262 sec-hasproperty
   */
  function hasProperty(key: PropertyKey, target: object): Effects<{}, boolean>;

  /**
   * @intrinsic %ThrowUninitialized%
   * @spec ECMA-262 sec-getbindingvalue
   * @onThrow footprint
   */
  function throwUninitialized(): Effects<{ onThrow: true }, never>;

  /**
   * @intrinsic %SymbolFor%
   * @spec ECMA-262 sec-symbol.for
   * @onThrow footprint
   */
  function symbolFor(key: string): symbol;

  /**
   * @intrinsic %SymbolKeyFor%
   * @spec ECMA-262 sec-symbol.keyfor
   * @onThrow footprint
   */
  function symbolKeyFor(sym: symbol): string | undefined;

  /**
   * @intrinsic %ImportMeta:url%
   * @spec Node.js import.meta.url
   * @onThrow footprint
   */
  function importMetaUrl(): unknown;

  /**
   * @intrinsic %ImportMeta:dirname%
   * @spec Node.js import.meta.dirname
   * @onThrow footprint
   */
  function importMetaDirname(): unknown;

  /**
   * @intrinsic %ImportMeta:filename%
   * @spec Node.js import.meta.filename
   * @onThrow footprint
   */
  function importMetaFilename(): unknown;

  /**
   * @intrinsic %ImportMeta:resolve%
   * @spec Node.js import.meta.resolve
   * @onThrow footprint
   */
  function importMetaResolve(specifier: string): unknown;

  /**
   * @intrinsic %ArrayLength%
   * @spec ECMA-262 sec-array, sec-arraycreate
   * @ensures safeInteger(result) && safeInteger(n) && 0 <= result && result <= 0xffffffff && result === n
   */
  function arrayLength(n: number): Effects<{}, number>;

  /**
   * @intrinsic %ArrayFilled%
   * @spec ECMA-262 sec-array, sec-array.prototype.fill
   * @preservesPublic
   * @ensures safeInteger(size) && result.length === size
   * @ensures value !== null || forall i in result: result[i] === null
   * @ensures value !== undefined || forall i in result: result[i] === undefined
   * @ensures value !== true || forall i in result: result[i] === true
   * @ensures value !== false || forall i in result: result[i] === false
   */
  function arrayFilled<T>(
    size: number,
    value: T,
  ): Effects<{}, FreshRegion<Dense<T[]>>>;

  /**
   * @intrinsic %URL:href%
   * @spec WHATWG URL href getter
   */
  function urlHref(input: string, base?: string): Effects<{}, string>;

  /**
   * @intrinsic %PathToFileURL:href%
   * @spec Node.js url.pathToFileURL
   * @onThrow footprint
   */
  function pathToFileHref(path: string): string;

  /**
   * @intrinsic %AssertionFailure%
   * @spec Node.js assert.AssertionError
   * @onThrow footprint
   */
  function assertionFailure(message?: string): unknown;

  /**
   * @intrinsic %InstanceOf:Error%
   * @spec ECMA-262 sec-instanceofoperator, sec-ordinaryhasinstance
   */
  function instanceOfError(value: unknown): Effects<{}, boolean>;

  /**
   * @intrinsic %OrdinaryHasInstance%
   * @spec ECMA-262 sec-ordinaryhasinstance
   */
  function ordinaryHasInstance(
    value: unknown,
    proto: unknown,
  ): Effects<{}, boolean>;

  /**
   * @intrinsic %InstanceOf:Map%
   * @spec ECMA-262 sec-instanceofoperator, sec-ordinaryhasinstance
   */
  function instanceOfMap(value: unknown): Effects<{}, boolean>;
  function instanceOfMap(
    value: unknown,
  ): Effects<{}, Guards<0, NativeMapView<unknown, unknown>>>;

  /**
   * @intrinsic %InstanceOf:Set%
   * @spec ECMA-262 sec-instanceofoperator, sec-ordinaryhasinstance
   */
  function instanceOfSet(value: unknown): Effects<{}, boolean>;
  function instanceOfSet(
    value: unknown,
  ): Effects<{}, Guards<0, NativeSetView<unknown>>>;

  /**
   * @intrinsic %OwnKeys%
   * @spec ECMA-262 sec-object.keys, sec-enumerableownproperties
   */
  function ownKeys(target: NonHost): Effects<{}, Dense<(string | symbol)[]>>;

  /**
   * @intrinsic %PrototypeIs:Object%
   * @spec ECMA-262 sec-object.getprototypeof
   */
  function prototypeIsObject(target: NonHost): Effects<{}, boolean>;

  /**
   * @intrinsic %OwnString%
   * @spec ECMA-262 sec-object.getownpropertydescriptor
   */
  function ownString(
    target: unknown,
    key: PropertyKey,
  ): Effects<{}, string | undefined>;

  /**
   * @intrinsic %ByteLength%
   * @spec ECMA-262 sec-get-%typedarray%.prototype.length
   * @noPrivLeak
   * @ensures safeInteger(result) && result === view.length
   */
  function byteLength(view: Views): Effects<{}, number>;

  /**
   * @intrinsic %ByteSubarray%
   * @spec ECMA-262 sec-%typedarray%.prototype.subarray, sec-typedarrayspeciescreate
   * @preservesPublic
   * @preservesPublicHeap
   */
  function byteSubarray(
    view: Buffer,
    begin?: number,
    end?: number,
  ): Effects<{}, Buffer>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  function byteSubarray(
    view: Uint8Array,
    begin?: number,
    end?: number,
  ): Effects<{}, Uint8Array>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  function byteSubarray(
    view: Uint16Array,
    begin?: number,
    end?: number,
  ): Effects<{}, Uint16Array>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  function byteSubarray(
    view: Int32Array,
    begin?: number,
    end?: number,
  ): Effects<{}, Int32Array>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  function byteSubarray(
    view: Float64Array,
    begin?: number,
    end?: number,
  ): Effects<{}, Float64Array>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   */
  function byteSubarray(
    view: Views,
    begin?: number,
    end?: number,
  ): Effects<{}, Views>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   * @requires safeInteger(begin) && safeInteger(end) && 0 <= begin && begin <= end && end <= view.length
   * @ensures result.length === end - begin
   */
  function byteSubarray(
    view: Buffer,
    begin: number,
    end: number,
  ): Effects<{}, Buffer>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   * @requires safeInteger(begin) && safeInteger(end) && 0 <= begin && begin <= end && end <= view.length
   * @ensures result.length === end - begin
   */
  function byteSubarray(
    view: Uint8Array,
    begin: number,
    end: number,
  ): Effects<{}, Uint8Array>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   * @requires safeInteger(begin) && safeInteger(end) && 0 <= begin && begin <= end && end <= view.length
   * @ensures result.length === end - begin
   */
  function byteSubarray(
    view: Uint16Array,
    begin: number,
    end: number,
  ): Effects<{}, Uint16Array>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   * @requires safeInteger(begin) && safeInteger(end) && 0 <= begin && begin <= end && end <= view.length
   * @ensures result.length === end - begin
   */
  function byteSubarray(
    view: Int32Array,
    begin: number,
    end: number,
  ): Effects<{}, Int32Array>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   * @requires safeInteger(begin) && safeInteger(end) && 0 <= begin && begin <= end && end <= view.length
   * @ensures result.length === end - begin
   */
  function byteSubarray(
    view: Float64Array,
    begin: number,
    end: number,
  ): Effects<{}, Float64Array>;
  /**
   * @preservesPublic
   * @preservesPublicHeap
   * @requires safeInteger(begin) && safeInteger(end) && 0 <= begin && begin <= end && end <= view.length
   * @ensures result.length === end - begin
   */
  function byteSubarray(
    view: Views,
    begin: number,
    end: number,
  ): Effects<{}, Views>;

  /**
   * @intrinsic %ByteFill%
   * @spec ECMA-262 sec-%typedarray%.prototype.fill
   * @elementWrite spines
   * @returnsReceiver
   * @preservesPublic
   * @preservesPublicHeap
   * @noPrivLeak
   */
  function byteFill(
    this: Buffer,
    value: number,
    start?: number,
    end?: number,
  ): Effects<{ "this.buffer": "grow" }, Buffer>;
  /**
   * @elementWrite spines
   * @returnsReceiver
   * @preservesPublic
   * @preservesPublicHeap
   * @noPrivLeak
   */
  function byteFill(
    this: Uint8Array,
    value: number,
    start?: number,
    end?: number,
  ): Effects<{ "this.buffer": "grow" }, Uint8Array>;
  /**
   * @elementWrite spines
   * @returnsReceiver
   * @preservesPublic
   * @preservesPublicHeap
   * @noPrivLeak
   */
  function byteFill(
    this: Uint16Array,
    value: number,
    start?: number,
    end?: number,
  ): Effects<{ "this.buffer": "grow" }, Uint16Array>;
  /**
   * @elementWrite spines
   * @returnsReceiver
   * @preservesPublic
   * @preservesPublicHeap
   * @noPrivLeak
   */
  function byteFill(
    this: Int32Array,
    value: number,
    start?: number,
    end?: number,
  ): Effects<{ "this.buffer": "grow" }, Int32Array>;
  /**
   * @elementWrite spines
   * @returnsReceiver
   * @preservesPublic
   * @preservesPublicHeap
   * @noPrivLeak
   */
  function byteFill(
    this: Float64Array,
    value: number,
    start?: number,
    end?: number,
  ): Effects<{ "this.buffer": "grow" }, Float64Array>;
  /**
   * @elementWrite spines
   * @returnsReceiver
   * @preservesPublic
   * @preservesPublicHeap
   * @noPrivLeak
   */
  function byteFill(
    this: Views,
    value: number,
    start?: number,
    end?: number,
  ): Effects<{ "this.buffer": "grow" }, Views>;

  /**
   * @intrinsic %ByteCopyWithin%
   * @spec ECMA-262 sec-%typedarray%.prototype.copywithin
   * @elementWrite spines
   * @returnsReceiver
   * @preservesPublic
   * @preservesPublicHeap
   * @noPrivLeak
   */
  function byteCopyWithin(
    this: Buffer,
    target: number,
    start: number,
    end?: number,
  ): Effects<{ "this.buffer": "grow" }, Buffer>;
  /**
   * @elementWrite spines
   * @returnsReceiver
   * @preservesPublic
   * @preservesPublicHeap
   * @noPrivLeak
   */
  function byteCopyWithin(
    this: Uint8Array,
    target: number,
    start: number,
    end?: number,
  ): Effects<{ "this.buffer": "grow" }, Uint8Array>;
  /**
   * @elementWrite spines
   * @returnsReceiver
   * @preservesPublic
   * @preservesPublicHeap
   * @noPrivLeak
   */
  function byteCopyWithin(
    this: Uint16Array,
    target: number,
    start: number,
    end?: number,
  ): Effects<{ "this.buffer": "grow" }, Uint16Array>;
  /**
   * @elementWrite spines
   * @returnsReceiver
   * @preservesPublic
   * @preservesPublicHeap
   * @noPrivLeak
   */
  function byteCopyWithin(
    this: Int32Array,
    target: number,
    start: number,
    end?: number,
  ): Effects<{ "this.buffer": "grow" }, Int32Array>;
  /**
   * @elementWrite spines
   * @returnsReceiver
   * @preservesPublic
   * @preservesPublicHeap
   * @noPrivLeak
   */
  function byteCopyWithin(
    this: Float64Array,
    target: number,
    start: number,
    end?: number,
  ): Effects<{ "this.buffer": "grow" }, Float64Array>;
  /**
   * @elementWrite spines
   * @returnsReceiver
   * @preservesPublic
   * @preservesPublicHeap
   * @noPrivLeak
   */
  function byteCopyWithin(
    this: Views,
    target: number,
    start: number,
    end?: number,
  ): Effects<{ "this.buffer": "grow" }, Views>;

  /**
   * @intrinsic %ByteCopy%
   * @spec ECMA-262 sec-%typedarray%.prototype.set
   * @elementWrite spines
   * @preservesPublic
   * @preservesPublicHeap
   * @noPrivLeak
   */
  function byteCopy(
    this: Views,
    source: Views,
    offset?: number,
  ): Effects<{ "this.buffer": "grow" }, undefined>;

  /**
   * @intrinsic %TypeOf:document%
   * @spec ECMA-262 sec-typeof-operator; WHATWG HTML document
   * @noPrivLeak
   */
  function typeOfDocument(): Effects<{}, "undefined" | "object">;

  /**
   * @intrinsic %TypeOf:navigator%
   * @spec ECMA-262 sec-typeof-operator; WHATWG HTML navigator
   * @noPrivLeak
   */
  function typeOfNavigator(): Effects<{}, "undefined" | "object">;

  /**
   * @intrinsic %TypeOf:OffscreenCanvas%
   * @spec ECMA-262 sec-typeof-operator; WHATWG HTML OffscreenCanvas
   * @noPrivLeak
   */
  function typeOfOffscreenCanvas(): Effects<{}, "undefined" | "function">;
}
