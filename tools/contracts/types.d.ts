// Declarative contracts for stated library types (`library-types.mts`;
// SOURCE-CONTRACTS.md, "Stated library types"): TypedArrays, Node `Buffer`,
// `ArrayBuffer`, `DataView`, `BigIntStats`, `Dirent`, `TextDecoder`, `URL`,
// `Intl.*`, and DOM/Canvas/CSSOM host types and accessors.
//
// Each reviewed type pins every upstream declaration heading via `@reviewed`
// (with `[origin]` prefix when differing from the default `@origin`), and
// every method carries its audited `@spec` and trust fields.
import type { FreshObject } from "./helpers.d.ts";

/** Union of all supported byte-view typed arrays. */
export type Views = Uint8Array | Uint16Array | Int32Array | Float64Array;

/**
 * @typeModule tscert/node
 * @view uint8
 * @reviewed [library] interface Uint8Array<TArrayBuffer extends ArrayBufferLike = ArrayBufferLike> {
 * @reviewed [library] interface Uint8Array<TArrayBuffer extends ArrayBufferLike> {
 * @reviewed [@types/node] interface Uint8Array extends RelativeIndexable<number> {
 */
export interface Uint8Array {
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.fill
   * @elementWrite spines
   */
  fill(
    value: number,
    start?: number,
    end?: number,
  ): Effects<{ "all-views": "grow" }, Uint8Array>;
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.copywithin
   * @elementWrite spines
   */
  copyWithin(
    target: number,
    start: number,
    end?: number,
  ): Effects<{ "all-views": "grow" }, Uint8Array>;
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.set, sec-settypedarrayfromtypedarray
   * @elementWrite spines
   */
  set(
    source: Views,
    offset?: number,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-%typedarray%.prototype.subarray, sec-typedarrayspeciescreate */
  subarray(begin: number, end?: number): Effects<{}, Uint8Array>;
}

/**
 * @typeModule tscert/node
 * @view uint16
 * @reviewed [library] interface Uint16Array<TArrayBuffer extends ArrayBufferLike = ArrayBufferLike> {
 * @reviewed [library] interface Uint16Array<TArrayBuffer extends ArrayBufferLike> {
 */
export interface Uint16Array {
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.fill
   * @elementWrite spines
   */
  fill(
    value: number,
    start?: number,
    end?: number,
  ): Effects<{ "all-views": "grow" }, Uint16Array>;
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.copywithin
   * @elementWrite spines
   */
  copyWithin(
    target: number,
    start: number,
    end?: number,
  ): Effects<{ "all-views": "grow" }, Uint16Array>;
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.set, sec-settypedarrayfromtypedarray
   * @elementWrite spines
   */
  set(
    source: Views,
    offset?: number,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-%typedarray%.prototype.subarray, sec-typedarrayspeciescreate */
  subarray(begin: number, end?: number): Effects<{}, Uint16Array>;
}

/**
 * @typeModule tscert/node
 * @view int32
 * @reviewed [library] interface Int32Array<TArrayBuffer extends ArrayBufferLike = ArrayBufferLike> {
 * @reviewed [library] interface Int32Array<TArrayBuffer extends ArrayBufferLike> {
 */
export interface Int32Array {
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.fill
   * @elementWrite spines
   */
  fill(
    value: number,
    start?: number,
    end?: number,
  ): Effects<{ "all-views": "grow" }, Int32Array>;
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.copywithin
   * @elementWrite spines
   */
  copyWithin(
    target: number,
    start: number,
    end?: number,
  ): Effects<{ "all-views": "grow" }, Int32Array>;
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.set, sec-settypedarrayfromtypedarray
   * @elementWrite spines
   */
  set(
    source: Views,
    offset?: number,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-%typedarray%.prototype.subarray, sec-typedarrayspeciescreate */
  subarray(begin: number, end?: number): Effects<{}, Int32Array>;
}

/**
 * @typeModule tscert/node
 * @view float64
 * @reviewed [library] interface Float64Array<TArrayBuffer extends ArrayBufferLike = ArrayBufferLike> {
 * @reviewed [library] interface Float64Array<TArrayBuffer extends ArrayBufferLike> {
 */
export interface Float64Array {
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.fill
   * @elementWrite spines
   */
  fill(
    value: number,
    start?: number,
    end?: number,
  ): Effects<{ "all-views": "grow" }, Float64Array>;
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.copywithin
   * @elementWrite spines
   */
  copyWithin(
    target: number,
    start: number,
    end?: number,
  ): Effects<{ "all-views": "grow" }, Float64Array>;
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.set, sec-settypedarrayfromtypedarray
   * @elementWrite spines
   */
  set(
    source: Views,
    offset?: number,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-%typedarray%.prototype.subarray, sec-typedarrayspeciescreate */
  subarray(begin: number, end?: number): Effects<{}, Float64Array>;
}

/**
 * Node `Buffer` (`lib/buffer.js`), a `uint8` byte view with UTF-8 `toString`.
 * @typeModule tscert/node
 * @view uint8
 * @origin @types/node
 * @reviewed interface Buffer<TArrayBuffer extends ArrayBufferLike = ArrayBufferLike> extends Uint8Array<TArrayBuffer> {
 * @reviewed interface Buffer {
 */
export interface Buffer {
  /** @spec Node.js buf.toString */
  toString(encoding: "utf8"): Effects<{}, string>;
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.fill
   * @elementWrite spines
   */
  fill(
    value: number,
    start?: number,
    end?: number,
  ): Effects<{ "all-views": "grow" }, Buffer>;
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.copywithin
   * @elementWrite spines
   */
  copyWithin(
    target: number,
    start: number,
    end?: number,
  ): Effects<{ "all-views": "grow" }, Buffer>;
  /**
   * @spec ECMA-262 sec-%typedarray%.prototype.set, sec-settypedarrayfromtypedarray
   * @elementWrite spines
   */
  set(
    source: Views,
    offset?: number,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-%typedarray%.prototype.subarray, sec-typedarrayspeciescreate */
  subarray(begin: number, end?: number): Effects<{}, Buffer>;
}

/**
 * Fixed-size `ArrayBuffer` (ECMA-262 §25.1).
 * @typeModule tscert/node
 * @hostTag js:array-buffer
 * @reviewed [library] interface ArrayBuffer {
 */
export interface ArrayBuffer {
  readonly byteLength: number;
}

/**
 * Fresh unshared `ArrayBuffer` backing a `PrivateDataView`.
 * @typeModule tscert/node
 * @hostTag js:private-array-buffer
 */
export interface PrivateArrayBuffer {
  readonly byteLength: number;
}

/**
 * Standard `DataView` (ECMA-262 §25.3.4): `set*` writes `{ all-views: grow }`.
 * @typeModule tscert/node
 * @hostTag js:data-view
 * @reviewed [library] interface DataView<TArrayBuffer extends ArrayBufferLike = ArrayBufferLike> {
 * @reviewed [library] interface DataView<TArrayBuffer extends ArrayBufferLike> {
 */
export interface DataView {
  readonly byteLength: number;
  readonly byteOffset: number;
  /** @spec ECMA-262 sec-dataview.prototype.getint8 */
  getInt8(byteOffset: number): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getuint8 */
  getUint8(byteOffset: number): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getint16 */
  getInt16(byteOffset: number, littleEndian?: boolean): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getuint16 */
  getUint16(byteOffset: number, littleEndian?: boolean): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getint32 */
  getInt32(byteOffset: number, littleEndian?: boolean): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getuint32 */
  getUint32(byteOffset: number, littleEndian?: boolean): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getfloat32 */
  getFloat32(byteOffset: number, littleEndian?: boolean): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getfloat64 */
  getFloat64(byteOffset: number, littleEndian?: boolean): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getbigint64 */
  getBigInt64(byteOffset: number, littleEndian?: boolean): Effects<{}, bigint>;
  /** @spec ECMA-262 sec-dataview.prototype.getbiguint64 */
  getBigUint64(byteOffset: number, littleEndian?: boolean): Effects<{}, bigint>;
  /** @spec ECMA-262 sec-dataview.prototype.setint8
   * @elementWrite spines */
  setInt8(
    byteOffset: number,
    value: number,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setuint8
   * @elementWrite spines */
  setUint8(
    byteOffset: number,
    value: number,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setint16
   * @elementWrite spines */
  setInt16(
    byteOffset: number,
    value: number,
    littleEndian?: boolean,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setuint16
   * @elementWrite spines */
  setUint16(
    byteOffset: number,
    value: number,
    littleEndian?: boolean,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setint32
   * @elementWrite spines */
  setInt32(
    byteOffset: number,
    value: number,
    littleEndian?: boolean,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setuint32
   * @elementWrite spines */
  setUint32(
    byteOffset: number,
    value: number,
    littleEndian?: boolean,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setfloat32
   * @elementWrite spines */
  setFloat32(
    byteOffset: number,
    value: number,
    littleEndian?: boolean,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setfloat64
   * @elementWrite spines */
  setFloat64(
    byteOffset: number,
    value: number,
    littleEndian?: boolean,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setbigint64
   * @elementWrite spines */
  setBigInt64(
    byteOffset: number,
    value: bigint,
    littleEndian?: boolean,
  ): Effects<{ "all-views": "grow" }, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setbiguint64
   * @elementWrite spines */
  setBigUint64(
    byteOffset: number,
    value: bigint,
    littleEndian?: boolean,
  ): Effects<{ "all-views": "grow" }, undefined>;
}

/**
 * Unescaped `DataView` over a private `ArrayBuffer`: `set*` writes only its
 * private buffer (`emptyEffect`).
 * @typeModule tscert/node
 * @hostTag js:private-data-view
 */
export interface PrivateDataView {
  readonly byteLength: number;
  readonly byteOffset: number;
  /** @spec ECMA-262 sec-dataview.prototype.getint8 */
  getInt8(byteOffset: number): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getuint8 */
  getUint8(byteOffset: number): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getint16 */
  getInt16(byteOffset: number, littleEndian?: boolean): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getuint16 */
  getUint16(byteOffset: number, littleEndian?: boolean): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getint32 */
  getInt32(byteOffset: number, littleEndian?: boolean): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getuint32 */
  getUint32(byteOffset: number, littleEndian?: boolean): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getfloat32 */
  getFloat32(byteOffset: number, littleEndian?: boolean): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getfloat64 */
  getFloat64(byteOffset: number, littleEndian?: boolean): Effects<{}, number>;
  /** @spec ECMA-262 sec-dataview.prototype.getbigint64 */
  getBigInt64(byteOffset: number, littleEndian?: boolean): Effects<{}, bigint>;
  /** @spec ECMA-262 sec-dataview.prototype.getbiguint64 */
  getBigUint64(byteOffset: number, littleEndian?: boolean): Effects<{}, bigint>;
  /** @spec ECMA-262 sec-dataview.prototype.setint8 */
  setInt8(byteOffset: number, value: number): Effects<{}, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setuint8 */
  setUint8(byteOffset: number, value: number): Effects<{}, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setint16 */
  setInt16(
    byteOffset: number,
    value: number,
    littleEndian?: boolean,
  ): Effects<{}, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setuint16 */
  setUint16(
    byteOffset: number,
    value: number,
    littleEndian?: boolean,
  ): Effects<{}, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setint32 */
  setInt32(
    byteOffset: number,
    value: number,
    littleEndian?: boolean,
  ): Effects<{}, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setuint32 */
  setUint32(
    byteOffset: number,
    value: number,
    littleEndian?: boolean,
  ): Effects<{}, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setfloat32 */
  setFloat32(
    byteOffset: number,
    value: number,
    littleEndian?: boolean,
  ): Effects<{}, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setfloat64 */
  setFloat64(
    byteOffset: number,
    value: number,
    littleEndian?: boolean,
  ): Effects<{}, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setbigint64 */
  setBigInt64(
    byteOffset: number,
    value: bigint,
    littleEndian?: boolean,
  ): Effects<{}, undefined>;
  /** @spec ECMA-262 sec-dataview.prototype.setbiguint64 */
  setBigUint64(
    byteOffset: number,
    value: bigint,
    littleEndian?: boolean,
  ): Effects<{}, undefined>;
}

/**
 * Node `BigIntStats` (`fs.statSync(path, { bigint: true })`).
 * @typeModule tscert/node
 * @origin @types/node
 * @reviewed export interface BigIntStats extends StatsBase<bigint> {
 */
export interface BigIntStats {
  dev: bigint;
  mode: bigint;
  nlink: bigint;
  uid: bigint;
  gid: bigint;
  rdev: bigint;
  blksize: bigint;
  ino: bigint;
  size: bigint;
  blocks: bigint;
  atimeMs: bigint;
  mtimeMs: bigint;
  ctimeMs: bigint;
  birthtimeMs: bigint;
  atimeNs: bigint;
  mtimeNs: bigint;
  ctimeNs: bigint;
  birthtimeNs: bigint;
  /** @spec Node.js stats.isFile
   * @onThrow footprint */
  isFile(): unknown;
  /** @spec Node.js stats.isDirectory
   * @onThrow footprint */
  isDirectory(): unknown;
  /** @spec Node.js stats.isBlockDevice
   * @onThrow footprint */
  isBlockDevice(): unknown;
  /** @spec Node.js stats.isCharacterDevice
   * @onThrow footprint */
  isCharacterDevice(): unknown;
  /** @spec Node.js stats.isSymbolicLink
   * @onThrow footprint */
  isSymbolicLink(): unknown;
  /** @spec Node.js stats.isFIFO
   * @onThrow footprint */
  isFIFO(): unknown;
  /** @spec Node.js stats.isSocket
   * @onThrow footprint */
  isSocket(): unknown;
}

/**
 * Node `Dirent<string>` (`fs.readdirSync(path, { withFileTypes: true })`).
 * @typeModule tscert/node
 * @origin @types/node
 * @typeArgs string
 * @reviewed export class Dirent<Name extends string | Buffer = string> {
 * @reviewed export class Dirent {
 */
export interface Dirent {
  /** @openRead */
  name: string;
  parentPath: string;
  /** @spec Node.js dirent.isFile
   * @onThrow footprint */
  isFile(): unknown;
  /** @spec Node.js dirent.isDirectory
   * @onThrow footprint */
  isDirectory(): unknown;
  /** @spec Node.js dirent.isBlockDevice
   * @onThrow footprint */
  isBlockDevice(): unknown;
  /** @spec Node.js dirent.isCharacterDevice
   * @onThrow footprint */
  isCharacterDevice(): unknown;
  /** @spec Node.js dirent.isSymbolicLink
   * @onThrow footprint */
  isSymbolicLink(): unknown;
  /** @spec Node.js dirent.isFIFO
   * @onThrow footprint */
  isFIFO(): unknown;
  /** @spec Node.js dirent.isSocket
   * @onThrow footprint */
  isSocket(): unknown;
}

/**
 * WHATWG / Node `TextDecoder`.
 * @typeModule tscert/node
 */
export interface TextDecoder {
  /** @spec WHATWG Encoding dom-textdecoder-decode
   * @onThrow footprint */
  decode(input: Uint8Array): string;
}

/**
 * Opaque WHATWG `URL` host object (no direct member access admitted;
 * `new URL(…).href` lowers via `%URL:href%`).
 * @typeModule tscert/node
 * @hostTag node:url
 * @origin @types/node
 * @reviewed interface URL extends _URL {
 */
export interface URL {}

/**
 * Segment yielded by `Intl.Segments` iteration (ECMA-402).
 * @typeModule tscert/node
 * @reviewed [library] interface SegmentData {
 */
export interface SegmentData {
  segment: string;
  index: number;
  input: string;
  isWordLike?: boolean;
}

/**
 * `Intl.Segments` host object (`for...of` steps `%Iterate:Segments%`).
 * @typeModule tscert/node
 * @hostTag intl:segments
 * @also SegmentData
 * @reviewed [library] interface Segments {
 */
export interface Segments {}

/**
 * `Intl.Segmenter` host object (ECMA-402).
 * @typeModule tscert/node
 * @hostTag intl:segmenter
 * @reviewed [library] interface Segmenter {
 */
export interface Segmenter {
  /**
   * @spec ECMA-402 sec-intl.segmenter.prototype.segment, sec-createsegmentsobject
   * @preservesPublic
   * @preservesPublicHeap
   */
  segment(this: Segmenter, input: string): Effects<{}, FreshObject<Segments>>;
}

/**
 * `Intl.DateTimeFormat` host object (ECMA-402).
 * @typeModule tscert/intl
 * @hostTag intl:date-time-format
 * @reviewed [library] interface DateTimeFormat {
 */
export interface DateTimeFormat {
  /** @spec ECMA-402 sec-intl.datetimeformat.prototype.resolvedoptions */
  resolvedOptions(): Effects<{}, { readonly locale: string }>;
}

/**
 * DOM `TextMetrics` returned by `CanvasRenderingContext2D.measureText`.
 * @typeModule tscert/dom
 * @hostTag dom:text-metrics
 * @reviewed [library] interface TextMetrics {
 */
export interface TextMetrics {
  readonly width: number;
  readonly actualBoundingBoxLeft: number;
  readonly actualBoundingBoxRight: number;
}

/**
 * DOM 2D canvas rendering context and its audited host getters/setters.
 * @typeModule tscert/dom
 * @hostTag dom:canvas-2d
 * @reviewed [library] interface CanvasRenderingContext2D extends CanvasCompositing, CanvasDrawImage, CanvasDrawPath, CanvasFillStrokeStyles, CanvasFilters, CanvasImageData, CanvasImageSmoothing, CanvasPath, CanvasPathDrawingStyles, CanvasRect, CanvasSettings, CanvasShadowStyles, CanvasState, CanvasText, CanvasTextDrawingStyles, CanvasTransform, CanvasUserInterface {
 */
export interface CanvasRenderingContext2D {
  /**
   * @spec WHATWG HTML dom-context-2d-measuretext
   * @preservesPublic
   * @preservesPublicHeap
   */
  measureText(
    this: CanvasRenderingContext2D,
    text: string,
  ): Effects<{}, FreshObject<TextMetrics>>;
  /**
   * @intrinsic %CanvasGet:font%
   * @spec WHATWG HTML CanvasRenderingContext2D font
   */
  get font(): string;
  /**
   * @intrinsic %CanvasSet:font%
   * @spec WHATWG HTML CanvasRenderingContext2D font
   */
  set font(value: string);
  /**
   * @intrinsic %CanvasGet:letterSpacing%
   * @spec WHATWG HTML CanvasRenderingContext2D letterSpacing
   */
  get letterSpacing(): string | undefined;
  /**
   * @intrinsic %CanvasSet:letterSpacing%
   * @spec WHATWG HTML CanvasRenderingContext2D letterSpacing
   */
  set letterSpacing(value: string);
  /**
   * @intrinsic %CanvasSet:lang%
   * @spec WHATWG HTML CanvasRenderingContext2D lang
   */
  set lang(value: string);
  /**
   * @intrinsic %CanvasSet:fontKerning%
   * @spec WHATWG HTML CanvasRenderingContext2D fontKerning
   */
  set fontKerning(value: "auto" | "normal" | "none");
  /**
   * @intrinsic %CanvasSet:textRendering%
   * @spec WHATWG HTML CanvasRenderingContext2D textRendering
   */
  set textRendering(
    value:
      | "auto"
      | "optimizeSpeed"
      | "optimizeLegibility"
      | "geometricPrecision",
  );
}

/**
 * @reviewed [library] interface OffscreenCanvasRenderingContext2D extends CanvasCompositing, CanvasDrawImage, CanvasDrawPath, CanvasFillStrokeStyles, CanvasFilters, CanvasImageData, CanvasImageSmoothing, CanvasPath, CanvasPathDrawingStyles, CanvasRect, CanvasShadowStyles, CanvasState, CanvasText, CanvasTextDrawingStyles, CanvasTransform {
 */
export type OffscreenCanvasRenderingContext2D = CanvasRenderingContext2D;

/**
 * DOM `OffscreenCanvas` (and `HTMLCanvasElement`).
 * @typeModule tscert/dom
 * @hostTag dom:canvas
 * @reviewed [library] interface OffscreenCanvas extends EventTarget {
 */
export interface OffscreenCanvas {
  /**
   * @spec WHATWG HTML dom-offscreencanvas-getcontext, dom-canvas-getcontext
   * @stores other
   * @preservesPublic
   * @preservesPublicHeap
   */
  getContext(
    this: OffscreenCanvas,
    id: "2d",
  ): Effects<{}, CanvasRenderingContext2D | null>;
}

/**
 * @reviewed [library] interface HTMLCanvasElement extends HTMLElement {
 */
export type HTMLCanvasElement = OffscreenCanvas;

/**
 * DOM `DOMRect` returned by `Element.getBoundingClientRect`.
 * @typeModule tscert/dom
 * @hostTag dom:rectangle
 */
export interface DOMRect {
  readonly width: number;
}

/**
 * DOM `Element` host object and its `textContent` host setter.
 * @typeModule tscert/dom
 * @hostTag dom:element
 * @reviewed [library] interface Element extends Node, ARIAMixin, Animatable, ChildNode, NonDocumentTypeChildNode, ParentNode, Slottable {
 */
export interface Element {
  readonly lang: string | undefined;
  /**
   * @spec WHATWG DOM dom-node-appendchild, concept-node-insert, queueing-a-mutation-record
   * @stores other
   */
  appendChild(child: Element): Effects<{}, Element>;
  /**
   * @spec WHATWG DOM dom-node-removechild, concept-node-remove, queueing-a-mutation-record
   * @stores other
   */
  removeChild(child: Element): Effects<{}, Element>;
  /**
   * @spec CSSOM View dom-element-getboundingclientrect
   * @preservesPublic
   * @preservesPublicHeap
   */
  getBoundingClientRect(this: Element): Effects<{}, FreshObject<DOMRect>>;
  /**
   * @intrinsic %DOMSet:textContent%
   * @spec CSSOM and WHATWG DOM textContent
   */
  set textContent(value: string | null);
}

/**
 * DOM inline style declaration and its `cssText` host setter.
 * @typeModule tscert/dom
 * @hostTag dom:inline-style
 */
export interface InlineStyle {
  /**
   * @spec CSSOM dom-cssstyledeclaration-setproperty, update-style-attribute-for; WHATWG DOM queueing-a-mutation-record
   * @stores other
   */
  setProperty(
    property: string,
    value: string,
    priority?: string,
  ): Effects<{}, undefined>;
  /**
   * @intrinsic %DOMSet:cssText%
   * @spec CSSOM and WHATWG DOM cssText
   */
  set cssText(value: string);
}

/**
 * DOM `HTMLElement` (and `HTMLSpanElement`).
 * @typeModule tscert/dom
 * @reviewed [library] interface HTMLElement extends Element, ElementCSSInlineStyle, ElementContentEditable, GlobalEventHandlers, HTMLOrSVGElement {
 */
export interface HTMLElement extends Element {
  readonly style: InlineStyle;
}

/**
 * @reviewed [library] interface HTMLSpanElement extends HTMLElement {
 */
export type HTMLSpanElement = HTMLElement;

/**
 * Element returned by `document.createElement("span")` (may lack inline
 * `style` in a non-HTML document).
 * @typeModule tscert/dom
 */
export interface CreatedSpan extends Element {
  readonly style: InlineStyle | undefined;
}

/**
 * CSSOM `CSSStyleDeclaration` returned by `getComputedStyle(element)`.
 * @typeModule tscert/dom
 * @hostTag dom:computed-style
 * @reviewed [library] interface CSSStyleDeclaration extends CSSStyleProperties {
 * @reviewed [library] interface CSSStyleDeclaration {
 */
export interface CSSStyleDeclaration {
  readonly width: string;
}

/**
 * DOM `Document`.
 * @typeModule tscert/dom
 * @hostTag dom:document
 */
export interface Document {
  readonly documentElement: Element | null;
  readonly body: HTMLElement | null;
  readonly head: HTMLElement | null;
  /**
   * @spec WHATWG DOM dom-document-createelement, concept-create-element
   * @preservesPublic
   * @publicResult
   * @preservesPublicHeap
   */
  createElement(
    this: Document,
    localName: "canvas",
  ): Effects<{}, FreshObject<OffscreenCanvas>>;
  /**
   * @preservesPublic
   * @publicResult
   * @preservesPublicHeap
   */
  createElement(
    this: Document,
    localName: "span",
  ): Effects<{}, FreshObject<CreatedSpan>>;
}

/**
 * DOM `Navigator`.
 * @typeModule tscert/dom
 * @hostTag dom:navigator
 */
export interface Navigator {
  readonly userAgent: string;
  readonly platform: string;
}

/**
 * Node `crypto.Hash` returned by `createHash("sha256")`.
 * @typeModule tscert/crypto
 */
export interface Hash {
  /**
   * @spec Node.js hash.update
   * @onThrow footprint
   */
  update(data: string | Uint8Array): this;
  /**
   * @spec Node.js hash.digest
   * @onThrow footprint
   */
  digest(encoding: "hex"): string;
}
