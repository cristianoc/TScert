// Declarative contracts for the primitive wrapper prototypes:
// `String.prototype`, `Number.prototype`, `BigInt.prototype`, and
// `Boolean.prototype` (SOURCE-CONTRACTS.md, "Prototype contracts").
//
// Each member is checked verbatim against TypeScript's `lib.es*.d.ts`
// (`@reviewed`, or the member's own text when omitted), typechecked by
// `tools/tsconfig.json` against `tools/resolvable.d.ts`, and every member
// stating `@requires`/`@ensures` bounds is enforced against Node execution
// by `tests/native-contracts.mts`.
//
// A member whose upstream declaration admits a `RegExp`, a replacer callback,
// or `Intl` options (which run object conversions) is narrowed here to the
// pure string/primitive overloads; omitted members remain refused.
export {};

/** `locales`, as the host reads it without running client code: a tag, or a
 * dense readonly array of tags read by index; malformed tags throw `RangeError`. */
type Locales = string | Dense<readonly string[]>;

interface String {
  /** @spec ECMA-262 sec-string.prototype.tostring */
  toString(): string;

  /** @spec ECMA-262 sec-string.prototype.valueof */
  valueOf(): string;

  /** @spec ECMA-262 sec-string.prototype.charat */
  charAt(pos: number): string;

  /**
   * Primitive receiver and numeric position run no coercion callbacks.
   * The bounded overload returns a safe integer UTF-16 code unit; the general
   * overload admits `NaN` for out-of-range positions.
   * @spec ECMA-262 sec-string.prototype.charcodeat
   * @reviewed charCodeAt(index: number): number;
   * @requires safeInteger(index) && 0 <= index && index < this.length
   * @ensures safeInteger(result) && 0 <= result && result <= 0xffff
   */
  charCodeAt(index: number): Effects<{}, number>;
  charCodeAt(index: number): number;

  /** @spec ECMA-262 sec-string.prototype.concat */
  concat(...strings: string[]): string;

  /**
   * A non-empty needle cannot match at `this.length`, giving a strict upper
   * bound; an empty needle can return `this.length` (`"a".indexOf("", 1) === 1`).
   * @spec ECMA-262 sec-string.prototype.indexof
   * @reviewed indexOf(searchString: string, position?: number): number;
   * @requires 0 < searchString.length
   * @ensures safeInteger(result) && -1 <= result && result < this.length
   */
  indexOf(searchString: string, position?: number): Effects<{}, number>;
  /** @ensures safeInteger(result) && -1 <= result && result <= this.length */
  indexOf(searchString: string, position?: number): Effects<{}, number>;

  /**
   * Same bounds as `indexOf` (`"a".lastIndexOf("") === 1`).
   * @spec ECMA-262 sec-string.prototype.lastindexof
   * @reviewed lastIndexOf(searchString: string, position?: number): number;
   * @requires 0 < searchString.length
   * @ensures safeInteger(result) && -1 <= result && result < this.length
   */
  lastIndexOf(searchString: string, position?: number): Effects<{}, number>;
  /** @ensures safeInteger(result) && -1 <= result && result <= this.length */
  lastIndexOf(searchString: string, position?: number): Effects<{}, number>;

  /** @spec ECMA-262 sec-string.prototype.localecompare */
  localeCompare(that: string): number;

  /**
   * When both bounds are safe integers with `0 <= start <= end <= this.length`,
   * neither clamps and the slice has exact length `end - start`.
   * @spec ECMA-262 sec-string.prototype.slice
   * @reviewed slice(start?: number, end?: number): string;
   * @requires safeInteger(start) && safeInteger(end) && 0 <= start && start <= end && end <= this.length
   * @ensures result.length === end - start
   */
  slice(start: number, end: number): Effects<{}, string>;
  slice(start?: number, end?: number): string;

  /** @spec ECMA-262 sec-string.prototype.substring */
  substring(start: number, end?: number): string;

  /** @spec ECMA-262 sec-string.prototype.tolowercase */
  toLowerCase(): string;

  /** @spec ECMA-262 sec-string.prototype.touppercase */
  toUpperCase(): string;

  /**
   * `TrimString` strips only leading/trailing whitespace code units.
   * @spec ECMA-262 sec-string.prototype.trim
   * @reviewed trim(): string;
   * @ensures result.length <= this.length
   */
  trim(): Effects<{}, string>;

  /** @spec ECMA-262 sec-string.prototype.includes */
  includes(searchString: string, position?: number): boolean;

  /** @spec ECMA-262 sec-string.prototype.startswith */
  startsWith(searchString: string, position?: number): boolean;

  /** @spec ECMA-262 sec-string.prototype.endswith */
  endsWith(searchString: string, endPosition?: number): boolean;

  /**
   * Any form other than NFC/NFD/NFKC/NFKD throws `RangeError`, an outcome.
   * @spec ECMA-262 sec-string.prototype.normalize
   */
  normalize(form?: string): string;

  /**
   * A negative or infinite count throws `RangeError`, an outcome.
   * @spec ECMA-262 sec-string.prototype.repeat
   */
  repeat(count: number): string;

  /**
   * String separator only (no `RegExp`, so no `[Symbol.split]` hook). Returns a
   * fresh dense array of strings.
   * @spec ECMA-262 sec-string.prototype.split
   * @reviewed split(separator: string | RegExp, limit?: number): string[];
   */
  split(separator: string, limit?: number): Effects<{}, Fresh<Dense<string[]>>>;

  /**
   * String pattern and string replacement only (no `RegExp`, no replacer).
   * @spec ECMA-262 sec-string.prototype.replace
   * @reviewed replace(searchValue: string | RegExp, replaceValue: string): string;
   */
  replace(searchValue: string, replaceValue: string): string;

  /**
   * String pattern and string replacement only.
   * @spec ECMA-262 sec-string.prototype.replaceall
   * @reviewed replaceAll(searchValue: string | RegExp, replaceValue: string): string;
   */
  replaceAll(searchValue: string, replaceValue: string): string;

  /**
   * Any position returns `number | undefined`; a safe integer `pos` inside
   * `[0, this.length)` returns a Unicode code point in `[0, 0x10FFFF]`, and a
   * code point past `0xFFFF` is a surrogate pair occupying two code units
   * (`result <= 0xFFFF + 0x100000 * (this.length - pos - 1)`).
   * @spec ECMA-262 sec-string.prototype.codepointat
   * @reviewed codePointAt(pos: number): number | undefined;
   */
  codePointAt(pos: number): number | undefined;
  /**
   * @requires safeInteger(pos) && 0 <= pos && pos < this.length
   * @ensures safeInteger(result) && 0 <= result && result <= 0x10ffff
   * @ensures result + 0x100000 * pos - 0x100000 * this.length <= 0xffff - 0x100000
   */
  codePointAt(pos: number): Effects<{}, number>;

  /**
   * @spec ECMA-262 sec-string.prototype.trimstart
   * @reviewed trimStart(): string;
   * @ensures result.length <= this.length
   */
  trimStart(): Effects<{}, string>;

  /**
   * @spec ECMA-262 sec-string.prototype.trimend
   * @reviewed trimEnd(): string;
   * @ensures result.length <= this.length
   */
  trimEnd(): Effects<{}, string>;

  /** @spec ECMA-262 sec-string.prototype.padstart */
  padStart(targetLength: number, padString?: string): string;

  /** @spec ECMA-262 sec-string.prototype.padend */
  padEnd(targetLength: number, padString?: string): string;

  /**
   * @spec ECMA-262 sec-string.prototype.at
   * @reviewed at(index: number): string | undefined;
   * @ensures result === undefined || 1 <= this.length
   */
  at(index: number): Effects<{}, string | undefined>;
  /**
   * @requires safeInteger(index) && 0 <= index
   * @ensures result === undefined || (1 <= this.length && index < this.length)
   */
  at(index: number): Effects<{}, string | undefined>;
  /**
   * @requires safeInteger(index) && index < 0
   * @ensures result === undefined || (1 <= this.length && 0 <= this.length + index)
   */
  at(index: number): Effects<{}, string | undefined>;
}

interface Number {
  /** @spec ECMA-262 sec-number.prototype.tostring */
  toString(radix?: number): string;

  /** @spec ECMA-262 sec-number.prototype.valueof */
  valueOf(): number;

  /** @spec ECMA-262 sec-number.prototype.tofixed */
  toFixed(fractionDigits?: number): string;

  /** @spec ECMA-262 sec-number.prototype.toexponential */
  toExponential(fractionDigits?: number): string;

  /** @spec ECMA-262 sec-number.prototype.toprecision */
  toPrecision(precision?: number): string;

  /**
   * `options` is omitted so calls cannot pass an `Intl` object with getters.
   * @spec ECMA-262 sec-number.prototype.tolocalestring
   * @reviewed toLocaleString(locales?: string | string[], options?: Intl.NumberFormatOptions): string;
   */
  toLocaleString(locales?: Locales): string;
}

interface BigInt {
  /** @spec ECMA-262 sec-bigint.prototype.tostring */
  toString(radix?: number): string;

  /** @spec ECMA-262 sec-bigint.prototype.valueof */
  valueOf(): bigint;

  /**
   * `options` is omitted so calls cannot pass an `Intl` object with getters.
   * @spec ECMA-262 sec-bigint.prototype.tolocalestring
   * @reviewed toLocaleString(locales?: Intl.LocalesArgument, options?: BigIntToLocaleStringOptions): string;
   */
  toLocaleString(locales?: Locales): string;
}

interface Boolean {
  /** @spec ECMA-262 sec-boolean.prototype.valueof */
  valueOf(): boolean;

  /**
   * TypeScript reads `toString` from `Object`; `Boolean.prototype` owns it.
   * @spec ECMA-262 sec-boolean.prototype.tostring
   * @from Object
   */
  toString(): string;
}
