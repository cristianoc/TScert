// Declarative contracts for standard global namespace members
// (SOURCE-CONTRACTS.md, "Library globals").
//
// Checked verbatim against TypeScript's `lib.es*.d.ts` via `@reviewed`,
// typechecked by `tools/tsconfig.json` against `tools/resolvable.d.ts`, and
// enforced against live Node execution by `tests/native-contracts.mts`.
export {};

declare namespace Number {
  /**
   * Tests of a number that convert nothing: `false` for any non-number value,
   * running no client code and writing nothing.
   * @spec ECMA-262 sec-number.isfinite
   * @reviewed isFinite(number: unknown): boolean;
   */
  function isFinite(number: unknown): Effects<{}, boolean>;

  /**
   * @spec ECMA-262 sec-number.isinteger
   * @reviewed isInteger(number: unknown): boolean;
   */
  function isInteger(number: unknown): Effects<{}, boolean>;

  /**
   * Answers `true` exactly of a safe integer (`|n| <= 2^53 - 1`, both zeros
   * included), so on any non-`false` return `number` is a safe integer.
   * @spec ECMA-262 sec-number.issafeinteger
   * @reviewed isSafeInteger(number: unknown): boolean;
   * @ensures result === false || safeInteger(number)
   */
  function isSafeInteger(number: unknown): Effects<{}, boolean>;

  /**
   * @spec ECMA-262 sec-number.isnan
   * @reviewed isNaN(number: unknown): boolean;
   */
  function isNaN(number: unknown): Effects<{}, boolean>;

  /**
   * Non-writable, non-configurable data property holding `+Infinity`.
   * @spec ECMA-262 sec-number.positive_infinity
   * @reviewed readonly POSITIVE_INFINITY: number;
   */
  const POSITIVE_INFINITY: number;
}
