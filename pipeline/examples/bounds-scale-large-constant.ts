// Multiplication by large safe-integer constants (>= 2^32, and 2^32 - 1),
// exercising `Scale` without evaluating `2 ^ k` when `byPower = 0`, along with
// exponentiation and shift counts >= 2^32.

export function mul2Pow32(): number {
  return 4294967296 * 1;
}

export function mul2Pow32Minus1(): number {
  return 4294967295 * 1;
}

/** @requires safeInteger(x) && -1 <= x && x <= 1 */
export function mulSafeMax(x: number): number {
  return x * 9007199254740991 + 4294967296 * x;
}

export function mul2Pow50(): number {
  return 1125899906842624 * 2;
}

/** @requires safeInteger(k) && k === 1 && 0 < xs.length */
export function mulLargeIndex(xs: number[], k: number): number {
  return xs[4294967296 * k - 4294967296]!;
}

export function powAndHugeShift(x: number): number {
  return (
    2 ** 50 +
    2 ** 100 +
    (x << 4294967296) +
    (x >> 4294967296) +
    (x >>> 4294967296)
  );
}

export function bigintLargeExp(): bigint {
  return 2n ** 4294967296n;
}
