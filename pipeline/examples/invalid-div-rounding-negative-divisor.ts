export function badDivisor(xs: readonly number[], i: number, d: number): number {
  if (Number.isSafeInteger(i) && Number.isSafeInteger(d) && i >= 0 && i < xs.length) {
    const k: number = Math.floor(i / d);
    return xs[k];
  }
  return 0;
}
