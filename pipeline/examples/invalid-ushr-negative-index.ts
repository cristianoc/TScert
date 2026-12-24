export function badUshr(xs: readonly number[], x: number): number {
  if (Number.isSafeInteger(x) && x < xs.length) {
    const k: number = x >>> 1;
    return xs[k];
  }
  return 0;
}
