export function dotPrefix(
  a: readonly number[],
  b: readonly number[],
): number {
  const limit: number = Math.min(a.length, b.length);
  let total: number = 0;
  for (let i: number = 0; i < limit; i += 1) {
    const va: number = a[i];
    const vb: number = b[i];
    total += va * vb;
  }
  return total;
}
