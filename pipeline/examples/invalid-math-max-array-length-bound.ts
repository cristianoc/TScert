export function sumMaxLen(
  a: readonly number[],
  b: readonly number[],
): number {
  const limit: number = Math.max(a.length, b.length);
  let total: number = 0;
  for (let i: number = 0; i < limit; i += 1) {
    total += a[i];
  }
  return total;
}
