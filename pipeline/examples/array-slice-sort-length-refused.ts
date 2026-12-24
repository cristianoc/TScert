export function minViaSort(xs: readonly number[]): number | undefined {
  if (xs.length === 0) {
    return undefined;
  }
  const sorted: number[] = xs.slice();
  sorted.sort((a: number, b: number): number => a - b);
  const first: number = sorted[0];
  return first;
}
