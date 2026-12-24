export function badMidpoint(xs: readonly number[], target: number): number {
  let lo: number = 0;
  let hi: number = xs.length;
  let last: number = 0;
  while (lo <= hi) {
    const mid: number = Math.floor((lo + hi) / 2);
    const val: number = xs[mid];
    last = val;
    if (val < target) {
      lo = mid + 1;
    } else {
      hi = mid - 1;
    }
  }
  return last;
}
