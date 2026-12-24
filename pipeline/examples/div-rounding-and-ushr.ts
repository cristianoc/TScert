export function thirdIndex(xs: readonly number[], i: number): number {
  if (Number.isSafeInteger(i) && i >= 0 && i < xs.length) {
    const k: number = Math.floor(i / 3);
    return xs[k];
  }
  return 0;
}

export function ceilHalfIndex(xs: readonly number[]): number {
  if (xs.length >= 2) {
    const k: number = Math.ceil(xs.length / 2);
    return xs[k - 1];
  }
  return 0;
}

export function truncQuarterIndex(xs: readonly number[], i: number): number {
  if (Number.isSafeInteger(i) && i >= 0 && i < xs.length) {
    const k: number = Math.trunc(i / 4);
    return xs[k];
  }
  return 0;
}

export function dynamicDivIndex(xs: readonly number[], i: number, stride: number): number {
  if (
    Number.isSafeInteger(i) &&
    Number.isSafeInteger(stride) &&
    i >= 0 &&
    i < xs.length &&
    stride >= 1
  ) {
    const row: number = Math.floor(i / stride);
    return xs[row];
  }
  return 0;
}

export function ushrMidpoint(xs: readonly number[], target: number): number {
  if (xs.length >= 1073741824) {
    return -1;
  }
  let lo: number = 0;
  let hi: number = xs.length;
  while (lo < hi) {
    const mid: number = (lo + hi) >>> 1;
    const val: number = xs[mid];
    if (val < target) {
      lo = mid + 1;
    } else {
      hi = mid;
    }
  }
  return lo;
}
