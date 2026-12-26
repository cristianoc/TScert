// Clearing / truncating a mutable `T[]` via `buf.length = 0` (or `0 <= k <= buf.length`).
// Shrinking a mutable array never creates holes and preserves `T` on all remaining elements.
export function flushChunks(bytes: readonly number[]): number[] {
  const out: number[] = [];
  const buf: number[] = [];
  for (const b of bytes) {
    buf.push(b);
    if (buf.length === 4) {
      out.push(buf.length);
      for (const x of buf) {
        out.push(x);
      }
      buf.length = 0;
    }
  }
  return out;
}

/** @requires safeInteger(k) && 0 <= k && k <= xs.length */
export function truncateDynamic(xs: number[], k: number): number[] {
  xs.length = k;
  return xs;
}

export function keepSameLength(xs: number[]): number[] {
  const n = xs.length;
  xs.length = n;
  return xs;
}

export function keepTupleLength(xs: [number, number]): [number, number] {
  const n = xs.length;
  if (n === 2) {
    xs.length = n;
  }
  return xs;
}

export function capturedTruncation(xs: number[], k: number): number[] {
  const truncate = (n: number): number[] => {
    if (Number.isSafeInteger(n) && 0 <= n && n <= xs.length) {
      xs.length = n;
    }
    return xs;
  };
  return truncate(k);
}

/** @requires xs.length === 4294967295 */
export function keepMaximumLength(xs: number[]): number[] {
  xs.length = 4294967295;
  return xs;
}

export function ordinaryLengthField(o: { length: number }): number {
  o.length = 0;
  return o.length;
}

export function truncateUnionArray(
  xs: number[] | string[],
  k: number,
): number[] | string[] {
  if (Number.isSafeInteger(k) && 0 <= k && k <= xs.length) {
    xs.length = k;
  }
  return xs;
}

/** @requires safeInteger(k) && 1 <= k && k <= xs.length */
export function truncateThenReadLast(xs: number[], k: number): number {
  xs.length = k;
  return xs[k - 1];
}

export function truncatePreservesSeparateArray(src: readonly number[]): number {
  if (src.length === 0) return 0;
  const local: number[] = [1, 2];
  local.length = 0;
  return src[0] + local.length;
}

export function confinedRecordLength(): number {
  const rec = { length: 3 };
  rec.length = 0;
  return rec.length;
}
