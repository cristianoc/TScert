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
