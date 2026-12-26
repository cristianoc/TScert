// Negative control for array-length-truncation (MUST stay rejected):
// Extending `.length` past current length creates sparse holes (`undefined` in `number[]`).
export function growArrayUnsafely(): number[] {
  const buf: number[] = [1, 2];
  buf.length = 10;
  return buf;
}
