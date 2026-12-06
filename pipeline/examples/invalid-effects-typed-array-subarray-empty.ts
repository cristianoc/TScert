// Negative: writing through `a.subarray(0, 1)` mutates the caller's backing
// `ArrayBuffer` and violates `Effects<{}, void>`.

/**
 * @requires 0 < a.length
 */
export function mutateSubarray(a: Int32Array): Effects<{}, void> {
  const s = a.subarray(0, 1);
  s[0] = 1;
}
