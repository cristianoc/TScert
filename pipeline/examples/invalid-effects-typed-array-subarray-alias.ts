// Negative: `b = a.subarray(0, 4)` shares `a`'s backing `ArrayBuffer`.
// Calling `mutateView(a)` with `Effects<{ "a[*]": "grow" }, void>` overwrites
// `b[0]` with 99, so indexing `strs[b[0]]` is out of bounds and throws at runtime.

function mutateView(a: Int32Array): Effects<{ "a[*]": "grow" }, void> {
  if (a.length > 0) a[0] = 99;
}

/**
 * @requires 4 <= a.length && 1 <= strs.length
 */
export function subarrayAliasUnsafe(a: Int32Array, strs: string[]): number {
  const b = a.subarray(0, 4);
  b[0] = 0;
  mutateView(a);
  const idx = b[0]!;
  return strs[idx]!.length;
}
