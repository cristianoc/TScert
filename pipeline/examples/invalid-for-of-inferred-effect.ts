// Negative control for for-of-inferred-effect-refused (MUST stay rejected):
// the loop's body writes an element, which may be the record the caller
// narrowed. `label(o, [o])` returns `null` at `string` under Node.
function clear(xs: readonly { name: string | null }[]): void {
  for (const x of xs) {
    x.name = null;
  }
}

export function label(
  o: { name: string | null },
  xs: readonly { name: string | null }[],
): string {
  if (o.name === null) return "";
  clear(xs);
  return o.name;
}
