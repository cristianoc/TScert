// `visit` writes nothing its caller can see: the loop steps an array iterator
// no other code holds. Its inferred effect is `{ values: any }`, so `label`
// loses the narrowing of `o.name` at the call. The same loop at the stated
// effect `{}`, or over an index, verifies (for-of-inferred-effect-controls).
function visit(xs: readonly number[]): void {
  for (const x of xs) {
  }
}

export function label(
  o: { name: string | null },
  xs: readonly number[],
): string {
  if (o.name === null) return "";
  visit(xs);
  return o.name;
}
