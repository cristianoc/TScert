// `visit` writes nothing its caller can see: the loop steps a fresh array
// iterator (`freshObject` + `receiverFields`) no other code holds. Its
// inferred closed effect is `{}`, so `label` keeps the narrowing of `o.name`
// across the call (matching the stated-effect and index-loop controls in
// `for-of-inferred-effect-controls`).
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
