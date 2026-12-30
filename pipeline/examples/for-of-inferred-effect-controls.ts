// The two neighbours of for-of-inferred-effect-refused that verify: the
// `for...of` loop at a stated empty effect, and an index loop, whose empty
// effect is inferred.
function visitStated(xs: readonly number[]): Effects<{}, void> {
  for (const x of xs) {
  }
}

function visitIndexed(xs: readonly number[]): void {
  for (let i = 0; i < xs.length; i++) {}
}

export function labelStated(
  o: { name: string | null },
  xs: readonly number[],
): string {
  if (o.name === null) return "";
  visitStated(xs);
  return o.name;
}

export function labelIndexed(
  o: { name: string | null },
  xs: readonly number[],
): string {
  if (o.name === null) return "";
  visitIndexed(xs);
  return o.name;
}
