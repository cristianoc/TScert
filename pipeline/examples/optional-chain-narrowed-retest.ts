// Re-testing a binding that an earlier tag-dispatch already narrowed
// (`next?.k === "name"` followed by `next?.k === "op"` in `||`) keeps the
// narrowed slot type across the second tag dispatch instead of widening back
// to the un-narrowed expression claim.
type Tok =
  | { k: "name"; v: string }
  | { k: "op"; v: string }
  | { k: "num"; v: number };

export function isForallHeader(ts: readonly Tok[], at: number): string {
  const first = ts[at];
  const next = ts[at + 1];
  if (
    first &&
    first.k === "name" &&
    ((next?.k === "name" && next.v === "in") ||
      (next?.k === "op" && next.v === "<"))
  ) {
    return first.v;
  }
  return "";
}
