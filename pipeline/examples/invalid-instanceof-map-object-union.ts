// Negative control for `factRefine`: `{ readonly a: number }` is an open
// object type, NOT disjoint from `Map` (a `Map<string, string>` with own
// property `a: 1` inhabits `{ readonly a: number }` and passes
// `instanceof Map`, returning a string from `get` at `number | undefined`).
export function badMapObjectUnion(
  x: { readonly a: number } | ReadonlyMap<string, number>,
  key: string,
): number | undefined {
  if (x instanceof Map) {
    return x.get(key);
  }
  return undefined;
}
