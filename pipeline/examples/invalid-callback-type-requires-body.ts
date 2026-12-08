// A callback body reading past what its callback type's `@requires` bounds
// (`ys[i + 1]!` when only `i < ys.length`) returns `undefined` at `number`.
/** @requires safeInteger(i) && 0 <= i && i < xs.length */
type IndexedVisitor = (xs: number[], i: number) => Effects<{}, number>;

function first(xs: number[], cb: IndexedVisitor): Effects<{}, number> {
  if (xs.length > 0) return cb(xs, 0);
  return 0;
}

export function broken(xs: number[]): number {
  return first(xs, (ys, i) => ys[i + 1]!);
}
