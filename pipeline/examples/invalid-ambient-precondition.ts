// An ambient `declare function` with `@requires`: calling it outside its
// precondition (`at([], 0)`) is refused (issue #472). Under Node, with
// `at = (xs, i) => xs[i]`, `f()` returns `undefined` at `string`.
/** @requires safeInteger(i) && 0 <= i && i < xs.length */
declare function at(xs: string[], i: number): string;

export function f(): string {
  return at([], 0);
}
