// An ambient `declare const` typed as a function with `@requires`: calling it
// outside its precondition is refused. Under Node, with `at = (xs, i) => xs[i]`,
// `f()` returns `undefined` at `string`.
/** @requires safeInteger(i) && 0 <= i && i < xs.length */
declare const at: (xs: string[], i: number) => string;

export function f(): string {
  return at([], 0);
}
