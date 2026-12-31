// An overloaded ambient `declare function` stating `@requires`: refused rather
// than silently dropping the precondition.
/** @requires safeInteger(i) && 0 <= i && i < xs.length */
declare function at(xs: string[], i: number): string;
declare function at(xs: number[], i: number): number;

export function f(xs: string[]): string {
  return at(xs, 0);
}
