// Contravariant `@requires` on a callback parameter of an ambient declaration
// acts as an unverified callee guarantee about unchecked external code and is
// refused.
declare function each(
  xs: string[],
  /** @requires safeInteger(i) && 0 <= i && i < xs.length */
  cb: (xs: string[], i: number) => string,
): void;

export function f(xs: string[]): void {
  each(xs, (ys, i) => ys[i]);
}
