// Contravariant `@requires` reached through a type alias on an ambient
// declaration acts as an unverified callee guarantee and is refused.
/** @requires safeInteger(i) && 0 <= i && i < xs.length */
type SafeCb = (xs: string[], i: number) => string;

declare function each(xs: string[], cb: SafeCb): void;

export function f(xs: string[]): void {
  each(xs, (ys, i) => ys[i]);
}
