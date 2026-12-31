// An ambient `declare function` stating `@callbackRequires`: its body is
// unchecked, so the unverified callback guarantee is refused.
/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < xs.length */
declare function each(xs: string[], cb: (i: number) => void): void;

export function f(xs: string[]): void {
  each(xs, () => {});
}
