// `@requires` on an ambient class method declaration is refused rather than
// silently erased.
declare class Vec {
  /** @requires safeInteger(i) && 0 <= i && i < xs.length */
  at(xs: string[], i: number): string;
}

export function f(v: Vec): string {
  return v.at([], 0);
}
