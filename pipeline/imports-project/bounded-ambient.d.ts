// An external declaration file declaring a function with a precondition
// (`@requires`) and one stating a postcondition (`@ensures`): preconditions
// are enforced at callers, while unverified postconditions on external
// declarations are refused (the same trust boundary as ambient declarations).
declare module "@fixture/bounded-ambient" {
  /** @requires safeInteger(i) && 0 <= i && i < xs.length */
  export function at(xs: string[], i: number): string;
  /** @ensures result.length === xs.length */
  export function copy(xs: string[]): string[];
  export function each(
    xs: string[],
    /** @requires safeInteger(i) && 0 <= i && i < xs.length */
    cb: (xs: string[], i: number) => string,
  ): void;
}
