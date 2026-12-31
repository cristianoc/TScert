// An ambient `declare function` stating `@ensures`: its body is unchecked, so
// the unverified postcondition is refused (same trust boundary as `Effects`
// on external declarations).
/** @ensures result.length === xs.length */
declare function copy(xs: string[]): string[];

export function f(xs: string[]): string[] {
  return copy(xs);
}
