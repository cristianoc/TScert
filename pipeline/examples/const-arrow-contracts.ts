/** @ensures result.length === 1 */
export const one = (): string[] => ["a"];

/** @ensures result.length === 2 */
const pair = function (a: string, b: string): string[] {
  return [a, b];
};

/** @invariant this.items.length > 0 */
export type NonEmpty = { items: string[] };

export const makeNonEmpty = (x: string): NonEmpty => ({ items: [x] });

export const headNonEmpty = (x: NonEmpty): string => x.items[0]!;

/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < xs.length */
export const eachIndex = <E extends AtMost<{ "xs[*]": "keep"; else: "any" }>>(
  xs: number[],
  cb: (i: number) => Effects<E, void>,
): void => {
  for (let i = 0; i < xs.length; i++) cb(i);
};

export const useConstArrowContracts = (xs: number[]): string => {
  const seen: number[] = [];
  eachIndex<{ "seen[*]": "extend" }>(xs, (i) => {
    seen.push(xs[i]!);
  });
  return (
    one()[0]! +
    pair("x", "y")[1]! +
    makeNonEmpty("z").items[0]! +
    headNonEmpty(makeNonEmpty("w"))
  );
};
