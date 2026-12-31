/** @ensures result.length === 1 */
export const one = (): string[] => ["a"];

/** @ensures result.length === 1 */
export const badOne = (): string[] => [];

/** @invariant this.items.length > 0 */
export type NonEmpty = { items: string[] };

export const makeNonEmpty = (x: string): NonEmpty => ({ items: [x] });

export const headNonEmpty = (x: NonEmpty): string => x.items[0]!;
