/** @invariant this.items.length > 0 */
export type NonEmpty = { items: string[] };

export const empty = (): NonEmpty => ({ items: [] });
