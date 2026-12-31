/** @invariant this.items.length > 0 */
export type NonEmpty = { items: string[] };

export const drain = (x: NonEmpty): void => {
  x.items.pop();
};
