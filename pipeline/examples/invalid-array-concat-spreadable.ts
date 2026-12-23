// Non-array objects may carry `[Symbol.isConcatSpreadable]: true` (spreading
// arbitrary properties into the result, breaking the element type) or a getter
// for `Symbol.isConcatSpreadable` (running arbitrary client code).
export type Entry = { readonly key: string };

export function appendEntry(xs: readonly Entry[], item: Entry): Entry[] {
  return xs.concat(item);
}
