// An array assignment pattern over an iterable of the program whose target
// throws before a step: JavaScript then closes the iterator, a call of its
// `return`, which here writes a string into the caller's cell. The pattern
// reads an array's elements alone, so a source of no array contract is
// refused where JavaScript takes its iterator, before the target runs.
function thrower(): never {
  throw new Error("target");
}
function quiet(cell: { v: number | string }): void {
  const iterable = {
    [Symbol.iterator]: () => ({
      next: (): IteratorResult<number> => ({ done: true, value: undefined }),
      return: (): IteratorResult<number> => {
        cell.v = "changed";
        return { done: true, value: undefined };
      },
    }),
  };
  const slot: { xs: number[] } = { xs: [] };
  try {
    [...(thrower(), slot).xs] = iterable;
  } catch {
    return;
  }
}
// Called with `{ v: 1 }`, returns "changed" under Node.
export function kept(cell: { v: number | string }): number {
  if (typeof cell.v !== "number") return 0;
  quiet(cell);
  return cell.v;
}
