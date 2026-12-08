// A frame inside `Fresh`: the one order is `Effects<P, Fresh<T>>`.
export function copy(xs: readonly number[]): Fresh<Effects<{}, number[]>> {
  return xs.slice();
}
