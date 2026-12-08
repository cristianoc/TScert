// A frame and a fresh result, `Effects<P, Fresh<T>>`: `copy` changes no
// location and returns the array `slice` allocates.
export function copy(xs: readonly number[]): Effects<{}, Fresh<number[]>> {
  return xs.slice();
}
