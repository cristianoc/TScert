// `Modifies` at an array's element type: no signature's result.
export function f(xs: Effects<{}, number>[]): number {
  return xs.length;
}
