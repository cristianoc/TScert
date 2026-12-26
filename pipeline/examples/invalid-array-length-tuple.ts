export function truncateTuple(xs: [number, number]): [number, number] {
  const n = xs.length;
  if (n === 2) {
    xs.length = 0;
  }
  return xs;
}
