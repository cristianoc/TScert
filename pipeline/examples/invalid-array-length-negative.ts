export function truncateNegative(xs: number[]): number[] {
  xs.length = -1;
  return xs;
}
