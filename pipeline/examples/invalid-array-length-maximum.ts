export function truncatePastMaximum(xs: number[]): number[] {
  xs.length = 4294967296;
  return xs;
}
