export function writeAfterPop(xs: number[]): number[] {
  const last: number | undefined = xs[xs.length - 1];
  if (last !== undefined) {
    xs.pop();
    xs[xs.length - 1] = last + 1;
  }
  return xs;
}
