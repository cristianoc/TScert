export function overwriteLast(xs: number[]): void {
  const last: number | undefined = xs.at(-1);
  if (last !== undefined) {
    xs[xs.length - 1] = last;
  }
}
