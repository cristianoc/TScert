export function bumpLast(flag: boolean): number[] {
  const xs: number[] = [];
  if (flag) {
    xs.push(1);
  }
  const last: number | undefined = xs[xs.length - 1];
  if (last !== undefined) {
    xs[xs.length - 1] = last + 1;
  }
  return xs;
}
