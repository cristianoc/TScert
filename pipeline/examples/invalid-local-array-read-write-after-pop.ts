export function badLocalWriteAfterPop(flag: boolean): number[] {
  const xs: number[] = [];
  if (flag) {
    xs.push(10);
  }
  const last: number | undefined = xs[xs.length - 1];
  if (last !== undefined) {
    xs.pop();
    xs[xs.length - 1] = last + 1;
  }
  return xs;
}
