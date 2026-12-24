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

export function bumpAt(flag: boolean, i: number): number[] {
  const xs: number[] = [];
  if (flag) {
    xs.push(10, 20);
  }
  const v: number | undefined = xs[i];
  if (v !== undefined) {
    xs[i] = v + 1;
  }
  return xs;
}
