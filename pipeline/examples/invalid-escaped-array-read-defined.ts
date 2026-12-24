export function badEscapedArrayReadDefined(
  leak: (a: number[]) => void,
): number[] {
  const xs: number[] = [];
  leak(xs);
  const last: number | undefined = xs[xs.length - 1];
  if (last !== undefined) {
    xs[xs.length - 1] = last + 1;
  }
  return xs;
}
