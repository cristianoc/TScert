export function tailFirst(xs: readonly number[]): number | undefined {
  if (xs.length === 0) {
    return undefined;
  }
  const tail: number[] = xs.slice(1);
  const first: number = tail[0];
  return first;
}
