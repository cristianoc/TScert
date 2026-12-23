export type Entry = { readonly key: string; readonly count: number };

export function appendTag(xs: readonly string[], tag: number): string[] {
  const upper: string[] = xs.map((x: string): string => x.toUpperCase());
  return upper.concat(String(tag));
}

export function concatArrays(
  xs: readonly Entry[],
  ys: readonly Entry[],
): Entry[] {
  return xs.concat(ys);
}

export function concatMixed(
  xs: readonly string[],
  tag: string,
  extra: readonly string[],
): string[] {
  return xs.concat(tag, extra);
}
