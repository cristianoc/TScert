export function lookupIn(
  map: { readonly [key: string]: number },
  key: string,
): number | undefined {
  if (key in map) {
    return map[key];
  }
  return undefined;
}
