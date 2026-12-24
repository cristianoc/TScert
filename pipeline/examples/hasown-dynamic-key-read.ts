export function lookupOwn(
  map: { readonly [key: string]: number },
  key: string,
): number | undefined {
  if (Object.hasOwn(map, key)) {
    return map[key];
  }
  return undefined;
}
