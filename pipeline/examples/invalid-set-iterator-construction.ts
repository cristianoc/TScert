// `new Set` of a structural iterator (`ReadonlyMap.keys()`) at the empty effect:
// a structural `ReadonlyMap`'s `keys()` iterator may run arbitrary client code,
// so `new Set` admits it only at top effect (`any`), not `{}`.
export function keysOf(m: ReadonlyMap<string, number>): Effects<{}, number> {
  return new Set(m.keys()).size;
}
