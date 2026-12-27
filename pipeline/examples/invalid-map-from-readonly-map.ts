// `new Map` of a `ReadonlyMap` at the empty effect: any object with the readers
// meets `ReadonlyMap`, and `new Map` runs its iterator and reads its entries,
// which may mutate other spines; only host `Map` inputs meet the empty-effect
// `NativeMapView` form.
export function copy(
  names: ReadonlyMap<string, number>,
): Effects<{}, Map<string, number>> {
  return new Map(names);
}
