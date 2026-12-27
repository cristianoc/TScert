// `new Set` of a `ReadonlySet` at the empty effect: any object with the readers
// meets `ReadonlySet`, and `new Set` runs its iterator, which may mutate other
// spines; only host `Set` inputs meet the empty-effect `NativeSetView` form.
export function copy(names: ReadonlySet<string>): Effects<{}, Set<string>> {
  return new Set(names);
}
