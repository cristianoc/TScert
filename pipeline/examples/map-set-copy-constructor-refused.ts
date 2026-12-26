// Cloning a ReadonlyMap or ReadonlySet through the ES2015 Map / Set copy-constructor.
// Both constructors iterate the input's typed entries/values and allocate a fresh mutable
// collection without aliasing the input backing store.
export function cloneReadonlyMap(
  src: ReadonlyMap<string, number>,
): Map<string, number> {
  return new Map<string, number>(src);
}

export function cloneReadonlySet(src: ReadonlySet<string>): Set<string> {
  return new Set<string>(src);
}
