// `ReadonlyMap<K, V>.values()` returns an ordinary `IterableIterator<V>`, not a
// marked `NativeIterator<V>`, because a structural `ReadonlyMap` may supply a
// custom iterator running arbitrary client code or yielding unsound values.
export function collectReadonlyValues(
  m: ReadonlyMap<string, number>,
): number[] {
  return Array.from(m.values());
}
