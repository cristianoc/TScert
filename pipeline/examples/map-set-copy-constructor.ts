// Cloning a ReadonlyMap, ReadonlySet, general Iterable, optional/nullable
// fallback, or collection iterator through the ES2015 Map / Set constructors.
// Both constructors consume `SyncIterable` at top effect (`any`) and allocate
// a fresh mutable collection without aliasing the input backing store.
export function cloneReadonlyMap(
  src: ReadonlyMap<string, number>,
): Map<string, number> {
  return new Map<string, number>(src);
}

export function cloneReadonlySet(src: ReadonlySet<string>): Set<string> {
  return new Set<string>(src);
}

export function cloneReadonlyMapInferred(
  src: ReadonlyMap<string, number>,
): Map<string, number> {
  return new Map(src);
}

export function cloneReadonlySetInferred(
  src: ReadonlySet<string>,
): Set<string> {
  return new Set(src);
}

export function fromIterableSet(values: Iterable<string>): Set<string> {
  return new Set(values);
}

export function fromIterableMap(
  entries: Iterable<readonly [string, number]>,
): Map<string, number> {
  return new Map(entries);
}

export function cloneOptionalReadonlySet(scope: {
  aliases?: ReadonlySet<string>;
}): Set<string> {
  return new Set<string>(scope.aliases ?? []);
}

export function cloneNullableReadonlyMap(
  src: ReadonlyMap<string, number> | null,
): Map<string, number> {
  return new Map<string, number>(src);
}

export function uniqueKeysCount(m: Map<string, number>): number {
  return new Set(m.keys()).size;
}
