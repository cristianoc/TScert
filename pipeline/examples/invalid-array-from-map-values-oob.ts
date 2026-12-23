// Off-by-one loop (`i <= xs.length`): `xs[i]` may be `undefined`, so allocating
// `{ key, count: ... }` as `Entry` is unsound (`key` becomes `undefined`).
export type Entry = { readonly key: string; readonly count: number };

export function collectValuesOob(xs: readonly string[]): Entry[] {
  const map = new Map<string, Entry>();
  for (let i = 0; i <= xs.length; i++) {
    const key = xs[i];
    const existing = map.get(key);
    map.set(key, {
      key,
      count: existing === undefined ? 1 : existing.count + 1,
    });
  }
  return Array.from(map.values());
}
