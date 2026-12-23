export type Entry = { readonly key: string; readonly count: number };
type MutableEntry = { readonly key: string; count: number };

export function snapshotValues(xs: readonly string[]): Entry[] {
  const map = new Map<string, MutableEntry>();
  for (let i = 0; i < xs.length; i++) {
    const key = xs[i];
    const existing = map.get(key);
    if (existing === undefined) {
      map.set(key, { key, count: 1 });
    } else {
      existing.count = existing.count + 1;
    }
  }
  return Array.from(
    map.values(),
    (e: MutableEntry): Entry => ({ key: e.key, count: e.count }),
  );
}

export function snapshotValuesExplicit(xs: readonly string[]): Entry[] {
  const map = new Map<string, MutableEntry>();
  for (let i = 0; i < xs.length; i++) {
    const key = xs[i];
    const existing = map.get(key);
    if (existing === undefined) {
      map.set(key, { key, count: 1 });
    } else {
      existing.count = existing.count + 1;
    }
  }
  return Array.from<MutableEntry, Entry>(
    map.values(),
    (e: MutableEntry): Entry => ({ key: e.key, count: e.count }),
  );
}

export function mapSet(seen: Set<string>): number[] {
  return Array.from(seen, (s: string): number => s.length);
}

export function mapArray(xs: readonly string[]): number[] {
  return Array.from(xs, (s: string, i: number): number => s.length + i);
}

export function guardedFirstUse(xs: readonly string[], i: number): string {
  const key = xs[i];
  return key !== undefined ? key : "";
}
