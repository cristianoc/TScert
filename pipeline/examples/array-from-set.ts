export function uniqueItems(xs: readonly string[]): string[] {
  const seen = new Set<string>();
  for (let i = 0; i < xs.length; i++) {
    seen.add(xs[i]);
  }
  return Array.from(seen);
}
