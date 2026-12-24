export function firstKey(entries: Map<string, number>): string | undefined {
  const oldest: string | undefined = entries.keys().next().value;
  return oldest;
}
