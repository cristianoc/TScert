export function groupRuns(xs: readonly string[]): string[][] {
  const groups: string[][] = [];
  let current: string[] = [];
  const flushAndStart = (item: string): void => {
    if (current.length > 0) {
      groups.push(current);
    }
    current = [item];
  };
  for (const x of xs) {
    flushAndStart(x);
  }
  if (current.length > 0) {
    groups.push(current);
  }
  return groups;
}
