export function expandQueue(
  start: string,
  neighbors: ReadonlyMap<string, readonly string[]>,
): string[] {
  const queue: string[] = [start];
  const seen: Set<string> = new Set<string>([start]);
  for (let head: number = 0; head < queue.length; head += 1) {
    const current: string = queue[head];
    const nextList: readonly string[] | undefined = neighbors.get(current);
    if (nextList !== undefined) {
      for (const next of nextList) {
        if (!seen.has(next)) {
          seen.add(next);
          queue.push(next);
        }
      }
    }
  }
  return queue;
}
