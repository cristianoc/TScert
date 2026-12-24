export function badQueuePop(start: string, flag: boolean): string[] {
  const queue: string[] = [start];
  for (let head: number = 0; head < queue.length; head += 1) {
    if (flag) {
      queue.pop();
    }
    const current: string = queue[head];
    queue.push(current);
  }
  return queue;
}
