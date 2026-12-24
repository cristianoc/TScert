export function siftUpUnchecked(items: number[], start: number): void {
  let i: number = start;
  while (i > 0) {
    const parent: number = Math.floor((i - 1) / 2);
    const parentVal: number = items[parent];
    const curVal: number = items[i];
    if (parentVal <= curVal) {
      break;
    }
    items[i] = parentVal;
    items[parent] = curVal;
    i = parent;
  }
}
