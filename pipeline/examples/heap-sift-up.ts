export function pushHeap(items: number[], value: number): void {
  items.push(value);
  let i: number = items.length - 1;
  while (i > 0) {
    const parent: number = Math.floor((i - 1) / 2);
    const parentVal: number = items[parent];
    if (parentVal <= value) {
      break;
    }
    items[i] = parentVal;
    i = parent;
  }
  items[i] = value;
}
