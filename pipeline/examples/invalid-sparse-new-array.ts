export function allocEmpty(capacity: number): number[] {
  if (capacity < 1 || !Number.isInteger(capacity)) {
    throw new RangeError("capacity must be a positive integer");
  }
  return new Array<number>(capacity);
}
