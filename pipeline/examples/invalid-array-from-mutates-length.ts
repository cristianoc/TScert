// Mutating an aliased `{ length }` record inside `Array.from`'s callback
// changes `spec.length` AFTER `Array.from` captured the initial length `1`,
// so `arr.length` is `1` while `spec.length` is `5` and `arr[4]` reads
// `undefined` at type `number` under Node.
export function mutatedLengthRecord(): number {
  const spec = { length: 1 };
  const arr: number[] = Array.from(spec, (): number => {
    spec.length = 5;
    return 7;
  });
  return arr[spec.length - 1];
}
