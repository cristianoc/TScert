// Negative control (unsafe under Node: `typeof shadowPush([1, 2]).push === "function"`):
// even when no `Array.prototype` method is called in the file, an array's
// excluded prototype keys stay intact and `Array.prototype.push` cannot be cast to `number`.
export function shadowPush(xs: number[]): { push: number } {
  return xs as unknown as { push: number };
}
