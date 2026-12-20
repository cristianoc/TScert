// Cross-unit linking across distinct demanded Array.prototype method subsets:
// - `len` and `greet` use no arrays;
// - `mk` allocates an array with 0 demanded ArrayProto methods (`.proto "ArrayProto" []`);
// - `appendOne` calls `mk` and demands `push`;
// - `doubled` calls `mk` and demands `map`;
// - `asIterable` calls `mk` and demands `[Symbol.iterator]` via `Iterable<number>`;
// - `pickMethod` reads a computed key (`arr[k]`) so `openRead` keeps emitted ArrayProto fields.
function len(x: string): number {
  return x.length;
}

export function greet(name: string): number {
  return len("hello, " + name);
}

export function mk(x: number): number[] {
  return [x];
}

export function appendOne(x: number): number[] {
  const xs = mk(x);
  xs.push(1);
  return xs;
}

export function doubled(x: number): number[] {
  const xs = mk(x);
  return xs.map((n: number): number => n * 2);
}

export function asIterable(x: number): Iterable<number> {
  return mk(x);
}

export function pickMethod(x: number, k: "push"): unknown {
  const xs = mk(x);
  return xs[k];
}
