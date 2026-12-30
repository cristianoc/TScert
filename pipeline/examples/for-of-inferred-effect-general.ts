// General closed-footprint inference via `EffectSpecCheck`: covers non-empty
// and nested `for...of` loops, non-array host iterables (`string`), fresh
// local objects and arrays mutated in loops, fresh objects returned by a
// helper, recursive `for...of` traversal, and a `for...of` loop that pushes
// into a parameter array (inferring `{ arrays: extend }` with `values: keep`
// so callers preserve narrowed object fields).
function sumLoop(xs: readonly number[]): number {
  let total = 0;
  for (const x of xs) {
    total += x;
  }
  return total;
}

function sumNested(grid: readonly (readonly number[])[]): number {
  let total = 0;
  for (const row of grid) {
    for (const x of row) {
      total += x;
    }
  }
  return total;
}

function countChars(s: string): number {
  let n = 0;
  for (const _ch of s) {
    n += 1;
  }
  return n;
}

function makeBox(): { count: number } {
  return { count: 0 };
}

function bumpFreshBox(n: number): number {
  const box = makeBox();
  box.count = n + 1;
  return box.count;
}

function sumViaFreshBox(xs: readonly number[]): number {
  const box = makeBox();
  for (const x of xs) {
    box.count += x;
  }
  return box.count;
}

function copyCount(xs: readonly number[]): number {
  const tmp: number[] = [];
  for (const x of xs) {
    tmp.push(x);
  }
  return tmp.length;
}

function makeRow(xs: readonly number[]): number[] {
  const out: number[] = [];
  for (const x of xs) {
    out.push(x);
  }
  return out;
}

function wrapRow(xs: readonly number[]): number[] {
  return makeRow(xs);
}

function drainWrapRow(xs: readonly number[]): number {
  const row = wrapRow(xs);
  row.pop();
  return row.length;
}

function appendAll(out: number[], xs: readonly number[]): void {
  for (const x of xs) {
    out.push(x);
  }
}

interface Tree {
  readonly value: number;
  readonly kids: readonly Tree[];
}

function sumTree(t: Tree): number {
  let total = t.value;
  for (const kid of t.kids) {
    total += sumTree(kid);
  }
  return total;
}

function tryBump(n: number): number {
  try {
    return bumpFreshBox(n);
  } catch {
    return 0;
  }
}

export function keepOnThrow(o: { name: string | null }, n: number): string {
  if (o.name === null) return "";
  if (tryBump(n) < 0) return "";
  return o.name;
}

export function keepAfterGeneral(
  o: { name: string | null },
  xs: readonly number[],
  grid: readonly (readonly number[])[],
  s: string,
  out: number[],
  tree: Tree,
): string {
  if (o.name === null) return "";
  const a = sumLoop(xs);
  const b = sumNested(grid);
  const c = countChars(s);
  const d = bumpFreshBox(a) + sumViaFreshBox(xs);
  const e = copyCount(xs) + drainWrapRow(xs);
  appendAll(out, xs);
  const f = sumTree(tree);
  if (a + b + c + d + e + f < 0) return "";
  return o.name;
}
