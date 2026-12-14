// Unbounded effect parameter `E extends Footprint` (equivalent to
// `E extends AtMost<{ else: "any" }>`).
type Visitor<E extends Footprint> = (i: number) => Effects<E, void>;

export function each<E extends Footprint>(n: number, visit: Visitor<E>): void {
  for (let i = 0; i < n; i++) visit(i);
}

export function collectKeeping(xs: readonly number[]): number {
  const seen: number[] = [];
  let sum = 0;
  each<{ "seen[*]": "extend" }>(xs.length, (i) => {
    seen.push(i);
  });
  for (let i = 0; i < xs.length; i++) sum += xs[i]!;
  return sum + seen.length;
}

export function forward<F extends Footprint>(
  n: number,
  visit: Visitor<F>,
): void {
  each<F>(n, (i) => {
    visit(i);
  });
}

export function countBox(n: number): number {
  const box = { n: 0 };
  each<{ "box.n": "scalar" }>(n, (i) => {
    box.n += i;
  });
  return box.n;
}
