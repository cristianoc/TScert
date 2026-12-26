// Negative control for bitwise-and-lowbit-safe-integer (MUST stay rejected):
// Missing `parent <= size` bound allows writing past `tree.length`, creating sparse holes.
export function fenwickBuildUnchecked(values: readonly number[]): number[] {
  const size = values.length;
  const tree: number[] = Array.from({ length: size + 1 }, () => 0);
  for (let i = 1; i <= size; i += 1) {
    const parent = i + (i & -i);
    tree[parent] = 1;
  }
  return tree;
}
