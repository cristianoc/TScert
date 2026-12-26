// Fenwick / BIT parent index `parent = i + (i & -i)` with `1 <= i <= size` and `parent <= size`.
// Bitwise `&` uses signed 32-bit operands: here `-i <= (i & -i) <= i`, so `0 <= parent`.
// At `i = 2^31`, the lowbit is `-2^31` and `parent` is `0`, still present in the tree.
// The guard supplies `parent <= size`, within `tree.length === size + 1`.
export function fenwickBuild(values: readonly number[]): number[] {
  const size = values.length;
  const tree: number[] = Array.from({ length: size + 1 }, () => 0);
  for (let i = 0; i < size; i += 1) {
    const v = values[i];
    if (v !== undefined) {
      tree[i + 1] = v;
    }
  }
  for (let i = 1; i <= size; i += 1) {
    const parent = i + (i & -i);
    if (parent <= size) {
      const pv = tree[parent];
      const cv = tree[i];
      if (pv !== undefined && cv !== undefined) {
        tree[parent] = pv + cv;
      }
    }
  }
  return tree;
}

// At `i = 2^31`, signed-32-bit wrapping makes the lowbit `-2^31` and the
// parent zero; larger indices still need the general lower bound.
/** @requires safeInteger(i) && 2147483648 <= i && i <= 4294967295 */
export function lowbitParentLarge(tree: number[], i: number): number {
  const parent = i + (i & -i);
  if (parent < tree.length) {
    tree[parent] = 1;
  }
  return parent;
}
