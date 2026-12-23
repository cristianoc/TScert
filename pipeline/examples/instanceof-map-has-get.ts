export type TreeNode =
  | string
  | number
  | boolean
  | null
  | ReadonlyMap<string, TreeNode>;

export function lookupPath(
  root: TreeNode,
  keys: readonly string[],
): TreeNode | undefined {
  let current: TreeNode | undefined = root;
  for (const key of keys) {
    if (!(current instanceof Map)) {
      return undefined;
    }
    if (!current.has(key)) {
      return undefined;
    }
    current = current.get(key);
  }
  return current;
}
