export type TreeNode =
  | string
  | number
  | boolean
  | null
  | ReadonlyMap<string, TreeNode>;

function isMap(node: TreeNode): node is ReadonlyMap<string, TreeNode> {
  return node instanceof Map;
}

export function lookupPathGuarded(
  root: TreeNode,
  keys: readonly string[],
): TreeNode | undefined {
  let current: TreeNode = root;
  for (const key of keys) {
    if (!isMap(current)) {
      return undefined;
    }
    if (!current.has(key)) {
      return undefined;
    }
    const next: TreeNode | undefined = current.get(key);
    if (next === undefined) {
      return undefined;
    }
    current = next;
  }
  return current;
}
