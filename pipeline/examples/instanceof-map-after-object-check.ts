export type TreeNode =
  | string
  | number
  | boolean
  | null
  | ReadonlyMap<string, TreeNode>;

function isMapNode(node: TreeNode): node is ReadonlyMap<string, TreeNode> {
  return typeof node === "object" && node !== null && node instanceof Map;
}

export function lookup(node: TreeNode, key: string): TreeNode | undefined {
  return isMapNode(node) ? node.get(key) : undefined;
}
