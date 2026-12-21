// `ReadonlyMap.get` may return `undefined` even when the value type is a
// recursive alias through `ReadonlyMap`: asserting `!` compiles under strict
// TypeScript, returns `undefined` at runtime, and must be refused by TScert.
export type TreeNode = string | number | ReadonlyMap<string, TreeNode>;

export function missingAsNode(
  root: ReadonlyMap<string, TreeNode>,
  key: string,
): TreeNode {
  return root.get(key)!;
}
