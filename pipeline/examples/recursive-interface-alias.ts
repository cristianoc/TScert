// A recursive type alias guarded by a head declaration (`ReadonlyMap` or a
// user interface) lifts the cyclic application into its own head so the cycle
// ties finitely in the equation graph.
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
  let current: TreeNode = root;
  for (const key of keys) {
    if (typeof current !== "object" || current === null) {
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

export function singleEntry(key: string, value: TreeNode): TreeNode {
  const m = new Map<string, TreeNode>();
  m.set(key, value);
  return m;
}

interface Box<T> {
  readonly value: T;
}

type Nested<T> = T | Box<Nested<T>>;

export function unwrapOnce(x: Nested<number>): Nested<number> {
  if (typeof x === "number") return x;
  return x.value;
}

export function widenNested(x: Nested<number>): Nested<number | string> {
  return x;
}

type StrMap<V> = ReadonlyMap<string, V>;
type StrTree = string | Box<StrMap<StrTree>>;

export function lookupAliasMap(
  tree: StrTree,
  key: string,
): StrTree | undefined {
  if (typeof tree === "string") return tree;
  return tree.value.get(key);
}

type MutualA = string | Box<MutualB>;
type MutualB = number | MutualA;

export function unwrapMutual(x: MutualB): string | number | MutualB {
  if (typeof x === "string" || typeof x === "number") return x;
  return x.value;
}

interface TaggedBox<T> {
  readonly value: T;
  readonly tagged: TaggedTree & { readonly tag: string };
}
type TaggedTree = string | TaggedBox<TaggedTree>;

export function readTag(node: TaggedTree): string {
  if (typeof node === "string") return node;
  return node.tagged.tag;
}

type DeepBox<T> = T | Box<DeepBox<Box<T>>>;

export function peekDeep(x: DeepBox<number>): number {
  if (typeof x === "number") return x;
  const inner = x.value;
  if ("value" in inner && typeof inner.value === "number") return inner.value;
  return 0;
}
