// A computed generic ambient function still enforces parameter `@invariant`
// clauses on every call-site instantiation (even when a second instantiation
// forms an intersection).
/** @invariant this.starts.length === this.flags.length */
type Analysis = { starts: number[]; flags: boolean[] };

declare function pick<K extends keyof Analysis>(a: Analysis, k: K): Analysis[K];

export function f(): boolean[] {
  pick({ starts: [1], flags: [true] }, "starts");
  return pick({ starts: [1], flags: [] }, "flags");
}
