// An ambient `declare function` whose parameter names a type with `@invariant`:
// calling it with a record violating the invariant is refused. Under Node, with
// `consume = (a) => a.flags[a.starts.length - 1]`, `f()` returns `undefined` at `boolean`.
/** @invariant this.starts.length === this.flags.length */
type Analysis = { starts: number[]; flags: boolean[] };
declare function consume(a: Analysis): boolean;

export function f(): boolean {
  return consume({ starts: [1], flags: [] });
}
