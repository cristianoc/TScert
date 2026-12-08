// A file declaring its own `Effects`: a reference to it is an ordinary
// type, read as its alias, and states nothing.
type Effects<P, T> = T;

export function size(xs: number[]): Effects<{ values: "any" }, number> {
  return xs.length;
}
