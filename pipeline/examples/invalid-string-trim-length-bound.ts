// Trimming whitespace can shrink a non-empty string to empty:
// `" ".trim().length === 0`, so `s.length > 0` does not bound
// `xs[s.trim().length - 1]!` below 0 (`trimUnderflow(" ", [1])` returns
// `undefined` at `number`, run under Node).

/** @requires 0 < s.length && s.length <= xs.length */
export function trimUnderflow(s: string, xs: readonly number[]): number {
  const trimmed = s.trim();
  return xs[trimmed.length - 1]!;
}
