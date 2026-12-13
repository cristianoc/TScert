// String.prototype.trim, trimStart and trimEnd strip only leading/trailing
// whitespace, so result.length <= this.length holds on normal return.

/** @requires s.length <= xs.length */
export function indexAfterTrim(s: string, xs: readonly number[]): number {
  const trimmed = s.trim();
  if (trimmed.length === 0) return -1;
  return xs[trimmed.length - 1]!;
}

/** @requires s.length <= xs.length */
export function indexAfterTrimStart(s: string, xs: readonly number[]): number {
  const trimmed = s.trimStart();
  if (trimmed.length === 0) return -1;
  return xs[trimmed.length - 1]!;
}

/** @requires s.length <= xs.length */
export function indexAfterTrimEnd(s: string, xs: readonly number[]): number {
  const trimmed = s.trimEnd();
  if (trimmed.length === 0) return -1;
  return xs[trimmed.length - 1]!;
}
