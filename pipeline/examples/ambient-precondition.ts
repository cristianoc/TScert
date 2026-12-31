// Ambient declarations with `@requires` and parameter `@invariant` clauses:
// each call establishes the precondition, and the ambient contract appears
// with its `requires` clause in `--contracts`.
/** @requires safeInteger(i) && 0 <= i && i < xs.length */
declare function at(xs: string[], i: number): string;

/** @requires safeInteger(i) && 0 <= i && i < xs.length */
declare const atConst: (xs: string[], i: number) => string;

declare const api: {
  /** @requires safeInteger(i) && 0 <= i && i < xs.length */
  readonly at: (xs: string[], i: number) => string;
};

/** @invariant this.starts.length === this.flags.length */
type Analysis = { starts: number[]; flags: boolean[] };
declare function consume(a: Analysis): number;

export function first(xs: string[]): string {
  return xs.length > 0 ? at(xs, 0) : "";
}

export function firstConst(xs: string[]): string {
  return xs.length > 0 ? atConst(xs, 0) : "";
}

export function firstApi(xs: string[]): string {
  return xs.length > 0 ? api.at(xs, 0) : "";
}

export function useAnalysis(): number {
  return consume({ starts: [1], flags: [true] });
}
