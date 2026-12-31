// Calling a readonly function-typed property with `@requires` on an ambient
// object outside its precondition is refused (`api.at([], 0)` returns
// `undefined` at `string` under Node).
declare const api: {
  /** @requires safeInteger(i) && 0 <= i && i < xs.length */
  readonly at: (xs: string[], i: number) => string;
};

export function f(): string {
  return api.at([], 0);
}
