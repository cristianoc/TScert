// A writable field holding a `@requires` function type on an ambient object
// occupies an invariant position (external code could invoke a stored callback
// without meeting `@requires`) and is refused.
declare const box: {
  /** @requires safeInteger(i) && 0 <= i && i < xs.length */
  cb: (xs: string[], i: number) => string;
};

export function f(): void {
  box.cb = (ys, i) => ys[i];
}
