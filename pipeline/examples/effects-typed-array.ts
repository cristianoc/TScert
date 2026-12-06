// Positive: buffer-scoped `TypedArray` writes under closed `Effects<P, T>`
// (fresh local `Int32Array`/`Uint8Array`, module-confined lazy `Int32Array`,
// parameter `"a[*]"` and `@stable` field `"g.isClusterStart[#]"`, plus a
// closure-classified module RegExp factory).

type ClusterGrid = {
  /** @stable */ readonly isClusterStart: Uint8Array;
};

let sharedBuf: Int32Array | null = null;

function lazyRegExp(source: string, flags: string): () => RegExp {
  let built: RegExp | null = null;
  return () => (built ??= new RegExp(source, flags));
}

const wordRe = lazyRegExp("^[a-z]$", "");

/**
 * @requires safeInteger(n) && 0 < n
 */
export function fillFreshLocalViews(n: number): Effects<{}, number> {
  const ints = new Int32Array(n);
  const bytes = new Uint8Array(n);
  ints[0] = 7;
  bytes[0] = 1;
  return ints[0]! + bytes[0]!;
}

/**
 * @requires safeInteger(n) && 0 < n
 */
export function writeConfinedLazyView(n: number): Effects<{ "@state": "any" }, number> {
  if (sharedBuf === null || sharedBuf.length < n) sharedBuf = new Int32Array(n);
  sharedBuf[0] = 42;
  return sharedBuf[0]!;
}

export function testLazyWordRe(ch: string): Effects<{ "@state": "any" }, boolean> {
  return wordRe().test(ch);
}

/**
 * @requires 0 < a.length
 */
export function markViewParam(a: Int32Array): Effects<{ "a[*]": "grow" }, void> {
  a[0] = 99;
}

/**
 * @requires 0 < g.isClusterStart.length
 */
export function markClusterField(
  g: ClusterGrid,
): Effects<{ "g.isClusterStart[*]": "grow"; "g.isClusterStart[#]": "any" }, void> {
  g.isClusterStart[0] = 1;
}

/**
 * @requires 0 < a.length && 0 < strs.length
 */
export function callerFreshLocalPreserved(a: Int32Array, strs: string[]): number {
  const local: number[] = [0];
  markViewParam(a);
  return strs[local.length - 1]!.length;
}
