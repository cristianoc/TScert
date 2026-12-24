// Descending loop goes down to `i = -1`: `dp[-1]` is `undefined`, so
// `dp[-1][0] = 1` throws a `TypeError` under Node.
export function lcsUnderflow(a: readonly string[], b: readonly string[]): number {
  const m: number = a.length;
  const n: number = b.length;
  const dp: number[][] = Array.from({ length: m + 1 }, (): number[] =>
    new Array<number>(n + 1).fill(0),
  );
  for (let i: number = m - 1; i >= -1; i -= 1) {
    dp[i][0] = 1;
  }
  return dp[0][0];
}
