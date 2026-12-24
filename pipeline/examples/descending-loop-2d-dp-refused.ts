export function lcsTable(a: readonly string[], b: readonly string[]): number {
  const m: number = a.length;
  const n: number = b.length;
  const dp: number[][] = Array.from({ length: m + 1 }, (): number[] =>
    new Array<number>(n + 1).fill(0),
  );
  for (let i: number = m - 1; i >= 0; i -= 1) {
    for (let j: number = n - 1; j >= 0; j -= 1) {
      if (a[i] === b[j]) {
        dp[i][j] = dp[i + 1][j + 1] + 1;
      } else {
        const down: number = dp[i + 1][j];
        const right: number = dp[i][j + 1];
        dp[i][j] = down >= right ? down : right;
      }
    }
  }
  return dp[0][0];
}
