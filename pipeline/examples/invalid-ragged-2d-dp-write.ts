export function writeRaggedCell(dp: number[][]): void {
  for (let i: number = 0; i < dp.length; i += 1) {
    dp[i][1] = 1;
  }
}
