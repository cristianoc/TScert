// Row `idx` has length `idx`, so `dp[0]` has length `0` and `dp[0][0]` reads
// `undefined` at type `number` under Node. The callback's return length depends
// on its parameter `idx`, not captures, so no uniform `every` fact is lifted.
export function nonuniformRows(m: number): number {
  if (m <= 0) {
    return 0;
  }
  const dp: number[][] = Array.from({ length: m }, (_: undefined, idx: number): number[] =>
    new Array<number>(idx).fill(0),
  );
  return dp[0][0];
}
