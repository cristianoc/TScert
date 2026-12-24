// Callback-postcondition lifting (`@resultElementsFrom`) applies uniformly to
// both `Array.prototype.map` and `Array.from`: each row's length is known to
// equal `n + 1`, so indexed reads/writes and constant `[0][0]` access verify.
export function fillGridFromMap(
  rows: readonly number[],
  cols: readonly number[],
): number {
  const n: number = cols.length;
  if (rows.length === 0) {
    return 0;
  }
  const grid: number[][] = rows.map((seed: number): number[] =>
    new Array<number>(n + 1).fill(seed),
  );
  for (let i: number = 0; i < grid.length; i += 1) {
    for (let j: number = 0; j < n; j += 1) {
      grid[i][j + 1] = grid[i][j] + 1;
    }
  }
  return grid[0][0];
}

export function copyGridFromArray(
  rows: readonly number[],
  cols: readonly number[],
): number {
  const n: number = cols.length;
  if (rows.length === 0) {
    return 0;
  }
  const grid: number[][] = Array.from(rows, (seed: number): number[] =>
    new Array<number>(n + 1).fill(seed),
  );
  for (let i: number = 0; i < grid.length; i += 1) {
    grid[i][n] = grid[i][0];
  }
  return grid[0][n];
}
