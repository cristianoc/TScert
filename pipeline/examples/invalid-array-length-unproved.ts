/** @requires safeInteger(k) && 0 <= k */
export function truncateUnproved(xs: number[], k: number): number[] {
  xs.length = k;
  return xs;
}
