export function isValidPositiveInt(n: number): boolean {
  return isFinite(n) && Math.floor(n) === n && n > 0;
}
