export function truncateReadonly(xs: readonly number[]): readonly number[] {
  xs.length = 0;
  return xs;
}
