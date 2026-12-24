export function mapUnion(xs: readonly (string | number)[]): string[] {
  return Array.from(xs, (v: string | number): string => "x");
}
