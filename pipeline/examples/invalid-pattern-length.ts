// An array's `length` is a number, which has no `charCodeAt`.

export function firstUnit(a: number[]): number {
  const { length } = a;
  const text = length as unknown as string;
  return text.charCodeAt(0);
}
