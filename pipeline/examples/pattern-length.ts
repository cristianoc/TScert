// A pattern's `length` is the member access `value.length`: the count of an
// array's elements or of a string's code units.

export function ofArray(a: readonly number[]): number {
  const { length } = a;
  return length;
}

export function ofString(s: string): number {
  const { length: n } = s;
  return n;
}

export function ofEither(x: string | number[]): number {
  const { length } = x;
  return length;
}

export function ofParameter({ length }: number[]): number {
  return length;
}

export function ofRest(a: [number, number, number]): number {
  const [, ...{ length }] = a;
  return length;
}

export function ofEach(rows: number[][]): number {
  let total = 0;
  for (const { length } of rows) total += length;
  return total;
}

export function ofClosure(rows: number[][]): number[] {
  return rows.map(({ length }) => length);
}

export function assigned(a: number[]): number {
  let length = 0;
  ({ length } = a);
  return length;
}

export function ofRecord(o: { length: string }): string {
  const { length } = o;
  return length;
}
