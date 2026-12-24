export function overwriteLast(xs: number[]): void {
  const last: number | undefined = xs.at(-1);
  if (last !== undefined) {
    xs[xs.length - 1] = last;
  }
}

export function overwriteSecondLast(xs: number[]): void {
  const v: number | undefined = xs.at(-2);
  if (v !== undefined) {
    xs[xs.length - 2] = v + 1;
  }
}

export function overwriteAt(xs: number[], i: number): void {
  if (Number.isSafeInteger(i) && i >= 0) {
    const v: number | undefined = xs.at(i);
    if (v !== undefined) {
      xs[i] = v + 1;
    }
  }
}

/** @ensures result === undefined || (safeInteger(result) && 2 <= result) */
export function secondLastLen(s: string): number | undefined {
  const ch: string | undefined = s.at(-2);
  if (ch !== undefined) {
    return s.length;
  }
  return undefined;
}
