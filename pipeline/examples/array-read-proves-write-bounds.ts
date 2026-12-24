export type Interval = { readonly start: number; readonly end: number };

export function appendOrExtend(intervals: readonly Interval[]): Interval[] {
  const merged: Interval[] = [];
  for (const item of intervals) {
    const last: Interval | undefined = merged[merged.length - 1];
    if (last === undefined || item.start > last.end) {
      merged.push({ start: item.start, end: item.end });
    } else {
      const nextEnd: number = item.end > last.end ? item.end : last.end;
      merged[merged.length - 1] = { start: last.start, end: nextEnd };
    }
  }
  return merged;
}
