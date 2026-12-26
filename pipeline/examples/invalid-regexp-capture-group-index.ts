// Negative control for RegExpMatchArray: an optional capture group in a non-global match
// yields undefined at runtime (e.g. text = "b"), even though TypeScript types m[1] as string.
export function invalidCaptureGroupIndex(text: string): string {
  const m = text.match(/(a)?(b)/);
  if (m === null) {
    return "";
  }
  return m[1];
}
