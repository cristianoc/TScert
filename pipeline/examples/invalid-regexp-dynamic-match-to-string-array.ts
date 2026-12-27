// Negative control: an arbitrary `RegExp` may be non-global with optional
// capture groups (`"b".match(/(a)?(b)/)` returns `["b", undefined, "b"]`), so
// conservative `RegExp` omits the writable `string[] | null` `[Symbol.match]`
// overload.
export function dynamicRegExpToStringArray(text: string, re: RegExp): string[] {
  return text.match(re) ?? [];
}
