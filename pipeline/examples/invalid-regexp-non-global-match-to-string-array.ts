// Negative control: non-global `match` can hold `undefined` in optional capture
// slots (`"b".match(/(a)?(b)/)` returns `["b", undefined, "b"]`), so non-global
// regex literals omit the writable `string[] | null` `[Symbol.match]` overload.
export function nonGlobalToStringArray(text: string): string[] {
  return text.match(/(a)?(b)/) ?? [];
}
