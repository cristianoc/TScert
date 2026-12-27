// Negative control: a single global `match` call cannot simultaneously be used
// as a mutable `string[]` (`m.pop()`) and as a permanently non-empty tuple
// (`m[0]: string`). Under Node, `popThenFirst("abc")` returns `undefined`.
export function popThenFirst(text: string): string {
  const m = text.match(/[a-z]+/g);
  if (m === null) return "";
  m.pop();
  return m[0];
}
