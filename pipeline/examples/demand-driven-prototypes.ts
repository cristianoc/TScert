// Demand-driven prototype & member collection:
// - `len` reads `x.length` (primitive `len(%x)`), needing no `String.prototype` or `Array.prototype`.
// - `firstChar` allocates `[1, 2]` and reads `s.charAt(0)`, needing only `charAt` on `StringProto`
//   and receiving `%String.prototype` and `%Array.prototype` in its unit scope.
// - `computedString` reads a narrowed union-of-literal key (`"trim" | "toUpperCase"`).
function len(x: string): number {
  return x.length;
}

export function greet(name: string): number {
  return len("hello, " + name);
}

export function firstChar(s: string): string {
  const ys = [1, 2];
  return ys.length > 0 ? s.charAt(0) : "";
}

export function computedString(s: string, k: "trim" | "toUpperCase"): string {
  if (k === "trim") return s[k]();
  return s[k]();
}

export function readField(o: { x: number }): number {
  return o.x;
}
