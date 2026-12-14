// A branching `??` expression followed by another branching sibling inside one
// object literal joins at its narrowed non-nullish claim (`string`), never
// leaking `undefined` from the nullish arm into the merged temporary.
export function describeSymbol(s: { name?: { text: string } }): {
  name: string;
  pos: number;
} {
  return { name: s.name?.text ?? "", pos: s.name ? 1 : 0 };
}
