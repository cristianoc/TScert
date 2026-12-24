export type Step =
  | { readonly op: "add"; readonly value: number }
  | { readonly op: "sub"; readonly value: number };

export function makeStep(op: "add" | "sub", value: number): Step {
  return { op, value };
}
