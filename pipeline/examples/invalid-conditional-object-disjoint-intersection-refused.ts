// An object intersection whose operands share a property (`kind`) may reduce
// to `never` in TypeScript (`{ kind: "a" } & { kind: "b" }`), so conditional
// `extends object` refuses it as ambiguous rather than misclassifying it as an
// inhabited object.
type Branded<T> = T extends object ? T & { readonly tag: true } : T;

export function use(x: Branded<{ kind: "a" } & { kind: "b" }>): void {}
