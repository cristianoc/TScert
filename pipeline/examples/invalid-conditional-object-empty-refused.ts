// `{}` is treated as extending `object` by TypeScript while accepting
// primitives at runtime, so conditional `extends object` over `{}` is refused.
type Branded<T> = T extends object ? T & { readonly tag: true } : T;

export function use(x: Branded<{}>): void {}
