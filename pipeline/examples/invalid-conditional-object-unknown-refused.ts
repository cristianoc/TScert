// `unknown` may hold either an object or a primitive (and in declarations may
// represent `any`), so conditional `extends object` over `unknown` is refused.
type Branded<T> = T extends object ? T & { readonly tag: true } : T;

export function use(x: Branded<unknown>): void {}
