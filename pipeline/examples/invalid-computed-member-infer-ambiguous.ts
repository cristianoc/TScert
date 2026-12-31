// A structural lookalike that does not extend a computed-member interface
// remains refused as ambiguous under conditional `infer`.
type Branded<T> = T extends object ? T & { readonly tag: true } : T;
interface AbstractBox {
  readonly kind: "box";
}
interface Box<V> extends AbstractBox {
  get(): Branded<V>;
}
interface FakeBox extends AbstractBox {
  get(): { a: number } & { readonly tag: true };
}
type Unbox<B extends AbstractBox> = B extends Box<infer V> ? V : never;

export function use(x: Unbox<FakeBox>): void {}
