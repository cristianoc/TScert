// A generic interface whose type parameter only appears inside a computed
// member that erases it (`Drop<V>`) cannot be used as a `conditional 'infer'`
// target because TypeScript does not faithfully infer `V` through derived or
// structural checks.
type Drop<T> = T extends object ? string : number;
interface TrickyBox<V> {
  get(): Drop<V>;
}
type Flip<B> =
  B extends TrickyBox<infer V>
    ? V extends object
      ? number
      : { a: number }
    : never;

export function bad(x: Flip<TrickyBox<{ a: number }>>): number {
  return x;
}
