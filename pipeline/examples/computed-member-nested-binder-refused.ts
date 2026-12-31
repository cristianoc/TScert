// A generic interface transitively referencing a computed-member interface
// cannot be instantiated at an open type parameter.
type Branded<T> = T extends object ? T & { readonly tag: true } : T;
interface Values<T> {
  get(): Branded<T>;
}
interface Mapper<V> {
  map(values: Values<V>): number;
}

export function use<V>(m: Mapper<V>): void {}
