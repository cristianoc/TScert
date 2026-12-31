// A transitive computed-member interface retains its declared type parameter
// bound obligation at closed applications.
type Branded<T> = T extends object ? T & { readonly tag: true } : T;
interface BoundedValues<T extends object> {
  get(): Branded<T>;
}
interface BoundedMapper<V extends object> {
  map(values: BoundedValues<V>): number;
}

export function bad(m: BoundedMapper<number>): number {
  return 0;
}
