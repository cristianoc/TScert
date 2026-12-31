// At a primitive argument `number`, `Branded<number>` evaluates to `number`,
// not `{ readonly tag: true }`: reading `.tag` fails (returns `undefined` at
// `true` under Node).
type Branded<T> = T extends object ? T & { readonly tag: true } : T;
interface Values<T> {
  get(): Branded<T>;
}

export function bad(v: Values<number>): { readonly tag: true } {
  // @ts-expect-error Type 'number' is not assignable to type '{ readonly tag: true; }'
  return v.get();
}
