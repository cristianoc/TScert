// Distributive conditionals always split `boolean` into `true | false`, so
// `BoxPrim<boolean>` is `{ v: true } | { v: false }`, not `{ v: boolean }`:
// writing `false` into `box.v` corrupts a `{ v: true }` caller object (under
// Node `corrupt(holder)` mutates `holder.v` from `true` to `false`).
type BoxPrim<T> = T extends object ? T : { v: T };

export function corrupt(box: BoxPrim<boolean>): void {
  // @ts-expect-error Type 'boolean' is not assignable to type 'never'
  box.v = false;
}
