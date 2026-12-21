// A mutable recursive interface alias is invariant in its element type:
// widening `MutNested<number>` to `MutNested<number | null>` through a cast
// lets a caller overwrite `box.value = null`, corrupting the original
// `MutNested<number>` at runtime.
interface MutBox<T> {
  value: T;
}

type MutNested<T> = T | MutBox<MutNested<T>>;

export function corruptBox(box: MutBox<MutNested<number>>): number {
  const widened: MutNested<number | null> = box as MutNested<number | null>;
  if (typeof widened === "object" && widened !== null) {
    widened.value = null;
  }
  const inner = box.value;
  return typeof inner === "number" ? inner : 0;
}
