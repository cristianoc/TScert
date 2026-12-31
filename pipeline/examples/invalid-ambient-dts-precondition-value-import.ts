// An external `.d.ts` module declaring a function with `@requires`: calling it
// outside its precondition (`at([], 0)`) is refused.
import { at } from "@fixture/bounded-ambient";

export function f(): string {
  return at([], 0);
}
