// An external `.d.ts` module declaring a function with `@requires`: callers
// establishing the precondition verify, under the same trust mechanism as
// local ambient declarations.
import { at } from "@fixture/bounded-ambient";

export function first(xs: string[]): string {
  return xs.length > 0 ? at(xs, 0) : "";
}
