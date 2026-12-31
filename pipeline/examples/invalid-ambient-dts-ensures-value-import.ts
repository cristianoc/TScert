// An external `.d.ts` module declaring a function with `@ensures`: its body is
// unchecked, so the unverified postcondition is refused (matching `Effects`).
import { copy } from "@fixture/bounded-ambient";

export function f(xs: string[]): string[] {
  return copy(xs);
}
