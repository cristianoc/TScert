// Contravariant `@requires` on a callback parameter in an external `.d.ts`
// module acts as an unverified callee guarantee and is refused.
import { each } from "@fixture/bounded-ambient";

export function f(xs: string[]): void {
  each(xs, (ys, i) => ys[i]);
}
