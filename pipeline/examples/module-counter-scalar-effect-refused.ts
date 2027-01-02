// A module variable holding a number, whose update changes only a scalar:
// the effect `{ "@state": "scalar" }` holds of the body and is refused, where
// `{ "@state": "any" }` verifies. The same update of an object's field,
// `s.count = s.count + 1`, verifies at `{ "s.count": "scalar" }`.
let last: number = 0;

export function next(): Effects<{ "@state": "scalar" }, number> {
  last = last + 1;
  return last;
}
