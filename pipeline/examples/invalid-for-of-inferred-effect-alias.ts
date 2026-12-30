// Negative control for general closed-footprint inference (MUST stay rejected):
// `pick` returns either the caller's object or a fresh one, so its result is
// not fresh; mutating its field inside a `for...of` loop may mutate the
// caller's narrowed record. `label(true, { name: "a" }, [1])` returns `null`
// at `string` under Node.
function pick(
  useParam: boolean,
  a: { name: string | null },
): { name: string | null } {
  return useParam ? a : { name: "fresh" };
}

function maybeClear(
  useParam: boolean,
  a: { name: string | null },
  xs: readonly number[],
): void {
  const target = pick(useParam, a);
  for (const _x of xs) {
    target.name = null;
  }
}

export function label(
  useParam: boolean,
  o: { name: string | null },
  xs: readonly number[],
): string {
  if (o.name === null) return "";
  maybeClear(useParam, o, xs);
  return o.name;
}
