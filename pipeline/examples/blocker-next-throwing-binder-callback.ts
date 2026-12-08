// Census: tools/array-prototype.mts#functionPrototype,#mergeRefusal,#prototype.
type Scope = {
  named: () => Effects<{ values: "any"; spines: "grow" }, number>;
};
export function scope(ok: boolean, failure: () => Error): Scope {
  return {
    named: () => {
      if (ok) return 1;
      throw failure();
    },
  };
}
