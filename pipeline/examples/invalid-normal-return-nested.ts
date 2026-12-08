// An outer catch can turn an inner rethrow into a normal return.
export function wrong(
  xs: number[],
  query: () => Effects<{ values: "any"; spines: "grow" }, number>,
): Effects<{ values: "any"; spines: "grow" }, number> {
  try {
    try {
      return query();
    } catch (error) {
      xs.pop();
      throw error;
    }
  } catch {
    return 0;
  }
}
