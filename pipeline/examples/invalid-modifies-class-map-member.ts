// A class map with a member other than `values` and `spines`.
let cache: number | null = null;

export function cached(): Effects<
  { "cell(cache)": { values: "init"; other: "any" } },
  number
> {
  cache ??= 1;
  return cache;
}
