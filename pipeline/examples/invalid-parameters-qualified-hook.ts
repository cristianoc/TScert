type Hook = (
  n: number,
  read: (n: number) => Effects<{ values: "any"; spines: "grow" }, string>,
) => Effects<{ values: "any"; spines: "grow" }, string>;

export function argumentsFor(xs: number[]): Parameters<Hook> {
  return [
    0,
    (n: number): string => {
      xs.pop();
      return `${n}`;
    },
  ];
}
