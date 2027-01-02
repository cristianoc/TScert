// An array assignment pattern writing an early `let` a value of another
// type, which TypeScript rejects: the value is checked at the binding's
// contract, `number`, before it is written.
export function wrong(): number {
  const write = (): void => {
    // @ts-expect-error
    [x] = ["a"];
  };
  let x: number = 0;
  write();
  return x;
}
