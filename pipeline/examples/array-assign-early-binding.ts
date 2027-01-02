// An array assignment pattern writing a `let` a closure reaches before its
// declaration: the write is the binding's checked access, as a plain
// assignment's is, a ReferenceError while the `let` is uninitialized.

// The write runs first: it throws, and the declaration never does.
export function tooEarly(): string {
  const write = (): void => {
    [x] = [1];
  };
  try {
    write();
  } catch (e) {
    return e instanceof ReferenceError ? "threw" : "other";
  }
  let x = 0;
  return `wrote ${x}`;
}

// The default is evaluated before the write that throws.
export function defaultFirst(): string[] {
  const log: string[] = [];
  const write = (): void => {
    [x = (log.push("default"), 2)] = [undefined];
  };
  try {
    write();
  } catch {
    log.push("threw");
    return log;
  }
  let x = 0;
  log.push(`wrote ${x}`);
  return log;
}

// A rest's write throws alike.
export function restTooEarly(): string {
  const write = (): void => {
    [...xs] = [1, 2];
  };
  try {
    write();
  } catch {
    return "threw";
  }
  let xs: number[] = [];
  return `wrote ${xs.length}`;
}

// Past the declaration the same writes reach the binding.
export function initialized(): number {
  const write = (): void => {
    [x, ...xs] = [1, 2, 3];
  };
  let x = 0;
  let xs: number[] = [];
  write();
  return x * 10 + xs.length;
}
