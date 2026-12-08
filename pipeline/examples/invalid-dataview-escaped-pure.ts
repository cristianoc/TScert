// A `DataView` passed to a caller-supplied callback can be aliased through
// `view.buffer` to a `Uint8Array`, so its `set*` carries `{ views: "grow" }`
// and does not meet `Effects<{}, void>`.
export function escapedView(
  leak: (dv: DataView) => Effects<{}, void>,
): Effects<{}, void> {
  const view = new DataView(new ArrayBuffer(8));
  leak(view);
  view.setBigUint64(0, 1n, false);
}
