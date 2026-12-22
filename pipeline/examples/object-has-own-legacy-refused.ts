// Safe under Node; refused because Object.prototype is unreviewed, and classified as discouraged in favor of Object.hasOwn.
export function owns(table: object, key: string): boolean {
  return Object.prototype.hasOwnProperty.call(table, key);
}
