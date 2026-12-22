// Safe under Node; refused because Object.prototype is unreviewed, locating and classifying the discouraged hasOwnProperty.call site.
export function owns(table: object, key: string): boolean {
  const enumerable = Object.prototype.propertyIsEnumerable.call(table, key);
  const own = Object.prototype.hasOwnProperty.call(table, key);
  return enumerable && own;
}
