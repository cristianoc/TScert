// Safe under Node; refused because Object.prototype is unreviewed, with classification reason "unknown".
export function owns(table: object, key: string): boolean {
  return Object.prototype.propertyIsEnumerable.call(table, key);
}
