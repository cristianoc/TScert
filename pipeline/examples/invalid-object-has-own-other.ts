export function owns(table: object, key: string): boolean {
  return Object.prototype.propertyIsEnumerable.call(table, key);
}
