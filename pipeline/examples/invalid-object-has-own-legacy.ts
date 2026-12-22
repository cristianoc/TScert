export function owns(table: object, key: string): boolean {
  return Object.prototype.hasOwnProperty.call(table, key);
}
