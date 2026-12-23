export type Json =
  | null
  | boolean
  | number
  | string
  | Json[]
  | { [key: string]: Json };

export function isJsonObject(
  value: Json | undefined,
): value is { [key: string]: Json } {
  return (
    value !== null &&
    value !== undefined &&
    typeof value === "object" &&
    Array.isArray(value) === false
  );
}
