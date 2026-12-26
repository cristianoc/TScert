// Global String.prototype.match(/.../g) returns RegExpMatchArray | null, where
// RegExpMatchArray extends Array<string>. Returning or copying the non-null result
// as string[] preserves the string element contract on every position.
export function tokenizeWords(text: string): string[] {
  return text.toLowerCase().match(/[a-z0-9]+/g) ?? [];
}

export function copyMatches(text: string): string[] {
  const matches = text.match(/[a-z]+/g);
  return matches === null ? [] : Array.from(matches);
}
