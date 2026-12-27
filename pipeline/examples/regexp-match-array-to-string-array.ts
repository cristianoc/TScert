// Global String.prototype.match(/.../g) allocates a fresh dense writable
// string[] on every match (ECMA-262 RegExp.prototype[@@match]), so its
// `[Symbol.match]` states both the non-empty readonly tuple signature and the
// writable dense `string[] | null` signature.
export function tokenizeWords(text: string): string[] {
  return text.toLowerCase().match(/[a-z0-9]+/g) ?? [];
}

export function copyMatches(text: string): string[] {
  const matches = text.match(/[a-z]+/g);
  return matches === null ? [] : Array.from(matches);
}

export function boundMatchesOrEmpty(text: string): string[] {
  const matches = text.match(/[a-z]+/g);
  return matches ?? [];
}

export function appendToMatches(text: string, suffix: string): string[] {
  const matches = text.match(/[a-z]+/g);
  if (matches === null) return [suffix];
  matches.push(suffix);
  return matches;
}

export function chainedMatchOrEmpty(a: string, b: string): string[] {
  return a.match(/[a-z]+/g) ?? b.match(/[a-z]+/g) ?? [];
}

function runDynamic(text: string, re: RegExp): string | null {
  const m = text.match(re);
  return m ? m[0] : null;
}

// A global regex literal still meets `RegExp` (`N(Σ) <= ⟦RegExp⟧`).
export function passGlobalAsRegExp(text: string): string | null {
  return runDynamic(text, /[a-z]+/g);
}
