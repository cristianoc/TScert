// The optional structural ReadonlySet may have a client-defined iterator.
// The empty-array fallback supplies no provenance for the empty-effect form.
export function copy(scope: {
  aliases?: ReadonlySet<string>;
}): Effects<{}, Set<string>> {
  return new Set<string>(scope.aliases ?? []);
}
