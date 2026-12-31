interface Producer {
  /** @ensures result.length === 1 */
  one(): string[];
}

export const bad: Producer = { one: () => [] };
