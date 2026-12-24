export interface MutableConfig {
  enabled: boolean;
  readonly items: readonly string[];
}

function requireEnabled(flag: true): number {
  return flag ? 1 : 0;
}

export function scanMutable(
  cfg: MutableConfig,
  onItem: (s: string) => void,
): number {
  if (!cfg.enabled) {
    return 0;
  }
  let total: number = 0;
  for (const [, item] of cfg.items.entries()) {
    onItem(item);
    total += requireEnabled(cfg.enabled);
  }
  return total;
}
