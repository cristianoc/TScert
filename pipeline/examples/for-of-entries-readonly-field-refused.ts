export interface Config {
  readonly enabled: boolean;
  readonly items: readonly string[];
}

function requireEnabled(flag: true): number {
  return flag ? 1 : 0;
}

export function scanEnabled(cfg: Config): number {
  if (!cfg.enabled) {
    return 0;
  }
  let total: number = 0;
  for (const [i, item] of cfg.items.entries()) {
    if (item.length > 0) {
      total += i + requireEnabled(cfg.enabled);
    }
  }
  return total;
}
