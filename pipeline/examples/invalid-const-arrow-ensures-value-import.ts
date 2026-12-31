import { badOne } from "@fixture/const-arrow-contracts";

export function useBadImportedConstArrow(): string {
  return badOne()[0]!;
}
