import {
  headNonEmpty,
  makeNonEmpty,
  one,
} from "@fixture/const-arrow-contracts";

export function useImportedConstArrowContracts(): string {
  const box = makeNonEmpty("x");
  return one()[0]! + box.items[0]! + headNonEmpty(box);
}
