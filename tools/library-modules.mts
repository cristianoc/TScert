/** Node's module functions, loaded from the declarative `.d.ts` contract file
 * `tools/contracts/node-modules.d.ts` (SOURCE-CONTRACTS.md, "Library modules").
 *
 * Each entry pins its upstream `@types/node` overload text via `@reviewed`
 * (repeatable for alternative pinned installations) and states the signature,
 * effect, and trust metadata the host meets. */
import { join } from "node:path";
import type { Stated } from "./library-globals.mts";
import type { CallEffect, TypeDefinition, TypeTerm } from "./declaration-types.mts";
import { typeCompanions, typeRegistry } from "./library-types.mts";
import { checkTrust, type BuiltinTrust, type ContractMeta } from "./builtin-trust.mts";
import { loadModuleContracts } from "./foreign-contracts.mts";
import { moduleLocation } from "./url-strings.mts";

export type ModuleEntry = {
  /** The trust fields of the call (`builtin-trust.mts`), checked when the
   * library spec is loaded. */
  trust: BuiltinTrust;
  /** The module, as `node:` names it without the prefix: `child_process`. */
  module: string;
  /** The exported function. */
  name: string;
  /** The overload, exactly as reviewed: its text in the declaration file. */
  signature: string;
  /** The same overload's text in another pinned `@types/node` installation,
   * where it differs, also exactly as reviewed. */
  alternatives?: string[];
  stated: Stated;
  /** The effect the stated signature states, where reviewed: a call at it
   * changes at most what its footprint says; absent, it may change anything. */
  effect?: CallEffect;
  /** For a module that exports a function merged with a namespace
   * (`export = strict`), read by its default import: the member the entry
   * reviews, absent for the call of the function itself. */
  member?: string;
  /** A promise on normal return about the actual at `param`: it holds a
   * value of `type` (`asserts actual is T`, or `actual is T` when `kind` is
   * `"guards"`), which the host's test establishes before it returns. */
  promise?: { param: number; type: TypeTerm; kind?: "asserts" | "guards" };
  /** The export is a constant, not a function: its value has the type
   * `stated.result`, and `stated` has no parameters. */
  constant?: true;
  /** The call is the calculus's own test: written as a statement with no
   * message or a literal one, `assert(v, m)` is `if (!v) throw
   * %AssertionFailure%(m)`, narrowing `v` as an `if` does. */
  lowering?: "test";
  /** A read of `href` written directly on a call at this entry,
   * `f(…).href`, is a call of this intrinsic with the call's arguments. No
   * other code reaches the object the call returns before the read. */
  serialized?: string;
  /** Declarations the stated signature names that no library declares, such
   * as the `Hash` `createHash` returns: they join the document when the
   * entry is read. */
  definitions?: TypeDefinition[];
  /** Source file, line, pin, and audit metadata parsed from the `.d.ts` contract. */
  meta?: ContractMeta;
};

const loadedModules = loadModuleContracts(
  join(moduleLocation(import.meta.dirname), "contracts", "node-modules.d.ts"),
  { definitions: typeRegistry, companions: typeCompanions },
);

export const modulesSpec: readonly ModuleEntry[] = loadedModules.modules;

const modulesTrust: void = modulesSpec.forEach(entry =>
  checkTrust(`${entry.module}.${entry.member ?? entry.name}`, entry.trust, [entry.effect]));

/** The texts an entry reviews its overload as: its signature and its
 * alternatives. */
export function reviewedTexts(entry: ModuleEntry): readonly string[] {
  return [entry.signature, ...entry.alternatives ?? []];
}

/** A declaration's text as messages print it: white space collapsed. */
export function reviewedText(declaration: string): string {
  return declaration.replace(/\s+/g, " ").trim();
}

/** The module `specifier` names: `node:fs` and `fs` name one module. */
const moduleOf = (specifier: string): string =>
  specifier.startsWith("node:") ? specifier.slice("node:".length) : specifier;

/** The entries of an import from `specifier` of `name`: `node:fs` and `fs` name one module. */
export function moduleEntries(
  specifier: string,
  name: string,
  spec: readonly ModuleEntry[] = modulesSpec,
): readonly ModuleEntry[] {
  const module = moduleOf(specifier);
  return spec.filter(e => e.module === module && e.name === name);
}

/** Whether the default import of `specifier` is the module's object, read
 * through its members as a namespace import is (`namespace-members.mts`):
 * a Node module the library spec lists, whose `default` it reviews no entry of. */
export function moduleObjectDefault(
  specifier: string,
  spec: readonly ModuleEntry[] = modulesSpec,
): boolean {
  const module = moduleOf(specifier);
  return spec.some(e => e.module === module) &&
    !spec.some(e => e.module === module && e.name === "default");
}

/** A named export of a Node built-in module that is another built-in module's
 * exported object (`node:util`'s `types` is `node:util/types`), read through
 * its members as a namespace import of that module is (`namespace-members.mts`)
 * under the untampered standard-object assumption. */
export function moduleObjectExport(specifier: string, imported: string): string | null {
  return moduleOf(specifier) === "util" && imported === "types" ? "node:util/types" : null;
}
