/** Shared core types, error-span registration, module identity, and AST path
 * helpers for the declaration graph. Extracted from `declaration-graph.mts` so
 * stateless collection, elaboration, resolution, and finalization phases depend
 * on a small acyclic leaf module. */
import { basename, join, relative, sep } from "node:path";
import { SymbolFlags, type Checker, type Program, type Symbol as CompilerSymbol } from "typescript/unstable/sync";
import * as ts from "typescript/unstable/ast";
import type { ClassDeclaration, ExportDeclaration, Identifier, ImportDeclaration, InterfaceDeclaration, Node, SourceFile, TypeAliasDeclaration } from "typescript/unstable/ast";
import type { Span } from "./span.mts";
import { isImport, isTypeAlias } from "./syntax.mts";
import type { Mapped } from "./type-term.mts";
import type { GuardEntry, TagValue } from "./host-families.mts";
import type { DeclarationIdentity, TypeTerm } from "./declaration-types.mts";
import { messageOf, toolFailureOf } from "./thrown.mts";
import type { ImportedInvariants } from "./bound-annotations.mts";
import { manifestMember, orAbsent, readText, realPath, remembered, type Remembered } from "./files.mts";
import type { Json } from "./calculus.mts";

export type TypeDeclaration = TypeAliasDeclaration | InterfaceDeclaration | ClassDeclaration;
export function isTypeDeclaration(node: Node): node is TypeDeclaration {
  return isTypeAlias(node) || ts.isInterfaceDeclaration(node) || ts.isClassDeclaration(node);
}

/** A refusal located at a root of the client: an import declaration or one of
 * its own type declarations. One made of a caught error carries it as its
 * `cause`, so a tool failure stays one (`toolFailureOf`), located. Only
 * `declarationError` constructs one. */
export class DeclarationError extends Error {}

/** Payloads registered by the maker, weakly keyed by the error identity. */
const declarationSpans = new WeakMap<object, Span>();

/** The refusal at `at`, entered in the table. */
export function declarationError(at: Span, message: string, cause?: unknown): DeclarationError {
  const error = new DeclarationError(message, cause === undefined ? undefined : { cause });
  declarationSpans.set(error, at);
  return error;
}

/** The registered payload, or undefined for any other value. Lookup preserves the entry. */
export function declarationSpanOf(thrown: unknown): Span | undefined {
  return thrown !== null && typeof thrown === "object" ? declarationSpans.get(thrown) : undefined;
}

/** A caught error as the refusal of a declaration read at `span`. A tool
 * failure is no refusal: it is thrown on, located at `span`. */
export const refusalAt = (span: Span, thrown: unknown): string => {
  if (toolFailureOf(thrown)) throw declarationError(span, messageOf(thrown), thrown);
  return messageOf(thrown);
};

/** A TypeScript error as the gate read it: the file TypeScript names, whether
 * that is the client, and the span, as offsets and as 0-based line and
 * character. The text is TypeScript's own. */
export interface SeenDiagnostic {
  file: string;
  client: boolean;
  pos: Span;
  start: { readonly line: number; readonly character: number };
  end: { readonly line: number; readonly character: number };
  text: string;
}

/** A standard library type whose declaration is not what it means to
 * TypeScript, so a reference to it is read as that meaning (SOURCE-CONTRACTS.md,
 * "Library types"): `Array<T>` and `ReadonlyArray<T>` are the array types
 * `T[]` and `readonly T[]`, and a library type alias whose equation is a
 * mapped type, such as `Record<K, V>`, is that mapped type at the
 * reference's arguments. */
export type LibraryType =
  /** `nodeList`: the host package's node list, which has no hole and owns
   * the members `hostNodeListMembers` states. */
  | { k: "array"; readonly: boolean; nodeList?: true }
  | { k: "mapped"; parameters: number; template: Mapped }
  /** A type the library-types spec states (`library-types.mts`): a
   * reference to its definition, which takes no arguments. */
  | { k: "stated"; identity: DeclarationIdentity };

export type FunctionTerm = Extract<TypeTerm, { k: "function" }>;

/** A project's `exactOptionalPropertyTypes` under `strictNullChecks`, as a
 * term scope states it (`TermScope.exactOptional`); empty where the project
 * has no `strictNullChecks`. */
export type ExactOptional = { exactOptional?: boolean };

/** A declaration's text as messages print it: white space collapsed. */
export function reviewedText(declaration: string): string {
  return declaration.replace(/\s+/g, " ").trim();
}

/** The module, name and source span identifying an alias. */
export function aliasKey(identity: DeclarationIdentity): Effects<{ values: "any"; spines: "grow" }, string> {
  return `${identity.module}#${identity.name}@${identity.span[0]}:${identity.span[1]}`;
}

/** A declaration stating a position's type parameter, and the parameter there. */
export type StatedParameter = { part: TypeDeclaration; at: ts.TypeParameterDeclaration };
/** A type parameter position of merged declarations: the longest list's
 * parameter there, and the first declaration stating its bound, its default. */
export type MergedPosition = { parameter: ts.TypeParameterDeclaration; bound: StatedParameter | undefined;
  default: StatedParameter | undefined };
/** A declaration's type parameters by position, as TypeScript merges its
 * declarations `parts`: each position's parameter in the declaration
 * binding the longest list, and its bound and default with the declaration
 * stating them, in whose scope they are read. TypeScript requires the
 * declarations stating a position's bound, or its default, to agree. */
export function mergedParameters(parts: readonly TypeDeclaration[]): MergedPosition[] {
  const longest = parts.reduce<readonly ts.TypeParameterDeclaration[]>((list, part) =>
    (part.typeParameters?.length ?? 0) > list.length ? part.typeParameters ?? [] : list, []);
  return longest.map((parameter, index) => {
    const stated = parts.flatMap(part => {
      const at = part.typeParameters?.[index];
      return at ? [{ part, at }] : [];
    });
    return { parameter, bound: stated.find(s => s.at.constraint), default: stated.find(s => s.at.defaultType) };
  });
}

/** A module's identity: the client by its absolute path, a standard library
 * file by name, anything else by its real path relative to the project. */
export function moduleIds(clientFile: string, root: string, program: Program):
    { idOf: (file: SourceFile) => string; libraryFile: (file: SourceFile) => boolean } {
  const client = realPath(clientFile);
  const projectRoot = realPath(root);
  // The standard library is the files the compiler's own library resolution
  // gives the program (`isSourceFileDefaultLibrary`), whatever else is
  // named like one; only names of that form are asked. Every library
  // decision reads this membership. The metadata gives exactly the bit
  // isSourceFileDefaultLibrary reads, without transferring a library’s AST.
  const libraries = new Set(program.getSourceFileNames().filter(name => /^lib\..*\.d\.ts$/.test(basename(name)))
    .flatMap(name => program.getSourceFileMetadata(name)?.isDefaultLibrary ? [realPath(name)] : []));
  const libraryFile = (file: SourceFile): boolean => libraries.has(realPath(file.fileName));
  // The identities are disjoint by construction: the client by its absolute
  // path, a library file `typescript/lib/<file>`, any other file its path
  // from the project root, written `./…` inside it and `../…` outside, so
  // no other file's identity reads as a library file's.
  const idOf = (file: SourceFile): string => {
    const path = realPath(file.fileName);
    if (path === client) return clientFile;
    if (libraries.has(path)) return `typescript/lib/${basename(path)}`;
    const inside = relative(projectRoot, path).split(sep).join("/");
    return inside.startsWith("../") ? inside : `./${inside}`;
  };
  return { idOf, libraryFile };
}

/** What TypeScript binds `identifier` to, following import and export aliases. */
export function targetOf(checker: Checker, identifier: Identifier): CompilerSymbol | null {
  const symbol = checker.getSymbolAtLocation(identifier);
  if (!symbol) return null;
  // getAliasedSymbol requires an alias: calling it on a symbol that already
  // denotes its declaration panics in tsgo.
  const target = symbol.flags & SymbolFlags.Alias ? checker.getAliasedSymbol(symbol) : symbol;
  // An unbound name yields either the unknown symbol or one with no declaration.
  return checker.isUnknownSymbol(target) || target.declarations.length === 0 ? null : target;
}

/** The import and export statements TypeScript passes through when it binds
 * `identifier`: each step of its alias chain, and, because an `export *` is
 * not an alias step, every star export of each module those statements name. */
export function statementsOnPath(checker: Checker, identifier: Identifier):
  (ImportDeclaration | ExportDeclaration)[] {
  const out: (ImportDeclaration | ExportDeclaration)[] = [];
  const modules = new Set<string>();
  const starExports = (specifier: Node): void => {
    const module = checker.getSymbolAtLocation(specifier)?.declarations[0]?.resolve();
    if (!module || !ts.isSourceFile(module) || modules.has(module.fileName)) return;
    modules.add(module.fileName);
    for (const statement of module.statements)
      if (ts.isExportDeclaration(statement) && statement.moduleSpecifier && !statement.exportClause) {
        out.push(statement);
        starExports(statement.moduleSpecifier);
      }
  };
  let symbol = checker.getSymbolAtLocation(identifier);
  const seen = new Set<number>();
  while (symbol && symbol.flags & SymbolFlags.Alias && !seen.has(symbol.id)) {
    seen.add(symbol.id);
    let node: Node | undefined = symbol.declarations[0]?.resolve();
    while (node && !isImport(node) && !ts.isExportDeclaration(node) && !ts.isSourceFile(node))
      node = node.parent;
    if (node && (isImport(node) || ts.isExportDeclaration(node))) {
      out.push(node);
      if (node.moduleSpecifier) starExports(node.moduleSpecifier);
    }
    symbol = checker.getImmediateAliasedSymbol(symbol);
  }
  return out;
}

/** The expression at exactly `span`, the outermost one there. */
export function expressionAt(file: SourceFile, span: Span): Node | null {
  const visit = (node: Node): Node | null => {
    if (node.end < span[1] || node.pos > span[0]) return null;
    if (node.getStart(file) === span[0] && node.end === span[1] && !ts.isSourceFile(node)) return node;
    return node.forEachChild(visit) ?? null;
  };
  return visit(file);
}


/** Where a declaration comes from: the standard library (`library`), the
 * installed package of that name, its directory under `node_modules`
 * holding a `package.json` that names it (`@types/node`), or the project
 * (`project`). A reviewed entry admits one origin, so an identically spelled
 * declaration from another is no declaration it reviews. */
const origins = new Map<string, Remembered<string>>();
export function declarationOrigin(file: SourceFile, libraryFile: (file: SourceFile) => boolean): string {
  if (libraryFile(file)) return "library";
  const path = realPath(file.fileName);
  return remembered(origins, path, () => originOf(path));
}
export function originOf(path: string): string {
  const parts = path.split(sep);
  const at = parts.lastIndexOf("node_modules");
  const scope = parts[at + 1] ?? "";
  const name = scope.startsWith("@") ? `${scope}/${parts[at + 2] ?? ""}` : scope;
  let origin = "project";
  if (at >= 0 && name) {
    const directory = parts.slice(0, at + 1 + name.split("/").length).join(sep);
    // A directory without a manifest is the project's; a manifest that
    // cannot be read or parsed is no absence.
    const text = orAbsent(readText, join(directory, "package.json"));
    const manifest: Json = text === null ? null : JSON.parse(text);
    if (manifestMember(manifest, "name") === name) origin = name;
  }
  return origin;
}

export interface DeclarationObservations {
  /** Told each definition that is a record written as one: an interface or
   * a type alias read as its declared body, outside a class and a host
   * type (`NamedRecords`, named-record.mts). */
  record?: (declaration: DeclarationIdentity) => void;
  /** Told each value that is a function declaration of the program's
   * sources stating a precondition (`@requires`): its identity, its
   * clauses, and its parameters' names in order, `this` included, where its
   * declaration admits one (synchronous, every parameter a plain required
   * name), else null. The client elaborates the clauses over the value's
   * signature, as the declaration's own module does; with which type
   * invariants of its parameters' and result's types the client reads
   * (`ImportedInvariants`), told also of a declaration of the program's
   * sources stating no clause. */
  requires?: (declaration: DeclarationIdentity, clauses: readonly string[], parameters: readonly string[] | null,
    invariants: ImportedInvariants) => void;
  /** Told each definition the graph reads that states a type invariant
   * (`@invariant`; ARITHMETIC.md, "Type invariants"): a type alias or
   * an interface of the program's sources, without type parameters or merged
   * declarations, its clauses, and the declaration its `@representation`
   * tag names, collected as a dependency, where it states one (null where it
   * states none; the refusal's message where its tags name no one
   * declaration). */
  invariant?: (declaration: DeclarationIdentity, clauses: readonly string[],
    representation: (DeclarationIdentity & { refused?: never }) | null | { refused: string }) => void;
  /** Told each import binding of a listed guard of the compiler API's family
   * (HOST-FAMILIES.md, "Calls"): its local name, its entry, the domain its
   * declared parameter states, the field a node guard tests (the family's
   * tag), and the values of its tag set, the family's constants. */
  hostGuard?: (local: string, entry: GuardEntry, domain: TypeTerm, field: string | null,
    tags: readonly (number | string)[]) => void;
  /** Told each TypeScript error the gate reads while deciding whether a
   * declaration is clean, whether or not it refuses the source: every error
   * TypeScript reports in each file it examines, each once. */
  seen?: (diagnostic: SeenDiagnostic) => void;
  familySelected?: (selection: ReadonlyMap<string, readonly TagValue[]>) => void;
  /** The project's `exactOptionalPropertyTypes` under `strictNullChecks`. */
  exactOptional?: (value: boolean) => void;
  /** Told each user-adopted contract entry applied during declaration collection. */
  contractUsed?: (provenance: import("./user-contracts.mts").ContractProvenance) => void;
}
