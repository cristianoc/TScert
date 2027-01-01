/** Declaration elaboration and transitive type closure: lowers interfaces,
 * classes, type aliases, host families, library specs, and instantiated
 * generic declarations into `TypeDefinition` equations. */
import * as ts from "typescript/unstable/ast";
import type { ClassDeclaration, Identifier, InterfaceDeclaration, Node, SourceFile, TypeAliasDeclaration, TypeNode } from "typescript/unstable/ast";
import type { Span } from "./span.mts";
import { nameOf, isTypeAlias } from "./syntax.mts";
import { classInstance, computedAlias, computedForm, emptyObject, expandMapped, members, oneTerm, signatures, substitute, typeParts, typeTerm, validateAnnotation, type AliasHook, type AwaitedHook, type ComputedHook, type EnumeratedHook, type KeysHook, type ModifiersHook, type RecordHook, type TermScope } from "./type-term.mts";
import { arraySpec, interfaceSpec, mergeMessage, mergeRefusal, type SpecEntry, type SpecLibrary } from "./array-prototype.mts";
import { literalTerm, nonThenable } from "./intrinsics.mts";
import { footprintReading, type FamilyArm, type FamilyTable, type FlatMember, type TagValue } from "./host-families.mts";
import { type BrandPredicate, compilerApiFamily, hostBrands, hostViews, nodeListMembers, readsAsOptionalUnknown, requestReading, tableReading } from "./compiler-api.mts";
import { familyOfFile, isHostFile } from "./family-activation.mts";
import { errorInstance, reviewedErrorMembers } from "./library-globals.mts";
import { bufferDefinition, canvasGetters, canvasSetters, dataViewMethodNames, dataViewPropertyNames, domSetters, definitions as typeDefinitions, namedDefinitions, typeEntry, viewDefinitions, type TypeEntry } from "./library-types.mts";
import { marks, nativeRegExp, reviewedRegExpMembers, type RegExpKeys } from "./regexp.mts";
import type { DeclarationIdentity, PropertyKey, Reference, Region, SourceTypeParameter, TypeDefinition, TypeTerm } from "./declaration-types.mts";
import { withoutMeaning, type ParameterKind } from "./written-applications.mts";
import { type MergedParameter } from "./type-probe.mts";
import { type CallEffect } from "./type-graph.mts";
import { termText } from "./named-record.mts";
import { assertNoBypassedAnnotations, invariantTags, representationTags } from "./bound-annotations.mts";
import type { DeclarationObservations, ExactOptional, LibraryType, TypeDeclaration } from "./declaration-core.mts";

/** Whether `file` is a declaration of the compiler API's installation, the
 * one where the compiler-API contract's tables by name (its branded strings,
 * enums, node list and type roots) apply; another family's installation is
 * read by its own description alone. */
export const compilerApiFile = (file: string): boolean => familyOfFile(file)?.marker === compilerApiFamily.marker;

/** A reference to `library` at `args`, located at `span`. */
export function libraryTerm(library: LibraryType, args: readonly TypeTerm[], span: Span,
    fail: (message: string) => never, record?: RecordHook, alias?: AliasHook): TypeTerm {
  if (library.k === "stated") {
    if (args.length) return fail(`${library.identity.name} is read at the type the library-types spec states, which takes no type arguments`);
    return { k: "reference", args: [], span,
      reference: { name: library.identity.name, span, arguments: [], target: library.identity } };
  }
  if (library.k === "array") {
    const [element] = args;
    if (!element || args.length !== 1) return fail("an array type takes one type argument");
    const array: TypeTerm = { k: "array", presence: library.nodeList ? "dense" : "readable", readonly: library.readonly, element, span };
    // A node list is that array met with the record of its own members.
    return library.nodeList ? { k: "intersection", span, parts: [array, nodeListMembers(span)] } : array;
  }
  if (args.length !== library.parameters) return fail("a mapped library type needs all its type arguments");
  const t = library.template;
  return expandMapped({ ...t, key: substitute(t.key, args), value: substitute(t.value, args),
    ...(t.identity ? { identity: { ...t.identity, object: substitute(t.identity.object, args) } } : {}) }, span, fail, record, alias);
}

/** The arguments of a reference to `library`: at a mapped type's key
 * parameter, the keys `keys` computes where it can (an alias of literals is
 * its literals), otherwise each argument as `read` reads it. */
export function libraryArguments(library: LibraryType, nodes: readonly TypeNode[], read: (node: TypeNode) => TypeTerm,
    keys?: (node: TypeNode) => TypeTerm | null): TypeTerm[] {
  const named: number[] = [];
  const mentions = (t: TypeTerm): void => {
    if (t.k === "parameter") named.push(t.index);
    else if (t.k === "union") t.parts.forEach(mentions);
  };
  if (library.k === "mapped") mentions(library.template.key);
  const out: TypeTerm[] = [];
  for (let i = 0; i < nodes.length; i++) {
    const node = nodes[i];
    if (!node) continue;
    out.push((named.includes(i) ? keys?.(node) : null) ?? read(node));
  }
  return out;
}

/** Whether a type term contains a named binder. */
export function hasBinderTerm(term: TypeTerm): Effects<{ values: "any"; spines: "grow" }, boolean> {
  if (term.k === "binder") return true;
  for (const part of typeParts(term)) if (hasBinderTerm(part)) return true;
  return false;
}

/** A merged interface's body: every part's fields, calls and at most one
 * string index, with no field named twice. The first part's span stands for
 * the whole. */
export function mergeMembers(parts: TypeTerm[], fail: (at: Node, message: string) => never, at: Node): TypeTerm {
  const [first, ...rest] = parts;
  // One declaration of construct signatures only is its constructor type.
  if (first && !rest.length && (first.k === "constructor" || first.k === "intersection")) return first;
  if (!first || first.k !== "object") return fail(at, "an interface body is a record");
  if (!rest.length) return first;
  const fields = [...first.fields];
  let stringIndex = first.stringIndex;
  let numberIndex = first.numberIndex;
  let symbolIndex = first.symbolIndex;
  const calls = [...first.calls];
  const key = (name: PropertyKey) => typeof name === "string" ? name : `[symbol ${name.symbol}]`;
  for (const part of rest) {
    if (part.k !== "object") return fail(at, "an interface body is a record");
    for (const field of part.fields) {
      if (fields.some(f => key(f.name) === key(field.name)))
        fail(at, "a merged interface declares a member twice");
      fields.push(field);
    }
    if (part.stringIndex) {
      if (stringIndex) fail(at, "a merged interface declares two string index signatures");
      stringIndex = part.stringIndex;
    }
    if (part.numberIndex) {
      if (numberIndex) fail(at, "a merged interface declares two number index signatures");
      numberIndex = part.numberIndex;
    }
    if (part.symbolIndex) {
      if (symbolIndex) fail(at, "a merged interface declares two symbol index signatures");
      symbolIndex = part.symbolIndex;
    }
    calls.push(...part.calls);
  }
  return { ...first, fields, stringIndex, ...(numberIndex ? { numberIndex } : {}),
    ...(symbolIndex ? { symbolIndex } : {}), calls };
}

/** A class's instance contract merged with its interfaces' members, as
 * TypeScript merges them: a property both declare is one, of the one type
 * TypeScript requires of both; a method both declare would be overloads,
 * outside the fragment. The class's constructor must establish the whole
 * contract, checked where the class is defined in the checked module; an
 * imported class's constructor is a trusted declaration. */
export function mergedClass(instance: TypeTerm, interfaces: TypeTerm[], fail: (at: Node, message: string) => never,
    at: Node): TypeTerm {
  if (!interfaces.length) return instance;
  if (instance.k !== "object") return fail(at, "a class merged with an interface states no record");
  const key = (name: PropertyKey) => typeof name === "string" ? name : `[symbol ${name.symbol}]`;
  const own = new Set(instance.fields.map(f => key(f.name)));
  const added = interfaces.map(part => {
    if (part.k !== "object") return fail(at, "an interface merged with a class is a record");
    for (const field of part.fields)
      if (own.has(key(field.name)) &&
          (field.type.k === "function" || field.type.k === "scheme" || field.type.k === "intersection"))
        fail(at, "a method a class and an interface merged with it both declare would be overloads, outside the fragment");
    return { ...part, fields: part.fields.filter(f => !own.has(key(f.name))) };
  });
  return mergeMembers([instance, ...added], fail, at);
}

/** Whether a reviewed call effect's frames mention slot 0 (the receiver).
 * A method with such an effect is emitted as a readonly field whose receiver
 * is the interface's own type rather than a host-relative `self` member, so
 * calls pass the receiver directly as slot 0 and keep the receiver-scoped
 * region instead of binding and closing it (`Effect.drop`). */
function effectUsesReceiver(effect: CallEffect | undefined): boolean {
  if (!effect) return false;
  if (effect.preservesPublic === true || effect.publicResult === true) return true;
  const ensures = effect.exits.normal.ensures;
  for (const f of ensures) {
    if (typeof f === "object" && f.operation !== undefined) {
      const p = f.operation.post;
      if (p.freshObject !== undefined || p.freshRegion !== undefined || p.push !== undefined) return true;
    }
  }
  const normal = effect.exits.normal.frame;
  const exc = effect.exits.exceptional.frame;
  for (const f of normal) if (regionPosition(f.region) === 0) return true;
  for (const f of exc) if (regionPosition(f.region) === 0) return true;
  return false;
}

/** The argument position a region is rooted at, by cases over every form of
 * `Region`; a content class and every location are rooted at none. */
function regionPosition(r: Region): number | null {
  if (r === "all" || r === "allFields") return null;
  if ("cls" in r) return null;
  if ("field" in r) return r.field.x;
  if ("fields" in r) return r.fields.x;
  if ("cells" in r) return r.cells.x;
  if ("path" in r) return r.path.x;
  if ("pathFields" in r) return r.pathFields.x;
  if ("pathCells" in r) return r.pathCells.x;
  if ("spine" in r) return r.spine.x;
  if ("elemSpines" in r) return r.elemSpines.x;
  if ("viewBuffer" in r) return r.viewBuffer.x;
  const unhandled: never = r;
  return unhandled;
}

/** A standard library interface through its library-spec entries
 * (`interfaceSpec`): each listed member, read from the one declaration
 * among the merged parts whose text is the reviewed one, a method as a
 * host-relative member (or, where its effect names receiver slot 0, a
 * readonly field taking `selfRef`) and a property as declared. A member the
 * project's library does not declare is left out. */
export function overlaidInterface(node: InterfaceDeclaration, parts: readonly InterfaceDeclaration[],
    entries: readonly SpecEntry[], scopeOf: (part: InterfaceDeclaration) => TermScope,
    identityOf: (node: TypeDeclaration) => DeclarationIdentity,
    symbol: (written: Identifier | ts.PropertyAccessExpression) => number,
    library: (name: string, span: Span) => (args: TypeTerm[]) => TypeTerm,
    selfRef: (span: Span) => TypeTerm): TypeTerm {
  const where = `${identityOf(node).module}#${node.name.text}`;
  const keyText = (member: ts.MethodSignatureDeclaration | ts.PropertySignatureDeclaration,
      source: SourceFile): string =>
    ts.isIdentifier(member.name) ? member.name.text : member.name.getText(source);
  const fields: Extract<TypeTerm, { k: "object" }>["fields"] = [];
  for (const entry of entries) {
    const named = parts.flatMap(part => {
      const source = part.getSourceFile();
      return part.members
        .filter((m): m is ts.MethodSignatureDeclaration | ts.PropertySignatureDeclaration =>
          (ts.isMethodSignatureDeclaration(m) || ts.isPropertySignatureDeclaration(m)) &&
          keyText(m, source) === entry.name)
        .map(member => ({ member, source, part }));
    });
    if (!named.length) continue;
    const found = named.filter(({ member, source }) => member.getText(source).trim() === entry.signature);
    const [only, ...more] = found;
    if (!only || more.length) throw Error(`${where}.${entry.name} is not declared as reviewed: ${entry.signature}`);
    const { member, source, part } = only;
    assertNoBypassedAnnotations(
      [member],
      `${node.name.text}.${entry.name}`,
      entry.meta ? `${entry.meta.file}:${entry.meta.line}` : undefined,
    );
    const scope = scopeOf(part);
    const span: Span = [member.getStart(source), member.end];
    const name = member.name;
    const key: PropertyKey = ts.isComputedPropertyName(name) &&
        (ts.isPropertyAccessExpression(name.expression) || ts.isIdentifier(name.expression))
      ? { symbol: symbol(name.expression) } : entry.name;
    if (ts.isPropertySignatureDeclaration(member)) {
      if (!member.type || member.postfixToken ||
          member.modifiers?.some(m => m.kind !== ts.SyntaxKind.ReadonlyKeyword))
        throw Error(`${where}.${entry.name} is not a plain property`);
      fields.push({ name: key, optional: false, readonly: !!member.modifiers?.length,
        type: typeTerm(scope, member.type, member), span });
      continue;
    }
    if (!ts.isMethodSignatureDeclaration(member) || !!member.typeParameters?.length || member.postfixToken)
      throw Error(`${where}.${entry.name} is not a plain method`);
    const nameOf = (p: ts.ParameterDeclaration) => ts.isIdentifier(p.name) ? p.name.text : "";
    const parameters = member.parameters.filter(p => !entry.drop?.includes(nameOf(p)));
    const receiverScoped = effectUsesReceiver(entry.effect);
    // The weaker result: `Iterator` at the declared result's one argument.
    let given: TypeTerm | undefined;
    if (entry.resultAs) {
      const declared = member.type;
      const [argument, ...others] = declared && ts.isTypeReferenceNode(declared) ? declared.typeArguments ?? [] : [];
      if (!argument || others.length) throw Error(`${where}.${entry.name} has no element type to state`);
      given = library(entry.resultAs, span)([typeTerm(scope, argument, member), ...(entry.resultAsExtraArgs ?? [])]);
    } else if (entry.resultIsReceiver) {
      if (member.type?.kind !== ts.SyntaxKind.ThisType) throw Error(`${where}.${entry.name} does not return this`);
      given = receiverScoped ? selfRef(span) : { k: "self", span };
    }
    const forms = signatures(scope, parameters, member.type, member, span, false, given);
    if (forms.some(f => f.receiver)) throw Error(`${where}.${entry.name} states its receiver`);
    const receiver: TypeTerm = receiverScoped ? selfRef(span) : { k: "self", span };
    fields.push({ name: key, optional: false, readonly: receiverScoped, span,
      type: oneTerm(forms.map(f => ({ ...f, receiver, effect: entry.effect ?? f.effect })), span) });
  }
  const firstMeta = entries[0]?.meta;
  assertNoBypassedAnnotations(parts, node.name.text, firstMeta ? `${firstMeta.file}:${firstMeta.line}` : undefined);
  return { k: "object", fields, stringIndex: null, calls: [], span: identityOf(node).span };
}

/** The standard library's iterator interfaces ECMA-262 specifies, whose
 * done value `BuiltinIteratorReturn` names. */
const ecmaIterators = ["ArrayIterator", "MapIterator", "SetIterator", "StringIterator", "RegExpStringIterator"];

export type DeclarationInstance = { identity: DeclarationIdentity; args: readonly TypeTerm[]; use: Node | null };

export interface DeclarationElaborationContext {
  lookup: (identifier: Identifier, what: string) => TypeDeclaration;
  /** The parameters without type meaning of the declaration a written name
   * applies (`parameterKinds`). */
  meaningless: (identifier: Identifier) => readonly ParameterKind[];
  computedMembers: (node: TypeDeclaration) => boolean;
  instanceOf: (node: TypeDeclaration, args: readonly TypeTerm[], use: Node | null, span: Span) => TypeTerm;
  instantiate: (owner: string, node: Node, args: readonly TypeTerm[], use: Node | null) => (part: TypeNode) => TypeTerm;
  isLibrary: (node: Node) => boolean;
  computedMethod: (ownerId: DeclarationIdentity, member: ts.MethodSignatureDeclaration, memberSpan: Span) => TypeTerm | null;
  recordApplication: (owner: string, targetNode: TypeDeclaration, completed: readonly TypeTerm[], use: Node | null, span: Span) => void;
  identityOf: (node: TypeDeclaration) => DeclarationIdentity;
  /** Whether an identity is a branded string of the host (reading rule 5). */
  isBrand: BrandPredicate;
  /** Whether a file is the standard library's (`moduleIds`). */
  libraryFile: (file: SourceFile) => boolean;
  /** Whether a declaration is a host type, whose members are readonly views. */
  hostType: (node: TypeDeclaration) => boolean;
  symbol: (written: Identifier | ts.PropertyAccessExpression) => number;
  literalKey: (written: Identifier | ts.PropertyAccessExpression) => string | null;
  privateName: (name: ts.PrivateIdentifier) => number;
  partners: Map<TypeDeclaration, readonly TypeDeclaration[]>;
  library: (identifier: Identifier, what: string) => LibraryType | null;
  /** A declaration's equation where it is not its declared body. */
  equation: (owner: string, node: TypeDeclaration) => TypeTerm | null;
  /** The standard library interface of this name, such as `Iterator`. */
  libraryInterface: (name: string) => TypeDeclaration;
  /** The native collection iterator over an element type. */
  collectionIterator: (owner: string, element: TypeTerm) => TypeTerm;
  /** A computed type's term (`computed-types.mts`). */
  computed: (owner: string, node: TypeNode, span: Span, read: (node: TypeNode) => TypeTerm) => TypeTerm;
  /** The type alias a reference names, if any. */
  alias: (reference: ts.TypeReferenceNode) => TypeAliasDeclaration | null;
  /** Whether a declaration is a computed type alias. */
  isComputedAlias: (node: Node) => boolean;
  awaited: AwaitedHook;
  /** Whether a reference is a statement (`Effects`), recording that the
   * definition `owner` reads one. */
  stated: (reference: ts.TypeReferenceNode, owner: string) => boolean;
  fresh: (reference: ts.TypeReferenceNode, owner: string) => boolean;
  /** Whether a reference names the verifier's `SafeInt`. */
  safeInt: (reference: ts.TypeReferenceNode) => boolean;
  /** Whether a reference names the verifier's `Dense`. */
  dense: (reference: ts.TypeReferenceNode) => boolean;
  /** The project's `exactOptionalPropertyTypes` under `strictNullChecks`. */
  exactOptional: ExactOptional;
  /** Records `@requires` clauses on function type nodes inside collected declarations. */
  functionRequires: (source: SourceFile, what: string) => TermScope["functionRequires"];
  /** Refuses `@requires` on a type alias whose body is not a function type. */
  checkAliasRequires: (alias: TypeAliasDeclaration, body: TypeNode, what: string) => void;
  /** A mapped type's keys as TypeScript computes them. */
  keys: KeysHook;
  /** Told each definition that is a record written as one (`NamedRecords`). */
  record: (identity: DeclarationIdentity) => void;
  /** Told each declaration read, under its identity: the declaration a
   * type invariant's `@representation` names, a dependency to collect,
   * where it states one (`DeclarationObservations.invariant`). */
  invariant: (node: TypeDeclaration, identity: DeclarationIdentity) => TypeDeclaration | null;
  /** A mapped type over `keyof` as TypeScript resolves it. */
  modifiers: ModifiersHook;
  /** A declaration's type parameters, its merged declarations together. */
  parameters: (declaration: Node) => readonly MergedParameter[];
  /** An application's arguments completed with its defaults. */
  complete: (owner: string, declaration: Node, written: readonly TypeTerm[], use: Node | null, what: string,
    captured?: (parameter: ts.TypeParameterDeclaration) => TypeTerm) => TypeTerm[];
  /** The type an enum's name denotes where a file writes it, or null for a
   * name that is no enum's. */
  enumType: (identifier: Identifier, at: SourceFile, span: Span) => TypeTerm | null;
  /** An enum member's literal type `E.M`, or `typeof E`. */
  enumerated: EnumeratedHook;
  /** The name a type reference reads, a namespace member's included. */
  memberName: (name: ts.EntityName) => Identifier | null;
  /** A host family's table and the run's tag selection, where `node` is a
   * declaration of the family. */
  family: (node: InterfaceDeclaration) => { table: FamilyTable; selection: ReadonlySet<TagValue> } | null;
  /** The promises of the listed node guards the run reads, by their
   * families' markers and their definitions' names: each the tag values of
   * its entry. */
  guardPromises: Map<string, Map<string, readonly TagValue[]>>;
  /** Whether a class declaration is a concrete top-level class of a program
   * module, whose method bodies are checked as part of the program (`classInstance`). */
  ownClass: (node: ts.ClassDeclaration) => boolean;
  /** Active library interface contracts (defaulting to built-in `interfaceSpec`). */
  interfaceSpecs?: ReadonlyMap<string, readonly SpecEntry[]>;
  /** Called for each interface contract entry applied during elaboration. */
  onInterfaceEntry?: (identity: DeclarationIdentity, entry: SpecEntry) => void;
}

export interface DeclarationCollectionContext extends DeclarationElaborationContext {
  /** Told each declaration collected, under its key, before its equation
   * is read: the program's classes are recorded (`externalStatements`). */
  collecting: (node: TypeDeclaration | null, key: string | null) => void;
}

/** Contributions are appended synchronously, including those preceding a refusal. */
export interface ElaboratedDeclaration {
  definitions: TypeDefinition[];
  dependencies: TypeDeclaration[];
}

/** Every declaration reachable from `start`, each once across roots. */
export function collect(start: TypeDeclaration, seen: Set<string>, definitions: TypeDefinition[],
    context: DeclarationCollectionContext, instance?: DeclarationInstance): void {
  const queue: TypeDeclaration[] = [start];
  const output: ElaboratedDeclaration = { definitions, dependencies: queue };
  for (let cursor = 0; cursor < queue.length; cursor++) {
    const node = queue[cursor];
    if (!node) throw Error("missing queued declaration");
    const applied = cursor === 0 ? instance : undefined;
    const identity = applied?.identity ?? context.identityOf(node);
    const key = `${identity.module}#${identity.span[0]}:${identity.span[1]}`;
    if (seen.has(key)) continue;
    seen.add(key);
    context.collecting(node, key);
    elaborateDeclaration(node, identity, key, applied, seen, output, context);
  }
}

/** Read one declaration with its scope hooks and ordered dependency destination. */
export function elaborateDeclaration(node: TypeDeclaration, identity: DeclarationIdentity, key: string,
    applied: DeclarationInstance | undefined, seen: Set<string>, output: ElaboratedDeclaration,
    context: DeclarationElaborationContext): void {
  const { lookup, identityOf, symbol, partners, library, equation } = context;
  const pushDefinition = (def: TypeDefinition): void => { output.definitions.push(def); };
  // A handle stating `@representation R` means its representation: its
  // equation is a reference to `R`, so a value of it is a value of `R`, a
  // cast into it the obligation that the operand is one, and its own
  // members (a brand) are no requirement (ARITHMETIC.md, "Type
  // invariants").
  if (!applied) {
    const represented = context.invariant(node, identity);
    if (represented) {
      output.dependencies.push(represented);
      const target = identityOf(represented);
      const span: Span = identity.span;
      pushDefinition({ declaration: identity, parameters: [], bases: [], expression:
        { k: "reference", reference: { name: target.name, span, arguments: [], target }, args: [], span } });
      return;
    }
  }
  const stated = equation(key, node);
  if (stated) {
    pushDefinition({ declaration: identity, parameters: [], bases: [], expression: stated });
    return;
  }
  const source = node.getSourceFile();
  // Its parameters, its merged declarations together.
  // A block type's captured parameters come first; an own parameter
  // shadows a captured one of its spelling (`lastIndexOf`).
  const parameterNodes = context.parameters(node);
  const parameterNames = parameterNodes.map(parameter => parameter.name.text);
  const capturedNames = parameterNodes.filter(p => p.captured).map(p => p.name.text);
  const ownNames = parameterNames.slice(capturedNames.length);
  if (new Set(ownNames).size !== ownNames.length)
    throw Error(`duplicate binder in ${identity.module}#${identity.name}`);
  // A captured parameter at a reference in the body: this declaration's
  // own position for the same type parameter.
  const capturedHere = (parameter: ts.TypeParameterDeclaration): TypeTerm => {
    let index = -1;
    for (let i = 0; i < parameterNodes.length; i++) {
      const p = parameterNodes[i];
      if (!p) continue;
      const at = p.name.parent;
      if (!!p.captured && !!at && at.pos === parameter.pos && at.end === parameter.end &&
          at.getSourceFile().fileName === parameter.getSourceFile().fileName) {
        index = i;
        break;
      }
    }
    if (index < 0) throw Error(`a type declared in a block closes over ${parameter.name.text}, which ${identity.module}#${identity.name} does not`);
    return { k: "parameter", index, span: [parameter.getStart(parameter.getSourceFile()), parameter.end] };
  };
  const reference = (source: SourceFile, identifier: Identifier, arguments_: readonly TypeNode[], pos: Span,
      read: (part: TypeNode) => TypeTerm,
      base = false, written?: ts.TypeReferenceNode | ts.ExpressionWithTypeArguments): TypeTerm => {
    const what = `${identity.module}#${identifier.text}`;
    const known = library(identifier, what);
    // A base is a declaration whose members are inherited; a library type
    // read at its meaning has none here. A class extending `Array` has
    // instances that are arrays, exotic objects allocated by the library's
    // constructor, which a class's construction (an ordinary allocation)
    // does not give.
    if (known && base)
      throw Error(`extending the standard library's ${identifier.text} is outside the fragment: ` +
        "its instances are what the library's constructor allocates, not an ordinary object a class allocates, " +
        "and its members are read at the library type's meaning, not inherited");
    if (known) return libraryTerm(known, libraryArguments(known, arguments_, read, context.keys), pos,
      message => { throw Error(`${message} in ${identity.module}#${identity.name}`); });
    const targetNode = lookup(identifier, what);
    // `BuiltinIteratorReturn`, the standard library's `intrinsic` alias, is
    // what an iterator of ECMA-262 returns when it is done: the iterators
    // of arrays, maps, sets, strings and `matchAll` complete with
    // CreateIterResultObject(undefined, true), so in their interfaces it
    // is `undefined`, as `strictBuiltinIteratorReturn` reads it. Another
    // interface naming it (Intl's, the DOM's) is another specification's
    // iterator, which this reading does not attribute.
    if (isTypeAlias(targetNode) && targetNode.name.text === "BuiltinIteratorReturn" &&
        context.libraryFile(targetNode.getSourceFile())) {
      const owner = ts.isInterfaceDeclaration(node) ? node.name.text : "";
      if (context.libraryFile(source) && ecmaIterators.includes(owner))
        return { k: "atom", name: "undefined", span: pos };
      throw Error(`BuiltinIteratorReturn in ${identity.module}#${identity.name} is the done value of an iterator ECMA-262 does not specify; only ${ecmaIterators.join(", ")} are read`);
    }
    // An alias TypeScript computes from its parameters is the type it
    // computes at this reference's arguments.
    if (written && ts.isTypeReferenceNode(written) && context.isComputedAlias(targetNode)) return computed(written, pos, read);
    const target = identityOf(targetNode);
    const namesOwnParam = (n: Node): boolean =>
      (ts.isTypeReferenceNode(n) && ts.isIdentifier(n.typeName) && parameterNames.includes(n.typeName.text)) ||
      (n.forEachChild(c => namesOwnParam(c) || undefined) ?? false);
    const instanceUse = written && (!applied || !namesOwnParam(written)) ? written : null;
    const completed = context.complete(key, targetNode, withoutMeaning(arguments_, context.meaningless(identifier),
      (arg, _index) => read(arg), (_arg, message) => { throw Error(message); }), instanceUse,
      `${target.module}#${target.name}`, capturedHere);
    if (applied) context.recordApplication(key, targetNode, completed, instanceUse, pos);
    if (context.computedMembers(targetNode)) {
      if (!instanceUse && !applied) throw Error(`${identifier.text}: computed members need a written type application`);
      return context.instanceOf(targetNode, completed, instanceUse, pos);
    }
    const argSpans: Span[] = [];
    for (const arg of arguments_) argSpans.push([arg.getStart(source), arg.end]);
    const edge: Reference = { name: identifier.text, span: pos, arguments: argSpans, target };
    output.dependencies.push(targetNode);
    return { k: "reference", reference: edge, args: completed, span: pos };
  };
  // Each declaration part is read in its own file, which its spans index.
  let body: TypeNode | undefined;
  if (isTypeAlias(node)) {
    body = node.type;
    while (ts.isParenthesizedTypeNode(body)) body = body.type;
    context.checkAliasRequires(node, body, `${identity.module}#${identity.name}`);
  }
  // A declaration's own parameters are positional: a computed type that
  // reaches a function's binder has no reading in its equation.
  const computed: ComputedHook = (part, pos, read) => {
    const term = applied ? context.instantiate(key, node, applied.args, applied.use)(part) : context.computed(key, part, pos, read);
    if (hasBinderTerm(term))
      throw Error(`${computedForm(part) ?? "a computed alias"} reaches a function's type parameter in ${identity.module}#${identity.name}`);
    return term;
  };
  // A part of a merged interface binds a prefix of the declaration's
  // parameters, by position: its members are read with only those.
  const scopeOf = (source: SourceFile, names: readonly string[] = parameterNames): TermScope => {
    const functionRequires = context.functionRequires(source, `${identity.module}#${identity.name}`);
    const exactOptional = context.exactOptional.exactOptional;
    const statedHook: NonNullable<TermScope["stated"]> = part => context.stated(part, key);
    const freshHook: NonNullable<TermScope["fresh"]> = part => context.fresh(part, key);
    const computedMethodHook: NonNullable<TermScope["computedMethod"]> = (member, memberSpan) => context.computedMethod(identity, member, memberSpan);
    const failHook: TermScope["fail"] = (_node, message) => { throw Error(`${message} in ${identity.module}#${identity.name}`); };
    const namedHook: TermScope["named"] = (part, pos, read) => {
      const name = context.memberName(part.typeName);
      if (!name) throw Error(`a qualified type reference in ${identity.module}#${identity.name}`);
      const own = ts.isIdentifier(part.typeName) && names.includes(name.text);
      const enumType = own ? null : context.enumType(name, source, pos);
      if (enumType) {
        if (part.typeArguments?.length) throw Error(`an enum type takes no type arguments: ${name.text}`);
        return enumType;
      }
      const index = own ? names.lastIndexOf(name.text) : -1;
      if (index < 0) return reference(source, name, part.typeArguments ?? [], pos, read, false, part);
      if (part.typeArguments?.length)
        throw Error(`type parameter applied as constructor: ${name.text}`);
      return applied?.args[index] ?? { k: "parameter", index, span: pos };
    };
    return {
      source,
      annotation: false,
      ...(exactOptional === undefined ? {} : { exactOptional }),
      awaited: context.awaited,
      stated: statedHook,
      fresh: freshHook,
      safeInt: context.safeInt,
      dense: context.dense,
      ...(functionRequires === undefined ? {} : { functionRequires }),
      ...(body === undefined ? {} : { body }),
      symbol,
      literalKey: context.literalKey,
      privateName: context.privateName,
      keys: context.keys,
      modifiers: context.modifiers,
      computed,
      computedMethod: computedMethodHook,
      enumerated: context.enumerated,
      fail: failHook,
      named: namedHook,
    };
  };
  const scope = scopeOf(source);
  const parts = partners.get(node) ?? [node];
  const partScope = (part: TypeDeclaration): TermScope =>
    scopeOf(part.getSourceFile(), [...capturedNames, ...(part.typeParameters ?? []).map(parameter => parameter.name.text)]);
  // A bound or default is read in the scope of the declaration stating it.
  const statedIn = (at: { part: TypeDeclaration; type: TypeNode | undefined }): TypeTerm | null =>
    at.type ? typeTerm(partScope(at.part), at.type) : null;
  let sawDefault = false;
  const parameters: TypeDefinition["parameters"] = [];
  if (!applied) {
    for (let index = 0; index < parameterNodes.length; index++) {
      const parameter = parameterNodes[index];
      if (!parameter) continue;
      if (sawDefault && !parameter.default)
        throw Error(`required type parameter after default in ${identity.module}#${identity.name}`);
      sawDefault ||= !!parameter.default;
      const own = (parameter.captured ? undefined : node.typeParameters?.[index - capturedNames.length]) ??
        parameter.name.parent;
      const parameterSpan: Span = [own.getStart(own.getSourceFile()), own.end];
      parameters.push({ name: parameter.name.text, span: parameterSpan, defaulted: !!parameter.default });
    }
  }
  // An alias TypeScript computes from its parameters has no equation: its
  // definition states its parameters and defaults.
  // (A predicate's false branch would narrow `node` to no alias.)
  const computedEquation: boolean = computedAlias(node, context.alias, new Set(), context.isLibrary);
  if (computedEquation || (!applied && context.computedMembers(node))) {
    pushDefinition({ declaration: identity, parameters, bases: [], expression: null });
    return;
  }
  // A standard library interface read through the library spec: only its listed
  // members, and no base.
  const activeInterfaces = context.interfaceSpecs ?? interfaceSpec;
  const overlaid = ts.isInterfaceDeclaration(node) && parts.every(part => context.libraryFile(part.getSourceFile()))
    ? activeInterfaces.get(node.name.text) : undefined;
  if (overlaid && ts.isInterfaceDeclaration(node)) {
    for (const entry of overlaid) context.onInterfaceEntry?.(identity, entry);
    pushDefinition({ declaration: identity, parameters, bases: [],
      expression: overlaidInterface(node, parts.filter(ts.isInterfaceDeclaration), overlaid, partScope,
        identityOf, symbol, (name, span) => {
        if (name === "NativeIterator") return ([element]: TypeTerm[]): TypeTerm => {
          if (!element) throw Error("a collection iterator states its element");
          return context.collectionIterator(key, element);
        };
        const target = context.libraryInterface(name);
        output.dependencies.push(target);
        return (args: TypeTerm[]): TypeTerm => ({ k: "reference", span,
          args: context.complete(key, target, args, null, name),
          reference: { name, span, arguments: args.map(() => span), target: identityOf(target) } });
      }, (span: Span): TypeTerm => ({ k: "reference", span,
        args: parameterNodes.map((_, index): TypeTerm => applied?.args[index] ?? { k: "parameter", index, span }),
        reference: { name: node.name.text, span, arguments: parameterNodes.map(() => span), target: identity } })) });
    return;
  }
  // A host class, and a host interface the contract names a view for, is
  // read through its named view (reading rule 4): the members the contract
  // lists, each as its reviewed text declares it.
  const named = compilerApiFile(source.fileName) ? hostViews.find(v => v.owner === node.name?.text) : undefined;
  const view = ts.isClassDeclaration(node) && compilerApiFile(source.fileName) ? named?.members ?? []
    : ts.isInterfaceDeclaration(node) ? named?.members ?? null : null;
  if (view && (ts.isClassDeclaration(node) || ts.isInterfaceDeclaration(node)))
    for (const entry of view)
      if (!parts.some(part => (ts.isClassDeclaration(part) || ts.isInterfaceDeclaration(part)) &&
          part.members.some((m: Node) => m.getText(part.getSourceFile()).trim() === entry.text)))
        throw Error(`${node.name?.text}.${entry.name} is not declared as reviewed: ${entry.text}`);
  const admitted = (member: Node): boolean =>
    !view || view.some(entry => member.getText(member.getSourceFile()).trim() === entry.text);
  // A view is the whole shape: no declaration outside the audited
  // installation merges into it, and it inherits nothing.
  if ((view || context.hostType(node)) && parts.some(part => !isHostFile(part.getSourceFile().fileName)))
    throw Error(`a declaration merged into the host type ${node.name?.text} outside the audited installation is refused: the installation's declarations are its whole shape (COMPILER-API.md, reading rules 1 and 4)`);
  // A declaration of a host family (HOST-FAMILIES.md, "The family
  // contract"): one whose tag is a set of literals, or a generic one, is
  // its flattened members with the family's marker; one whose tag is no
  // set of literals keeps its identity and is read as the union of the
  // arms the run's selection keeps, the residual last.
  const familyReading = ts.isInterfaceDeclaration(node) ? context.family(node) : null;
  if (familyReading && ts.isInterfaceDeclaration(node)) {
    const { table, selection } = familyReading;
    const marker = table.description.marker;
    const span: Span = [node.getStart(source), node.end];
    const tagTerm = (values: readonly TagValue[]): TypeTerm => {
      const parts = values.map(v => literalTerm(v, span));
      const [only] = parts;
      return only && parts.length === 1 ? only : { k: "union", parts, span };
    };
    // A flattened member, read in its owner's scope, as a host type's
    // member is (reading rules 1, 2 and 5), optional where it is at one of
    // the tags `tags` the reading covers; a generic owner's tag parameter
    // is read at `value` where a synthetic shape reads it.
    type Field = Extract<TypeTerm, { k: "object" }>["fields"][number];
    const readMember = (f: FlatMember, tags: readonly TagValue[], value: TagValue | null): Field => {
      const file = f.owner.getSourceFile();
      const names = (f.owner.typeParameters ?? []).map(p => p.name.text);
      const term = members(scopeOf(file, names), f.members, f.owner, [f.owner.getStart(file), f.owner.end], true);
      const [field] = term.k === "object" ? term.fields : [];
      if (term.k !== "object" || !field || term.fields.length !== 1 || term.calls.length || term.stringIndex)
        throw Error(`the family ${marker} reads ${f.owner.name.text}.${f.name} as no one member`);
      const substituted = names.length && value !== null ? substitute(field.type, [literalTerm(value, span)]) : field.type;
      // A method the family states a footprint for, its text reviewed
      // (`familyTable`), is read at it (T3).
      const stated = table.description.footprints.find(m => m.owner === f.owner.name.text && m.member === f.name);
      const type = stated ? footprintReading(stated.kind, substituted) : substituted;
      return { ...field, readonly: true,
        optional: field.optional || table.optional(f, tags) || f.members.some(m => readsAsOptionalUnknown(m)),
        type: hostBrands(type, true, context.isBrand,
          message => { throw Error(`${message} in ${identity.module}#${identity.name}.${f.name}`); }) };
    };
    // A shape's stable members: its property members, required or
    // optional, the stable-member rule names, the tag among them
    // (HOST-FAMILIES.md, "Stable keys").
    const shape = (fields: Field[], stable: readonly string[]): TypeTerm => {
      const keys = fields.flatMap(f => typeof f.name === "string" && stable.includes(f.name) ? [f.name] : []);
      return { k: "object", fields, stringIndex: null, calls: [], span, host: marker, ...(keys.length ? { stable: keys } : {}) };
    };
    const reference = (target: TypeDeclaration, args: TypeTerm[]): TypeTerm => {
      output.dependencies.push(target);
      const id = identityOf(target);
      return { k: "reference", span, args: context.complete(key, target, args, null, `${id.module}#${id.name}`),
        reference: { name: id.name, span, arguments: args.map(() => span), target: id } };
    };
    const synthetic = (name: string): { id: DeclarationIdentity; fresh: boolean; term: TypeTerm } => {
      const id: DeclarationIdentity = { module: `tscert/family/${marker}`, name, span: [0, 0] };
      const key = `${id.module}#${id.name}`;
      const fresh = !seen.has(key);
      seen.add(key);
      return { id, fresh, term: { k: "reference", span, args: [], reference: { name, span, arguments: [], target: id } } };
    };
    // Each method a declaration states is one definition, which every
    // shape stating it required names as a base: one method head, shared
    // by the shapes, whatever other methods a shape overrides. A method a
    // shape states optional, by its declaration or by a correction of the
    // shape's tag, is that shape's own optional member.
    const isMethod = (f: FlatMember): boolean => f.members.every(ts.isMethodSignatureDeclaration);
    const shared = (f: FlatMember, tags: readonly TagValue[]): boolean => isMethod(f) && !table.optional(f, tags);
    const methodBase = (f: FlatMember): TypeTerm => {
      const made = synthetic(`${f.owner.name.text}.${f.name}`);
      if (made.fresh) {
        if (f.owner.typeParameters?.length) throw Error(`the family ${marker} reads no methods of the generic ${f.owner.name.text}`);
        pushDefinition({ declaration: made.id, parameters: [], bases: [], expression: { k: "object",
          fields: [readMember(f, [], null)], stringIndex: null, calls: [], span } });
      }
      return made.term;
    };
    const methodOwners = (methods: readonly FlatMember[]): TypeTerm[] => {
      const owners: TypeTerm[] = [];
      for (let index = 0; index < methods.length; index++) {
        const method = methods[index];
        if (method !== undefined) owners.push(methodBase(method));
      }
      return owners;
    };
    const arm = (a: FamilyArm): TypeTerm => {
      if (a.k === "declaration") return reference(a.declaration, []);
      if (a.k === "generic") {
        const parts: TypeTerm[] = [];
        for (let index = 0; index < a.declarations.length; index++) {
          const g = a.declarations[index];
          if (g !== undefined) parts.push(reference(g, [tagTerm(a.values)]));
        }
        const [only] = parts;
        return only && parts.length === 1 ? only : { k: "intersection", parts, span };
      }
      const made = synthetic(a.name);
      if (made.fresh) {
        const fields: Field[] = [{ name: table.description.tag.field, optional: false, readonly: true, type: tagTerm(a.values), span }];
        const stable: string[] = table.tagStable(a.values) ? [table.description.tag.field] : [];
        const methods: FlatMember[] = [];
        // Every method's definition, in member order, whether or not the
        // residual shares it.
        const written: FlatMember[] = [];
        for (const s of a.fields) {
          const [first] = s.sources;
          // A method some replaced shape states optional is forgotten: the
          // residual relates to the shapes stating it required and to those
          // stating it optional alike.
          if (first && isMethod(first.member) && (s.optional || !shared(first.member, []))) {
            written.push(...s.sources.map(x => x.member));
            continue;
          }
          if (first && shared(first.member, []) &&
              s.sources.every(x => x.member.owner === first.member.owner)) {
            methods.push(first.member);
            written.push(first.member);
            continue;
          }
          const read: Field[] = [];
          for (let index = 0; index < s.sources.length; index++) {
            const source = s.sources[index];
            if (source !== undefined) read.push(readMember(source.member, [source.value], source.value));
          }
          const types: TypeTerm[] = [];
          for (const r of read) if (!types.some(t => termText(t) === termText(r.type))) types.push(r.type);
          const [one] = types;
          if (!one) continue;
          fields.push({ name: s.name, readonly: true, optional: s.optional || read.some(r => r.optional),
            type: types.length === 1 ? one : { k: "union", parts: types, span }, span });
          if (s.sources.every(x => table.stable(x.member))) stable.push(s.name);
        }
        for (const w of written) methodBase(w);
        pushDefinition({ declaration: made.id, parameters: [], bases: methodOwners(methods), expression: shape(fields, stable) });
      }
      return made.term;
    };
    const tag = table.tagOf(node);
    if (tag.k === "open") {
      const arms = table.arms(node, selection);
      const union = (selected: readonly FamilyArm[]): TypeTerm => {
        // `arm` defines the arms it reads, a call stating no effect: the
        // parts are collected by index (SOURCE-REWRITES.md, "Headings
        // collected by index around a cached file-system read").
        const parts: TypeTerm[] = [];
        for (let index = 0; index < selected.length; index++) {
          const selectedArm = selected[index];
          if (selectedArm !== undefined) parts.push(arm(selectedArm));
        }
        const [only] = parts;
        return only && parts.length === 1 ? only : parts.length ? { k: "union", parts, span } : { k: "atom", name: "never", span };
      };
      pushDefinition({ declaration: identity, parameters, bases: [], expression: union(arms) });
      // A listed node guard's promise, at the family's root: the arms
      // whose tags meet the guard's set (HOST-FAMILIES.md, "Guards as
      // values").
      const promised = node.name.text === table.description.root.name ? context.guardPromises.get(marker) : undefined;
      if (promised)
        for (const [name, values] of promised) {
          const made = synthetic(name);
          if (!made.fresh) continue;
          const armValues = (a: FamilyArm): readonly TagValue[] =>
            a.k === "declaration" ? table.tagsOf(a.declaration) : a.values;
          const matchingArms: FamilyArm[] = [];
          for (const a of arms) {
            if (armValues(a).some(v => values.includes(v))) matchingArms.push(a);
          }
          pushDefinition({ declaration: made.id, parameters: [], bases: [],
            expression: union(matchingArms) });
        }
    } else {
      // Optional where it is at any tag the declaration's values can have:
      // a generic declaration's every application, a literal set's every tag.
      const tags = table.tagsOf(node);
      const flat = table.flatten(node);
      // Every method's definition is written, whether or not this reading
      // shares it, so readings that differ only by corrections number their
      // definitions alike.
      for (const f of flat) if (isMethod(f)) methodBase(f);
      const sharedMethods: FlatMember[] = [];
      const ownFields: Field[] = [];
      const stableNames: string[] = [];
      for (const f of flat) {
        if (shared(f, tags)) {
          sharedMethods.push(f);
        } else {
          ownFields.push(readMember(f, tags, null));
          if (!isMethod(f) && table.stable(f)) stableNames.push(f.name);
        }
      }
      pushDefinition({ declaration: identity, parameters, bases: methodOwners(sharedMethods),
        expression: shape(ownFields, stableNames) });
    }
    return;
  }
  const admittedElements = (list: readonly ts.TypeElement[]): ts.TypeElement[] => {
    const out: ts.TypeElement[] = [];
    for (const m of list) if (admitted(m)) out.push(m);
    return out;
  };
  let expression: TypeTerm;
  if (isTypeAlias(node)) {
    expression = typeTerm(scope, node.type);
  } else if (ts.isClassDeclaration(node)) {
    const mergedIfaces: TypeTerm[] = [];
    for (const part of parts) {
      if (part === node || !ts.isInterfaceDeclaration(part)) continue;
      const file = part.getSourceFile();
      mergedIfaces.push(members(scopeOf(file), admittedElements(part.members), part, [part.getStart(file), part.end], true));
    }
    expression = mergedClass(classInstance(scope, node, [node.getStart(source), node.end], admitted, context.ownClass(node)),
      mergedIfaces, (at, message) => scope.fail(at, message), node);
  } else {
    const ifaceParts: TypeTerm[] = [];
    for (const part of parts) {
      const file = part.getSourceFile();
      if (!ts.isInterfaceDeclaration(part)) return scope.fail(part, "a declaration merged with an interface is not one");
      ifaceParts.push(members(partScope(part), admittedElements(part.members), part,
        [part.getStart(file), part.end], true));
    }
    expression = mergeMembers(ifaceParts, (at, message) => scope.fail(at, message), node);
  }
  // A host type's members are readonly views, whether or not they are
  // declared `readonly` (COMPILER-API.md, reading rule 1): a client write
  // to one is refused, and a test of one narrows as an invariant field's.
  // A member whose reads give no one value for a node's life is no member
  // of the host type's shape (the active family description's `omitted`,
  // declared as reviewed): every read of it, in any form, is a read of a
  // member the type does not state, and no structural type requiring it
  // admits a value of the host type.
  if (context.hostType(node) && expression.k === "object") {
    const omitted: { name: string; text: string }[] = [];
    if (ts.isInterfaceDeclaration(node)) {
      for (const m of familyOfFile(node.getSourceFile().fileName)?.omitted ?? []) {
        if (m.owner === node.name.text) omitted.push({ name: m.member, text: m.text });
      }
    }
    for (const entry of omitted) {
      const declared: ts.TypeElement[] = [];
      for (const part of parts) {
        if (!ts.isInterfaceDeclaration(part)) continue;
        for (const m of part.members) {
          const mName = nameOf(m);
          if (mName && ts.isIdentifier(mName) && mName.text === entry.name) declared.push(m);
        }
      }
      if (declared.length !== 1 || declared.some(m => m.getText(m.getSourceFile()).trim() !== entry.text))
        throw Error(`${node.name?.text}.${entry.name} is not declared as reviewed: ${entry.text}`);
    }
    // A member declared `any` states nothing (reading rule 2): an optional
    // member of type `unknown`, as the brands (`_expressionBrand: any`),
    // which no runtime node owns, are read.
    const anyMembers = new Set<string>();
    for (const part of parts) {
      if (!ts.isInterfaceDeclaration(part) && !ts.isClassDeclaration(part)) continue;
      for (const m of part.members) {
        const mName = nameOf(m);
        if (mName && ts.isIdentifier(mName) && readsAsOptionalUnknown(m)) anyMembers.add(mName.text);
      }
    }
    // The host produces each member: a branded string there is read as a
    // string, and one the client would produce refused (reading rule 5).
    // A view's methods are the sync API's requests, read at their
    // statement (T6, `requestReading`).
    const request = (f: { name: PropertyKey }): boolean => {
      const members = named?.members.filter(m => m.name === f.name) ?? [];
      return members.length > 0 && members.every(m => m.request === true);
    };
    const fresh = (f: { name: PropertyKey }): boolean =>
      !!named && named.members.some(m => m.name === f.name && m.fresh === true);
    // A symbol table's key is a string the package produced (`tableReading`).
    const table = (f: { name: PropertyKey }): boolean =>
      !!named && named.members.some(m => m.name === f.name && m.table === true);
    const libraryMap = (id: DeclarationIdentity): boolean =>
      id.module.startsWith("typescript/lib/") && id.name === "ReadonlyMap";
    const hostFields: Extract<TypeTerm, { k: "object" }>["fields"] = [];
    for (const f of expression.fields) {
      if (omitted.some(m => m.name === f.name)) continue;
      const keyName = typeof f.name === "string" ? f.name : `[symbol ${f.name.symbol}]`;
      const fail = (message: string): never => { throw Error(`${message} in ${identity.module}#${identity.name}.${keyName}`); };
      const read = table(f) ? tableReading(f.type, libraryMap, context.isBrand, fail) : f.type;
      hostFields.push({ ...f, readonly: true, optional: f.optional || (typeof f.name === "string" && anyMembers.has(f.name)),
        type: hostBrands(request(f) ? requestReading(read, fresh(f)) : read, true, context.isBrand, fail) });
    }
    expression = { ...expression, fields: hostFields };
  }
  // Native promise observation uses PromiseResolve's constructor equality
  // fast path. Its standard constructor and methods are inherited, and a
  // promise owns none of those keys. The ordinary prototype/own-key
  // contracts preserve this requirement through structural writable aliases.
  if (parts.some(part => ts.isInterfaceDeclaration(part) && part.name.text === "Promise" &&
      context.libraryFile(part.getSourceFile()))) {
    if (parts.some(part => !context.libraryFile(part.getSourceFile())))
      scope.fail(node, "a source augmentation of native Promise is outside the fragment: native factories must meet the built-in reviewed Promise contract");
    if (expression.k !== "object" || expression.prototype || expression.stringIndex ||
        expression.numberIndex || expression.symbolIndex || expression.calls.length)
      throw Error("the native Promise declaration must be an ordinary interface");
    const span = expression.span;
    const payload: TypeTerm = { k: "binder", name: "NativePayload", span };
    const promiseAt = (arg: TypeTerm): TypeTerm => ({ k: "reference", args: [arg], span,
      reference: { name: "Promise", span, arguments: [span], target: identity } });
    // catch and finally forward a fulfilled input by resolving a fresh
    // promise. The receiver's payload must therefore stay non-thenable.
    // The payload binder belongs to the callable, preserving covariance of
    // Promise itself and requiring the bound at every actual receiver.
    // `then` and `catch` resolve their callbacks' results: a native
    // promise is adopted through its standard `then`, and any other value
    // fulfills the result. A `PromiseLike` there is read as the native
    // promise, which a source thenable is not; elsewhere it stays the
    // structural record it is declared.
    const assimilated = (type: TypeTerm): TypeTerm => {
      if (type.k === "union") {
        const nextParts: TypeTerm[] = [];
        for (const p of type.parts) nextParts.push(assimilated(p));
        return { ...type, parts: nextParts };
      }
      if (type.k === "reference" && type.reference.name === "PromiseLike" &&
          /typescript\/lib\//.test(type.reference.target.module) && type.args.length === 1) {
        const arg0 = type.args[0];
        if (arg0) return promiseAt(arg0);
      }
      return type;
    };
    const callbackResults = (type: TypeTerm): TypeTerm => {
      if (type.k === "union") {
        const nextParts: TypeTerm[] = [];
        for (const p of type.parts) nextParts.push(callbackResults(p));
        return { ...type, parts: nextParts };
      }
      if (type.k === "function") return { ...type, result: assimilated(type.result) };
      return type;
    };
    const resolving = (type: TypeTerm): TypeTerm => {
      if (type.k === "scheme") {
        const nextSigs: Extract<TypeTerm, { k: "scheme" }>["signatures"] = [];
        for (const sig of type.signatures) {
          if (sig.k === "function") {
            const nextParams: TypeTerm[] = [];
            for (const p of sig.params) nextParams.push(callbackResults(p));
            nextSigs.push({ ...sig, params: nextParams });
          } else nextSigs.push(sig);
        }
        return { ...type, signatures: nextSigs };
      }
      if (type.k === "function") {
        const nextParams: TypeTerm[] = [];
        for (const p of type.params) nextParams.push(callbackResults(p));
        return { ...type, params: nextParams };
      }
      return type;
    };
    type NativeField = Extract<TypeTerm, { k: "object" }>["fields"][number];
    const nativeFields: NativeField[] = [];
    for (const declared of expression.fields) {
      const field: NativeField = declared.name === "then" || declared.name === "catch"
        ? { ...declared, type: resolving(declared.type) } : declared;
      if (field.name !== "catch" && field.name !== "finally") {
        nativeFields.push(field);
        continue;
      }
      const type = field.type;
      const binders = type.k === "scheme" ? type.binders : [];
      const rawSigs = type.k === "scheme" ? type.signatures : type.k === "function" ? [type] : [];
      const signatures: Extract<TypeTerm, { k: "function" }>[] = [];
      for (const sig of rawSigs) if (sig.k === "function") signatures.push(sig);
      if (!signatures.length || parameters.length !== 1)
        throw Error(`the native Promise.${field.name} declaration has an unsupported signature`);
      const receiver = promiseAt(payload);
      // finally assimilates the cleanup result even though its public
      // declaration discards that result. Native cleanup promises use the
      // constructor fast path; other results must be stably non-thenable.
      const amended: Extract<TypeTerm, { k: "scheme" }>["signatures"] = [];
      for (const sig of signatures) {
        let callbacks = 0;
        const cleanup = (t: TypeTerm): TypeTerm => {
          if (t.k === "union") {
            const nextParts: TypeTerm[] = [];
            for (const p of t.parts) nextParts.push(cleanup(p));
            return { ...t, parts: nextParts };
          }
          if (t.k === "atom" && (t.name === "undefined" || t.name === "null")) return t;
          if (t.k !== "function" || t.params.length || t.rest ||
              t.receiver || t.result.k !== "atom" || t.result.name !== "void")
            throw Error("the native Promise.finally cleanup parameter has an unsupported signature");
          callbacks++;
          return { ...t, result: { k: "union", span,
            parts: [nonThenable, promiseAt({ k: "atom", name: "unknown", span })] } };
        };
        let params: TypeTerm[];
        if (field.name === "finally") {
          params = [];
          for (const p of sig.params) params.push(cleanup(p));
        } else {
          params = sig.params;
        }
        if (field.name === "finally" && (params.length !== 1 || callbacks !== 1))
          throw Error("the native Promise.finally declaration must take one optional cleanup callback");
        amended.push({ ...sig, receiver, params, result: substitute(sig.result, [payload]) });
      }
      const updated: TypeTerm = { k: "scheme", span: type.span,
        binders: [...binders, { name: "NativePayload", bound: null, resolution: null, default: null, span }],
        signatures: amended };
      nativeFields.push({ ...field, readonly: true, type: updated });
    }
    // Method members already describe lookup along the receiver's prototype
    // chain. Keep their host-relative contracts on the receiver; the
    // prototype slots state presence and prohibit own replacements.
    const isMethod = (type: TypeTerm): boolean =>
      (type.k === "scheme" && type.signatures.every(signature =>
        signature.k === "function" && signature.receiver?.k === "self")) ||
      (type.k === "function" && type.receiver?.k === "self") ||
      (type.k === "intersection" && type.parts.every(isMethod));
    const methods: NativeField[] = [];
    const protoFields: NativeField[] = [];
    for (const field of nativeFields) {
      if (isMethod(field.type)) {
        methods.push(field);
        protoFields.push({ ...field, readonly: true, type: { k: "atom", name: "unknown", span } });
      } else {
        protoFields.push(field);
      }
    }
    protoFields.push({ name: "constructor", optional: false, readonly: true,
      type: { k: "atom", name: "unknown", span }, span });
    expression = { ...expression, fields: methods,
      prototype: { ...expression, fields: protoFields } };
  }
  // A class's `implements` clauses are obligations on the class, not part of
  // its instance type; the class it extends is a base of that type, as an
  // interface's are.
  const bases: TypeTerm[] = [];
  if (!view) {
    for (const part of parts) {
      if (!ts.isInterfaceDeclaration(part) && !ts.isClassDeclaration(part)) continue;
      const file = part.getSourceFile();
      const scope = partScope(part);
      const read = (t: TypeNode): TypeTerm => typeTerm(scope, t);
      for (const clause of part.heritageClauses ?? []) {
        if (ts.isClassDeclaration(part) && clause.token === ts.SyntaxKind.ImplementsKeyword) continue;
        if (clause.token !== ts.SyntaxKind.ExtendsKeyword)
          throw Error(`unsupported heritage in ${identity.module}#${identity.name}`);
        for (const base of clause.types) {
          if (!ts.isIdentifier(base.expression))
            throw Error(`qualified heritage in ${identity.module}#${identity.name}`);
          // A class extending the standard `Error` is, beside its own
          // members, what `Error` constructs (SOURCE-ELABORATION.md, a
          // class extending `Error`).
          if (ts.isClassDeclaration(part) && base.expression.text === "Error" && !base.typeArguments?.length &&
              context.libraryFile(lookup(base.expression, `${identity.module}#Error`).getSourceFile()))
            bases.push(errorInstance([base.getStart(file), base.end]));
          else
            bases.push(reference(file, base.expression, base.typeArguments ?? [],
              [base.getStart(file), base.end], read, true, base));
        }
      }
    }
  }
  pushDefinition({ declaration: identity, parameters, bases, expression });
  // A record written as one: an interface or an alias read as its declared
  // body, outside a class, a host type and a view; or an alias of a named
  // type, whose shape is that type's.
  if (!view && !context.hostType(node) && !parts.some(ts.isClassDeclaration) &&
      ((expression.k === "object" && !expression.prototype && !expression.host && !expression.view) ||
        (isTypeAlias(node) && expression.k === "reference")))
    context.record(identity);
}

