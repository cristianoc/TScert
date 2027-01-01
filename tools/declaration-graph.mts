/** The declaration graph of one source file's types. TypeScript's checker,
 * under the file's configured project, decides which declaration every name
 * denotes: imports, reexports, package entries, `paths`, links and globals
 * resolve exactly as the compiler resolves them. This module turns each
 * declaration reached into a source equation, or refuses a form the fragment
 * cannot state; a refusal never drops a declaration. */
import { basename, dirname, join, relative, resolve, sep } from "node:path";
import { DiagnosticCategory, ElementFlags, SignatureKind, SymbolFlags, TypeFlags, TypePredicateKind, isIntersectionType, isNumberLiteralType, isStringLiteralType, isTupleType, isTypeParameter, isTypeReference, isUnionType, type Checker, type DocumentIdentifier, type Program, type Project, type Signature, type Symbol as CompilerSymbol, type Type } from "typescript/unstable/sync";
import * as ts from "typescript/unstable/ast";
import type { ClassDeclaration, ExportDeclaration, FunctionDeclaration, Identifier, ImportDeclaration, InterfaceDeclaration, Node, SourceFile, TypeAliasDeclaration, TypeNode } from "typescript/unstable/ast";
// declaration-types.mts declares the declaration document this module writes, which the Fragment carries and Lean's EquationLowering reads.
// type-term.mts is the one reading of TypeScript type syntax as a source type term, which every declaration body here is read with.
// computed-types.mts states a type TypeScript computes (`typeof`, `keyof`, `T[K]`, template literals) as the equivalent source term, or refuses it.
// array-prototype.mts holds the reviewed contracts of the built-in prototypes, the only members of `Array.prototype` and the primitive prototypes this reader admits.
// intrinsics.mts declares the intrinsics this reader lists among the client's values: the trusted steps async functions, loops, spreads and patterns lower to.
// library-globals.mts is the audited library spec of the standard library's globals, the only global values this reader admits, at the signatures it states.
import { auditedOpenReadKeys, receiverOpenReadKeys } from "./host-operations.mts";
import type { Span } from "./span.mts";
import { childOf, childrenOf, nameOf, isImport, isTypeAlias, namedAccess } from "./syntax.mts";
import { certifiableConstFunctionStmt, wildcardReadings, classInstance, isAmbientClass, computedAlias, emptyObject, literalDefaultName, computedForm, deferredOf, expandMapped, mapped, mapTypeParts, typeParts, members, numericKey, oneTerm, overloadTerm, optionalTerm, reduceLiteralIntersection, restPositions, restTerm, signature, signatures, statedResult, substitute,
  typeTerm, validateAnnotation, visitType, WITHIN_PLACE, FRESH_PLACE, type AwaitedHook, type ComputedHook, type EnumeratedHook, type KeysHook, type Mapped, type MappedMember, type MappedTransform,
  type AliasHook, type ModifiersHook, type RecordHook, type TermScope } from "./type-term.mts";
import { arrayPrototype, arraySpec, demandedSpecEntries, emptyKeyDemand, functionPrototype, functionPrototypeName, functionSpec, interfaceSpec, mergeKeyDemand, mergeMessage, mergeRefusal, primitiveKinds, primitivePrototype,
  primitivePrototypeName, primitiveSpec, reviewedEntriesFor, collectionIteratorMark, nativeCollectionIterator, nativeCollectionIteratorDefinition, nativeCollectionView, nativeCollectionViewDefinition, type CollectionKind, type KeyDemand, type SpecEntry, splitSeparators, type SpecLibrary, type PrimitiveKind } from "./array-prototype.mts";
import { intrinsics, intrinsicModule, resolutionIntrinsics, resolvableDeclaration, stableDefinition, iterateIteratorName, iterateName, unionIterationName, unionIterationParts, iterateRegExpStringName, iterateSegmentsName, iterateMapName, iterateSetName, iterateStringName,
  iterationIntrinsic, hasPropertyName, openReadIntrinsic, elementAtName, freezeName, byteAtName, byteLengthName, byteSetName, byteSubarrayName, byteFillName, byteCopyWithinName, byteCopyName, nonThenable, restFromIntrinsic, spreadName, enumIntrinsic, enumMembersTerm,
  literalTerm, assertionFailureName, type EnumMemberValue, type EnumReverse } from "./intrinsics.mts";
import { compareTags, familyTable, footprintReading, type FamilyArm, type FamilyDescription, type FamilyGraph, type FamilyTable, type FlatMember, type GuardEntry, type TagValue } from "./host-families.mts";
import { type BrandPredicate, compilerApiFamily, statedGuards, brandedTypes, hostBrands, hostEnums, hostNodeBuilders, hostNodeList, hostTypeRoots, nodeListMembers, hostViews, readsAsOptionalUnknown, requestReading, tableReading } from "./compiler-api.mts";
import { activeFamilies, familyOfFile, familyOfGuard, guardOfExport, importedExport, installationPath, isHostFile, selectionGuard, tagEnumMatches, hostEnumObject } from "./family-activation.mts";
import { errorInstance, reviewedErrorMembers, globalEntry, globalOrigins, globalsSpec, importMetaName, type GlobalEntry, type Stated } from "./library-globals.mts";
import { moduleEntries, moduleObjectDefault, moduleObjectExport, reviewedText, reviewedTexts, type ModuleEntry } from "./library-modules.mts";
import { bufferDefinition, canvasGetters, canvasSetters, dataViewMethodNames, dataViewPropertyNames, domSetters, definitions as typeDefinitions, namedDefinitions, typeEntry, viewDefinitions, type TypeEntry } from "./library-types.mts";
import {
  defaultActiveContracts, provenanceForEntry, verifyPackagePin,
  type ActiveContracts, type CheckedPackagePin,
} from "./user-contracts.mts";
import { literalParts, regexpShape } from "./regexp-shape.mts";
import { dispatchIntrinsic, dispatchName, isDispatchMethod, libraryRegExpNames, libraryRegExpTerm, marks, nativeIterator, nativeIteratorDefinition,
  nativeRegExp, regexpIntrinsicName, reviewedRegExpMembers,
  type RegExpKeys } from "./regexp.mts";
import { computedType, enclosingBinders, evaluateConditionalOnTerm, evaluateLiteralConditional, evaluateTupleNeverConditional, hasObjectExtendsSyntax, inferredTerm, isBareReferenceConditional, isCondExtendsAtom, isInstanceReference, isPrimitiveOrObjectExtendsSyntax, isReferenceInferConditional, isTupleNeverConditional, keyofTerm, literalUnion, projectTerm, type ComputedContext, type ConditionalTargetInfo, type MemberReferenceInfo } from "./computed-types.mts";
import type { DeclarationIdentity, DeclarationDocument, PropertyKey, Reference, Region, SourceTypeParameter, TypeDefinition, TypeRoot, TypeTerm, ValueRoot, WrittenApplication } from "./declaration-types.mts";
import { FRAME_ARGUMENT, literal, parameterKinds, SweepError, sweepErrorSpanOf, withoutMeaning, writtenApplications, type Entity, type ParameterKind, type SweepContext } from "./written-applications.mts";
import { makeProbe, type MergedParameter, type ProbeProgram, type ProbeRequest } from "./type-probe.mts";
import { withConditions, withPromise, footprintEffect, emptyFootprint, emptyEffect, ordinaryEffect, promiseEffect, type CallEffect } from "./type-graph.mts";
import { messageOf, passToolFailure, toolFailureOf } from "./thrown.mts";
// named-record.mts reads a named type's record shape, at which a mapped type read before its definition is expanded.
import { definitionKey, deferredInDocument, elaboratePreconditionWithRecords, identityText, settleDocument, settleTerm, termsText, termText, type NamedRecords, type SettleRecords } from "./named-record.mts";
import { documentHolds } from "./fragment-parts.mts";
import { callbackRequiresTags, closureTags, clauseParameterName, ensuresTags, invariantTags, parameterKept, plainParameter, representationTags, requiresTags, type ImportedInvariants } from "./bound-annotations.mts";
// files.mts makes every file-system failure a tool failure.
import { builtinModule, manifestMember, orAbsent, readText, realPath, remembered, type Remembered } from "./files.mts";
import type { Json } from "./calculus.mts";
// compiler-channel.mts opens and releases the compiler, every request's failure a tool failure.
import { openFrontEndCompiler, releaseCompiler } from "./compiler-channel.mts";
// declaration-session.mts retains a named project's compiler between collections.
import { inDeclarationSession, noteAutomaticCollection } from "./declaration-session.mts";

import {
  DeclarationError, aliasKey, declarationError, declarationOrigin, expressionAt,
  isTypeDeclaration, mergedParameters, moduleIds, refusalAt, statementsOnPath, targetOf,
  type DeclarationObservations, type ExactOptional, type FunctionTerm, type LibraryType, type SeenDiagnostic, type TypeDeclaration,
} from "./declaration-core.mts";
import { hrefRead, selectGlobal, selectImportMeta, type SelectionContext } from "./declaration-globals.mts";
import {
  collect, compilerApiFile, hasBinderTerm, libraryArguments, libraryTerm, mergeMembers, mergedClass, overlaidInterface,
  type DeclarationCollectionContext, type DeclarationElaborationContext, type DeclarationInstance,
} from "./declaration-elaborate.mts";
import {
  compatibilityMappedReadonly, compatibilityReviewed, compatibilityWellKnownSymbol,
  elaborationComputedMembers, elaborationInstanceOf, layoutFree,
  resolutionAliasOf, resolutionClean, resolutionDeclarationOf, resolutionIdentityOf,
  resolutionIsLibraryValue, resolutionLibrary, resolutionLibraryInterface, resolutionLookup,
  resolutionMarkOf, resolutionParametersOf, resolutionPrivateNameOf, resolutionPrivateOf,
  resolutionPromise, resolutionResolveDeclaration, resolutionResolveDeclarations,
  resolutionStatedType, resolutionSymbolOf, resolutionTypeDeclarationsOf, withoutBounds,
  type DeclarationInstanceRequest,
} from "./declaration-resolution.mts";
import {
  appendDocumentDefinitions, closeDeclarations, collectFrom, collectInstances, externalPreconditions, externalStatements,
  finalizeDeclarations, promisedDefinitions, promisedValues, settleDeclarations,
  type DeclarationStart,
} from "./declaration-finalize.mts";
export type { DeclarationObservations, LibraryType, SeenDiagnostic } from "./declaration-core.mts";

/** Whether TypeScript's type is the compiler API's `NodeArray<T>`, which the
 * model reads as a dense readonly array of its elements (COMPILER-API.md,
 * "Node lists in the model"): iterated, spread and indexed as that array. */
const nodeListType = (type: Type): boolean => {
  const symbol = type.getSymbol();
  return symbol?.name === hostNodeList && !!symbol.declarations.length &&
    symbol.declarations.every(d => compilerApiFile(d.resolve()?.getSourceFile().fileName ?? ""));
};

/** The configured project named on a command line: a tsconfig file, or the
 * directory holding one. */
export function tsconfigOf(path: string): string {
  const absolute = resolve(path);
  return absolute.endsWith(".json") ? absolute : join(absolute, "tsconfig.json");
}

/** Open `file` in its configured TypeScript project, which must be strict:
 * `tsconfigPath` when given, read in a declaration session
 * (`declaration-session.mts`), otherwise the project that owns the file, in
 * a compiler of its own. The compiler reads the files on disk; only a probe
 * program (`type-probe.mts`) reads some of them with text of its own, in a
 * snapshot of its own. */
/** The module whose lowering is being made, if one is (`rootedAtModule`). */
let moduleRoot: string | undefined;
/** `run` lowering the module `root`: a named project's collections in it
 * read that project rooted at the module (`inDeclarationSession`). */
export function rootedAtModule<T>(root: string, run: () => T): T {
  const outer = moduleRoot;
  moduleRoot = root;
  try {
    return run();
  } finally {
    moduleRoot = outer;
  }
}
function withProject<T>(file: string, tsconfigPath: string | undefined,
  use: (checker: Checker, client: SourceFile, root: string, program: Program, probe: ProbeProgram, exactOptional: ExactOptional) => T): T {
  if (tsconfigPath === undefined) return withOwnProject(file, use);
  // A named project is opened alone: opening the file as well would load
  // the project the compiler finds for it besides the named one.
  return inDeclarationSession(file, tsconfigPath, (project, probe) => useProject(file, project, () => {}, use, probe),
    moduleRoot);
}

/** `use` over `project` as loaded for `file`: a strict configured project
 * holding the file whose own program has no error, `check`ed further. */
function useProject<T>(file: string, project: Project | undefined, check: (project: Project) => void,
  use: (checker: Checker, client: SourceFile, root: string, program: Program, probe: ProbeProgram, exactOptional: ExactOptional) => T,
  probe: ProbeProgram): T {
  if (!project?.configFileName || !project.compilerOptions.strict)
    throw declarationError([0, 0], `TypeScript did not load a strict tsconfig for ${file}`);
  check(project);
  const client = project.program.getSourceFile(file);
  if (!client) throw declarationError([0, 0], `TypeScript did not load ${file}`);
  // The project itself must load: a type package it names, such as
  // `types: ["node"]`, that is not installed leaves its globals undeclared.
  const broken = project.program.getProgramDiagnostics().find(d => d.category === DiagnosticCategory.Error);
  if (broken) throw declarationError([0, 0], `TypeScript reports an error in the project: ${broken.text}`);
  // The project's `exactOptionalPropertyTypes`, which decides what `-?`
  // makes of an optional field's type; TypeScript applies it, and takes
  // `undefined` from such a field, only under `strictNullChecks`.
  const options = project.compilerOptions;
  const exactOptional: ExactOptional = (options.strictNullChecks ?? options.strict) === true
    ? { exactOptional: options.exactOptionalPropertyTypes === true } : {};
  return use(project.checker, client, dirname(project.configFileName), project.program, probe, exactOptional);
}

/** The project's `exactOptionalPropertyTypes` setting under `strictNullChecks`
 * for `file` under `tsconfigPath`, when `collectDeclarations` does not run. */
export function exactOptionalOf(file: string, tsconfigPath: string | undefined): boolean | undefined {
  return withProject(file, tsconfigPath, (_checker, _client, _root, _program, _probe, exact) => exact.exactOptional);
}

/** `withProject` for the project the compiler finds for `file`, in a
 * compiler opened for it and released after it. */
function withOwnProject<T>(file: string,
  use: (checker: Checker, client: SourceFile, root: string, program: Program, probe: ProbeProgram, exactOptional: ExactOptional) => T): T {
  noteAutomaticCollection();
  const overlay = new Map<string, string>();
  const api = openFrontEndCompiler(dirname(file), overlay);
  // The files the last probe replaced, read from disk again by the next. The
  // compiler keeps an open file's text over its changes: the client, open
  // for the graph's program, is closed for the probes'.
  let replaced: string[] = [];
  let opened = true;
  let config = "";
  // A probe's snapshot is released when the next one is made: the next
  // takes its unchanged files over from it.
  let previous: { dispose(): void } | null = null;
  const probe: ProbeProgram = (files, read) => {
    overlay.clear();
    for (const [name, text] of files) overlay.set(name, text);
    const closeFiles: DocumentIdentifier[] | undefined = opened ? [file] : undefined;
    const snapshot = api.updateSnapshot({ ...(closeFiles ? { closeFiles } : {}),
      openProjects: [config],
      fileChanges: { changed: [...new Set([...replaced, ...files.keys()])] } });
    opened = false;
    replaced = [...files.keys()];
    previous?.dispose();
    previous = snapshot;
    const project = snapshot.getProject(config);
    if (!project) throw Error("TypeScript did not load the probe program");
    return read(project.program, project.checker);
  };
  let thrown: { error: unknown } | null = null;
  try {
    const snapshot = api.updateSnapshot({ openFiles: [file] });
    return useProject(file, snapshot.getDefaultProjectForFile(file), (project) => {
      config = project.configFileName;
    }, use, probe);
  } catch (error) {
    thrown = { error };
    throw error;
  } finally {
    releaseCompiler(api, thrown);
  }
}

/** The primitives among a type's values whose members a read reaches through
 * a wrapper's prototype. */
function primitivesOf(type: Type): PrimitiveKind[] {
  const parts = isUnionType(type) ? type.getTypes() : [type];
  const flags: Record<PrimitiveKind, number> = { string: TypeFlags.StringLike, number: TypeFlags.NumberLike,
    bigint: TypeFlags.BigIntLike, boolean: TypeFlags.BooleanLike };
  return primitiveKinds.filter(kind => parts.some(part => part.flags & flags[kind]));
}

/** Whether a type admits a function: a part with call or construct
 * signatures, or the standard library's `Function` (what `typeof x ===
 * "function"` leaves of `unknown`), or an intersection with one. */
function functionLike(checker: Checker, type: Type): boolean {
  const parts = isUnionType(type) ? type.getTypes() : [type];
  return parts.some(part => isIntersectionType(part) ? part.getTypes().some(t => functionLike(checker, t))
    : checker.getSignaturesOfType(part, SignatureKind.Call).length > 0 ||
      checker.getSignaturesOfType(part, SignatureKind.Construct).length > 0 ||
      part.getSymbol()?.name === "Function");
}

/** Well-known symbol key spelling `[Symbol.<name>]` when written directly as
 * `Symbol.<name>`. */
function symbolPropertyName(node: Node): string | null {
  if (ts.isParenthesizedExpression(node)) return symbolPropertyName(node.expression);
  if (ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.expression) &&
      node.expression.text === "Symbol" && ts.isIdentifier(node.name)) {
    return `[Symbol.${node.name.text}]`;
  }
  return null;
}

/** Property key domain denoted by a computed key's TypeScript type:
 * - string literals contribute their exact names;
 * - numeric and bigint types contribute `numeric` (their `ToString` domain);
 * - any other key type (`string`, `symbol`, template literal, `unknown`, …)
 *   is open. */
function keyDemandOfType(key: Type): KeyDemand {
  const parts = isUnionType(key) ? key.getTypes() : [key];
  const demand = emptyKeyDemand();
  for (const part of parts) {
    if (isStringLiteralType(part)) {
      demand.keys.add(part.value);
    } else if ((part.flags & (TypeFlags.NumberLike | TypeFlags.BigIntLike)) !== 0) {
      demand.numeric = true;
    } else {
      return emptyKeyDemand(true);
    }
  }
  return demand;
}

/** Property key domain demanded by a property or element access expression. */
function memberKeyDemand(checker: Checker, access: Node): KeyDemand | null {
  if (ts.isPropertyAccessExpression(access)) {
    const demand = emptyKeyDemand();
    demand.keys.add(access.name.text);
    return demand;
  }
  if (!ts.isElementAccessExpression(access)) return null;
  const sym = symbolPropertyName(access.argumentExpression);
  if (sym !== null) {
    const demand = emptyKeyDemand();
    demand.keys.add(sym);
    return demand;
  }
  const key = checker.getTypeAtLocation(access.argumentExpression);
  return key ? keyDemandOfType(key) : emptyKeyDemand(true);
}

/** Whether a member access is written: an assignment's or a compound
 * assignment's target, an update's operand, a destructuring assignment's
 * target, a `for...in` or `for...of` head, or `delete`'s operand. */
function writtenMember(access: Node): boolean {
  let at: Node = access;
  while (at.parent && (ts.isParenthesizedExpression(at.parent) || ts.isArrayLiteralExpression(at.parent) ||
      ts.isSpreadElement(at.parent) || ts.isSpreadAssignment(at.parent) ||
      (ts.isPropertyAssignment(at.parent) && at.parent.initializer === at) ||
      ts.isObjectLiteralExpression(at.parent))) at = at.parent;
  const up = at.parent;
  return !!up && ((ts.isBinaryExpression(up) && up.left === at &&
      up.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
      up.operatorToken.kind <= ts.SyntaxKind.LastAssignment) ||
    ((ts.isPrefixUnaryExpression(up) || ts.isPostfixUnaryExpression(up)) &&
      (up.operator === ts.SyntaxKind.PlusPlusToken || up.operator === ts.SyntaxKind.MinusMinusToken)) ||
    ts.isDeleteExpression(up) ||
    ((ts.isForOfStatement(up) || ts.isForInStatement(up)) && up.initializer === at));
}

/** The identifier at exactly `span`, in TypeScript's tree of the client. */
function identifierAt(file: SourceFile, span: Span): Identifier | null {
  const visit = (node: Node): Identifier | null => {
    if (node.end < span[1] || node.pos > span[0]) return null;
    if (ts.isIdentifier(node) && node.getStart(file) === span[0] && node.end === span[1]) return node;
    return node.forEachChild(visit) ?? null;
  };
  return visit(file);
}

/** The outermost type node at exactly `span`. */
function typeNodeAt(file: SourceFile, span: Span): TypeNode | null {
  const visit = (node: Node): TypeNode | null => {
    if (node.end < span[1] || node.pos > span[0]) return null;
    if (ts.isTypeNode(node) && !ts.isExpressionWithTypeArguments(node) && node.getStart(file) === span[0] && node.end === span[1]) return node;
    return node.forEachChild(visit) ?? null;
  };
  return visit(file);
}

/** The computed type (`computedForm`) at exactly `span`, or the application
 * of a computed alias (`computedAlias`) there. */
function computedAt(file: SourceFile, span: Span): TypeNode | null {
  const visit = (node: Node): TypeNode | null => {
    if (node.end < span[1] || node.pos > span[0]) return null;
    if (ts.isTypeNode(node) && !ts.isExpressionWithTypeArguments(node) && (computedForm(node) !== null || ts.isTypeReferenceNode(node) || ts.isMappedTypeNode(node)) &&
        node.getStart(file) === span[0] && node.end === span[1]) return node;
    return node.forEachChild(visit) ?? null;
  };
  return visit(file);
}

/** The class declaration a block of `client` holds at `span`. */
function localClassAt(client: SourceFile, span: Span): ts.ClassDeclaration | undefined {
  let found: ts.ClassDeclaration | undefined;
  const visit = (node: Node): void => {
    if (found || node.end < span[0] || node.pos > span[1]) return;
    if (ts.isClassDeclaration(node) && node.getStart(client) === span[0] && node.end === span[1]) found = node;
    else node.forEachChild(visit);
  };
  client.forEachChild(visit);
  return found;
}

/** The client's named imports: each must name exactly one declaration. */
/** A namespace member the parser found (`namespace-members.mts`): its
 * binding, the export it names, and its occurrences, each by the span of the
 * member read or qualified name and of the member's name. */
export type NamespaceMemberSpans = { local: string; imported: string; specifier: string;
  uses: { span: Span; name: Span; value: boolean; callee: boolean }[] };

/** What the gate reports for a node of the client: the answer TypeScript's
 * reading gives, or the reason it gives none. `ok` decides the arm. */
export type Answered<T> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly refused: string };

/** The type declared in a block a reference names (`blockTypes`): its
 * identity, its own parameters' count and how many have no default, and the
 * spellings of the enclosing type parameters it closes over, outermost
 * first, which come first among its definition's parameters. */
export type BlockType = { computed: boolean; declaration: DeclarationIdentity; required: number; total: number; captured: string[] };

/** The Node built-in module, as `node:` names it without the prefix, whose
 * ambient declaration (`declare module "os"`) holds every one of `nodes`,
 * or is one of them; null where any lies outside such a declaration. */
function nodeOrigin(nodes: readonly Node[]): string | null {
  const origins = nodes.map(node => {
    for (let at: Node | undefined = node; at; at = at.parent)
      if (ts.isModuleDeclaration(at) && ts.isStringLiteral(at.name) && builtinModule(at.name.text))
        return at.name.text.startsWith("node:") ? at.name.text.slice("node:".length) : at.name.text;
    return null;
  });
  const [first] = origins;
  return first !== undefined && first !== null && origins.every(o => o === first) ? first : null;
}

/** The name a value's declarations give it in their module: a function's,
 * a variable's, a class's or a member's own identifier, the same for every
 * declaration; null for any other declaration, a module among them. */
function exportedName(nodes: readonly Node[]): string | null {
  const names = nodes.map(node => {
    const name = ts.isFunctionDeclaration(node) || ts.isVariableDeclaration(node) || ts.isClassDeclaration(node) ||
      ts.isPropertySignatureDeclaration(node) || ts.isMethodSignatureDeclaration(node) ? nameOf(node) : undefined;
    return name && ts.isIdentifier(name) ? name.text : null;
  });
  const [first] = names;
  return first !== undefined && first !== null && names.every(n => n === first) ? first : null;
}

/** The client's imports, each the binding `name` the client reads, the
 * identifier `at` TypeScript resolves to the export, and the span a refusal
 * names: a named import's specifier and its import declaration, a namespace
 * member's first occurrence (`members`). */
function importBindings(client: SourceFile, members: readonly NamespaceMemberSpans[],
    modules: readonly ModuleEntry[]): { name: string; at: Identifier;
  imported: string; specifier: string; span: Span; typeOnly: boolean }[] {
  const named = client.statements.filter((n): n is ImportDeclaration => isImport(n)).flatMap(node => {
    const span: Span = [node.getStart(client), node.end];
    const clause = node.importClause;
    if (!clause || (!clause.name && !clause.namedBindings) || !ts.isStringLiteral(node.moduleSpecifier))
      throw declarationError(span, "only named, default and namespace imports are resolved");
    const specifier = node.moduleSpecifier.text;
    const clauseTypeOnly = clause.phaseModifier === ts.SyntaxKind.TypeKeyword;
    // A default import binds the module's `default` export; one of a
    // module whose default export is its object is read through its
    // members alone (`moduleObjectDefault`).
    const defaulted = clause.name && !moduleObjectDefault(specifier, modules) ? [{ name: clause.name.text, at: clause.name, imported: "default", specifier, span,
      typeOnly: clauseTypeOnly }] : [];
    if (!clause.namedBindings || ts.isNamespaceImport(clause.namedBindings)) return defaulted;
    return [...defaulted, ...clause.namedBindings.elements.flatMap(element => {
      const imported = element.propertyName?.text ?? element.name.text;
      if (moduleObjectExport(specifier, imported) !== null) return [];
      return [{ name: element.name.text, at: element.name, imported, specifier, span,
        typeOnly: clauseTypeOnly || element.isTypeOnly }];
    })];
  });
  const namespaced = members.map(member => {
    const [first] = member.uses;
    const at = first ? identifierAt(client, first.name) : null;
    if (!first || !at) throw declarationError(first?.span ?? [0, 0], `TypeScript namespace member ${member.local} missing`);
    return { name: member.local, at, imported: member.imported, specifier: member.specifier, span: first.span,
      typeOnly: !member.uses.some(u => u.value) };
  });
  return [...named, ...namespaced];
}

/** The equation owner and the nesting depth of external value reads. */
interface DeclarationReading {
  owner: string | null;
  externalReads: number;
}
const emptyDeclarationReading: DeclarationReading = { owner: null, externalReads: 0 };
type ClosureBinders = ReadonlyMap<number, { spelled: string; fresh: string }>;

export interface DeclarationInput {
  tsconfigPath?: string;
  client?: SourceFile;
}

export interface DeclarationPolicy {
  /** The library spec `Array.prototype` is read through; tests vary it. */
  arraySpec?: readonly SpecEntry[];
  /** Unified library and explicitly adopted user contracts consulted by this
   * collection (defaults to TScert's built-in library specs). */
  contracts?: ActiveContracts;
  /** The run's tag selection of a host family, by its marker
   * (HOST-FAMILIES.md, "Residuals"), when an imported module of the run is
   * lowered: the one read of the selection, made by family; otherwise it is
   * computed over the modules the checked file reaches and reported to
   * `familySelected`. */
  familySelection?: (marker: string) => readonly TagValue[] | undefined;
}

export interface RootRequests {
  /** The members the client reads through its namespace imports
   * (`namespace-members.mts`): each joins as a named import of its export
   * would, under its own binding; a call of one whose signatures state a
   * `this` parameter is refused at the call, since it passes the namespace
   * object as the receiver. */
  namespaceMembers?: readonly NamespaceMemberSpans[];
  locals?: readonly Span[];
  /** The client's type-reference names that are neither imported nor its own
   * declarations: each that TypeScript binds to a global declaration becomes
   * a root. A type parameter is not one. */
  globals?: readonly Span[];
  /** The client's value references to names it neither imports nor binds:
   * each that TypeScript binds to a global variable, such as Node's
   * `process` or the standard library's `BigInt`, joins its values, read at
   * the members and call signatures those references select
   * (`selectGlobal`). The first reference locates it. */
  globalValues?: readonly Span[];
  /** The client's references to `import.meta`, each a member read the
   * library spec reads as a call of an intrinsic (`selectImportMeta`), reported
   * through `globalIntrinsic`. */
  importMeta?: readonly Span[];
  /** The names the client's ambient declarations bind, `declare function f`,
   * `declare const x: T`, `declare class C`, one span per name (overloads
   * once): each joins its values at the type its declarations state. */
  ambient?: readonly Span[];
  /** The client's re-exports, each statement's span: module declarations
   * no step runs, each binding the export of its module TypeScript resolves
   * it to, without an error. */
  reexports?: readonly Span[];
  /** The client's import bindings that only omitted code reads (a function
   * the parser reads at its declared signature, or an omitted
   * initialization): no value of the client reads them, so they join no
   * graph. */
  unread?: readonly string[];
  /** The client's code no run reads: each omitted function's body and each
   * statement of the initialization left out. The walks over the client
   * pass over them. */
  omitted?: readonly Span[];
  /** The first construct of the client that reaches the graph, where a
   * declaration merging into `Object` or `Function` is refused. */
  root?: Span;
  /** The client uses arrays: `Array.prototype`'s contract joins the graph
   * (`array-prototype.mts`), at `arrays`, the first array the client writes. */
  arrays?: Span;
  /** The client uses `async`, `await` or `for...of`: the intrinsics that
   * stand for them (`intrinsics.mts`) join its values, located at the first
   * such construct. */
  intrinsics?: { span: Span; names: string[] };
}

export interface BindingRequests {
  /** The client's element keys that are identifiers, `e[k]`: each that
   * TypeScript binds to a `unique symbol` constant joins the symbols and is
   * reported to `symbolKey` with its index. */
  symbolKeys?: readonly Span[];
  /** The client's private names `#x` (a member's, or one a read, a write or
   * a call names): each joins the symbols as the key of the member that
   * declares it and is reported to `privateName` with its index. */
  privateNames?: readonly Span[];
  /** The client's member names of reads `X.y` with `X` an identifier: each
   * that TypeScript binds to a static member of a class the client declares
   * at its top level, `X` naming that class, is reported to `staticMember`
   * with the class's name. */
  staticReads?: readonly Span[];
  /** Identifiers spelling a class of the client by name: `instanceof` right
   * operands, and a class's own name in its body. */
  classTests?: readonly Span[];
  /** `instanceof` right operands naming other values: each whose type
   * TypeScript gives states `[Symbol.hasInstance]`, in a
   * declaration of the program, is reported to `hookTest`. */
  hookTests?: readonly Span[];
  /** Identifiers of the client that may name one of its local bindings: each
   * that TypeScript binds to a value declaration in the client is reported
   * to `bindingRead` with the span of that declaration's name. A shorthand
   * property `{ x }` names the binding its value reads. */
  bindingReads?: readonly Span[];
}

export interface OperationRequests {
  /** The iterables of the client's `for...of` loops: each that TypeScript
   * types as a string, a `Set`, a `Map` or a host collection iterator is
   * reported to `iterable` with the iteration intrinsic that steps it
   * (`iterationIntrinsic`), which then joins the values; one it types as an
   * object with a `[Symbol.iterator]` that is none of these nor an array,
   * with `client`, which runs the iterator protocol, or `client-unclosable`
   * where the iterator's type states no `return`. Any other is left to
   * `%Iterate%`. */
  iterables?: readonly Span[];
  /** Likewise the operands of the client's argument spreads, `f(...x)`: one
   * of these kinds is reported with its spread intrinsic (`spreadName`). */
  spreads?: readonly Span[];
  /** The targets of the client's array pattern rests, each with the number of
   * positions before it: each TypeScript types as no one tuple of required
   * positions is a slice, reported to `restSlice`, and `%RestFrom:k%`
   * (`restFromIntrinsic`) joins the values. */
  restTargets?: readonly { span: Span; index: number }[];
  /** The keys of the client's `k in o` tests: each TypeScript types as other
   * than string literals is reported to `hostIn`, and the intrinsics, among
   * them `%HasProperty%`, which answers such a test, join the values. */
  inKeys?: readonly Span[];
  /** The member names `m` of the client's `o.m.call(…)`, `.apply` and
   * `.bind` targets: each TypeScript resolves to a method is reported to
   * `methodTarget`. */
  receiverTargets?: readonly Span[];
  /** Names the parser lowers specially where they are the standard
   * library's (`Object` of `Object.assign`, the member `call`, `apply` or
   * `bind` of a function): each TypeScript binds to declarations of the
   * standard library alone is reported to `libraryName`. */
  libraryNames?: readonly Span[];
  /** Names the file declares nowhere: each TypeScript binds to the standard
   * library's `var` or function declarations alone, whose read runs no code
   * and cannot throw, is reported to `libraryValue`. */
  libraryValues?: readonly Span[];
  /** The client's element reads `e[k]`: each whose object TypeScript types
   * as arrays, tuples and node lists only and whose key as `number`, or as
   * arrays only and whose key as a number literal under a non-null assertion,
   * is reported to `hostElement`, and the intrinsics, among them
   * `%ElementAt%`, which reads it, join the values. Each whose key is
   * `n.toString()`, of no argument, TypeScript typing `n` as `number` and
   * resolving the call to `Number.prototype.toString`, is reported to
   * `numberKey`. */
  elementReads?: readonly Span[];
  /** The client's reads `e.length`. Each of these and of the element reads
   * whose object TypeScript types as views of bytes only
   * (`library-types.mts`), at a number key for an element, is reported to
   * `byteRead` with the intrinsic reading it, `%ByteAt%` or `%ByteLength%`,
   * which joins the values. */
  lengthReads?: readonly Span[];
  /** The client's two-argument calls `e.subarray(begin, end)`. Each whose
   * receiver TypeScript types as views of bytes only is reported to
   * `byteRead` with `%ByteSubarray%`, which joins the values. */
  subarrayCalls?: readonly Span[];
  /** The client's calls `e.fill(...)`, `e.copyWithin(...)`, and `e.set(...)`.
   * Each whose receiver TypeScript types as views of bytes only is reported to
   * `byteRead` with `%ByteFill%`, `%ByteCopyWithin%`, or `%ByteCopy%`. */
  viewMethodCalls?: readonly Span[];
  /** The client's element writes `e[k] = v`, by their targets: each whose
   * object TypeScript types as views of bytes only and whose key as a number
   * is reported to `byteRead` with `%ByteSet%`, which writes it and joins
   * the values. */
  elementWrites?: readonly Span[];
  /** The client's member writes `e.k = v` and reads `e.k` at a key a 2D
   * context sets or gets through its host accessor, by their targets: each
   * whose object TypeScript types as 2D contexts only, each part one or an
   * intersection with one, is reported to `hostMember` with the accessor's
   * intrinsic (`library-types.mts`, `canvasSetters` and `canvasGetters`),
   * which joins the values. */
  memberWrites?: readonly Span[];
  memberReads?: readonly Span[];
  /** The client's reads `e.k` at a key some `"k" in o` test writes: each
   * whose object TypeScript types as `object` narrowed by such tests alone
   * (every part of an intersection `object` or the standard library's
   * `Record<"k'", unknown>`, `k` among the `k'`) is reported to `openRead`
   * with its intrinsic, `%Read:k%`, which joins the values. */
  openReads?: readonly Span[];
  /** The client's regular expression literals: each is reported to
   * `regexp` with the intrinsic it is a call of, `%RegExp:Σ%` for its shape
   * Σ (`regexp-shape.mts`), which joins the values at `() => N(Σ)`
   * (`regexp.mts`). */
  regexps?: readonly Span[];
  /** The client's calls `s.m(o, …)` of a `String.prototype` method that
   * dispatches to its argument (`dispatchMethods`): each whose receiver
   * TypeScript types as a string and whose first argument as an object is
   * reported to `dispatch` with `%Dispatch:m%`, which joins the values
   * (`dispatchIntrinsic`). */
  dispatchCalls?: readonly Span[];
  /** The receivers of the client's member reads, `e.k` and `e[k]`: each
   * that TypeScript types as a string, number, bigint or boolean, or a union
   * holding one, reads that primitive's members through its wrapper's
   * prototype, whose contract (`array-prototype.mts`) then joins the graph
   * and whose built-in value joins the values, located at the first such
   * receiver. */
  memberReceivers?: readonly Span[];
}

export interface TypeRequests {
  /** The names of the client's closure parameters written without a type:
   * each is reported to `contextualParam` with the type TypeScript gives it
   * from its context, as a type term (`contextualTerm`), or the reason none
   * states it. */
  /** The names of the client's static fields written without an
   * annotation: each is reported to `staticType` with the type TypeScript
   * gives it, as a term (`contextualTerm`), or why none. */
  staticTypes?: readonly Span[];
  contextualParams?: readonly Span[];
  /** The client's arrows and function expressions written without type
   * parameters and with a parameter written without a type: each is reported to
   * `contextualBinders` with fresh names for the type parameters of the
   * signature TypeScript gives it, which it takes from a generic context
   * signature, or the reason none states them (a bounded one); its
   * parameters' contextual types name them by these names. */
  contextualClosures?: readonly Span[];
  /** The client's calls `Object.assign(arrow, literal)` written without type
   * arguments: each is reported to `assignTypes` with the two TypeScript
   * infers, the arrow's function type and the literal's record, as the
   * callable form's annotations, or the reason no term states them. */
  assignCalls?: readonly Span[];
  /** The client's computed types (`computedForm`) outside its type
  * declarations, each outermost one: each is evaluated
  * (`computed-types.mts`) and reported to `computedType` with its term, or
  * with the reason it has none. */
  computed?: readonly Span[];
  /** The client's type references spelling a name some type declared in
   * one of its blocks has: each TypeScript binds to such a declaration is
   * reported to `blockType` with that declaration, which joins the graph,
   * its own arity and the spellings of the type parameters it closes over,
   * each the binder TypeScript resolves at the reference; or with the
   * reason it is refused (SOURCE-CONTRACTS.md, "Block-scoped type
   * declarations"). */
  blockTypes?: readonly Span[];
  /** Type nodes of the client's annotations that may be a mapped type's keys:
   * each is reported to `keyType` with the union of literals and primitives
   * TypeScript computes for it, or null. */
  keyTypes?: readonly Span[];
  /** The client's mapped types over `keyof`: each is reported to
   * `mappedType` with its members as TypeScript resolves them, or null. */
  mappedTypes?: readonly Span[];
  /** The computed keys `[k]` and `[S.k]` of the client's annotations' type
   * literals: each that names a `unique symbol` constant or readonly property
   * joins the symbols and is reported to `symbolName` with its index, any
   * other with the reason it names none. */
  symbolNames?: readonly Span[];
}

export interface EnumRequests {
  /** The client's top-level enum declarations: each must be one TypeScript
   * accepts, and each member, by its span, is reported to `enumMember` with
   * the value TypeScript computes for it, which is the value its emit writes
   * (SOURCE-CONTRACTS.md, "Enums"), or undefined where it computes none. */
  enums?: readonly Span[];
  /** The client's reads `X.y` and `X["y"]` with `X` an identifier: each that
   * TypeScript binds to a member of a `const enum` the client declares is
   * reported to `constEnumRead` with the member's value, which TypeScript
   * writes in place of the read. */
  constEnumReads?: readonly Span[];
}

export interface BindingAnswers {
  symbolKey?: (span: Span, symbol: number) => void;
  privateName?: (span: Span, symbol: number) => void;
  staticMember?: (span: Span, cls: string) => void;
  /** Those `X.m` reads whose static member is declared by a class `X`
   * extends, which `X` reaches through its prototype. */
  inheritedStatic?: (span: Span) => void;
  /** Called for each of them TypeScript binds to a class declared at the
   * client's top level, with the class's name. */
  classTest?: (span: Span, cls: string) => void;
  hookTest?: (span: Span) => void;
  /** Those of them whose type states no `[Symbol.hasInstance]` and which
   * TypeScript binds to an import of a checked class declaration
   * (`checkedClass`), reported to `importedClassTest`. */
  importedClassTest?: (span: Span) => void;
  bindingRead?: (span: Span, declaration: Span) => void;
}

export interface OperationAnswers {
  /** A statement call of `node:assert/strict`'s `assert` or `ok` read as the
   * calculus's own test (`ModuleEntry.lowering`), by the call's span. */
  assertionCall?: (span: Span) => void;
  /** Told each call of a global that the audited library spec reads as a test
   * of the calculus, such as `Array.isArray(e)`, by the call's span. */
  globalTest?: (span: Span, test: NonNullable<GlobalEntry["test"]>) => void;
  /** Told each call of a global that the audited library spec reads as a call of
   * an intrinsic, such as `Promise.resolve(v)`, by the call's span, with the
   * intrinsic's name; the intrinsics then join the values. */
  globalIntrinsic?: (span: Span, name: string) => void;
  /** Told each call of a global that the audited library spec reads as its
   * construct, such as `Error(m)`, by the call's span. */
  globalConstruct?: (span: Span) => void;
  /** Told each reviewed Reflect.apply call lowered as receiver application. */
  globalReceiverApply?: (span: Span) => void;
  /** Told each tagged template whose tag the audited library spec reads as
   * `String.raw`, by the tagged template's span: the parser writes it as
   * the template of its raw strings (`GlobalEntry.templateTag`). */
  globalRawTemplate?: (span: Span) => void;
  /** A program iterable is reported with the well-known `Symbol.iterator`'s index
   * among the symbols, which its protocol reads the iterator method by. */
  iterable?: (span: Span, intrinsic: string, iteratorSymbol: number | null) => void;
  restSlice?: (span: Span) => void;
  hostIn?: (span: Span) => void;
  methodTarget?: (span: Span) => void;
  libraryName?: (span: Span) => void;
  libraryValue?: (span: Span) => void;
  hostElement?: (span: Span) => void;
  numberKey?: (span: Span) => void;
  byteRead?: (span: Span, intrinsic: string) => void;
  hostMember?: (span: Span, intrinsic: string) => void;
  openRead?: (span: Span, intrinsic: string) => void;
  regexp?: (span: Span, intrinsic: string) => void;
  dispatch?: (span: Span, intrinsic: string) => void;
}

export interface TypeAnswers {
  /** Told each of the client's global type names, at its first reference
   * (`globals`), that TypeScript binds to a library type read at its meaning
   * rather than joining the graph (`LibraryType`), and each imported one the
   * library-types spec states, at its import declaration: its local
   * name and its meaning. */
  library?: (span: Span, library: LibraryType, local: string) => void;
  /** The standard associated-result alias, resolved at a source name. */
  awaited?: (span: Span) => void;
  /** The verifier's resolution-qualification bound (`resolvable.d.ts`),
   * resolved at a source name. */
  resolvable?: (span: Span) => void;
  /** The verifier's observation-qualification bound (`resolvable.d.ts`),
   * resolved at a source name. */
  awaitable?: (span: Span) => void;
  /** The verifier's effect statement, `Effects` (`resolvable.d.ts`),
   * resolved at a source name. */
  effects?: (span: Span) => void;
  /** The verifier's `Fresh` (`resolvable.d.ts`), at a source name. */
  fresh?: (span: Span) => void;
  /** The verifier's `SafeInt` (`resolvable.d.ts`), at a source name. */
  safeInt?: (span: Span) => void;
  /** The verifier's `Dense` (`resolvable.d.ts`), at a source name. */
  dense?: (span: Span) => void;
  /** The verifier's `Footprint`, `AtMost`, and `Join` (`resolvable.d.ts`). */
  footprint?: (span: Span) => void;
  atMost?: (span: Span) => void;
  join?: (span: Span) => void;
  /** For a call with explicit type arguments whose callee declares bounded
   * effect type parameters (`AtMost<P>`), the 0-based positions of those
   * effect parameters among the callee's type parameters. */
  effectArgPositions?: (span: Span, positions: readonly number[]) => void;
  /** For a parameter of a function declaration with `AtMost<P>` effect
   * parameters, the 0-based index of the effect variable bound in its callback
   * return type (`Effects<E, T>` / `Effects<E, T>`), or `null` when the
   * parameter mentions no effect variable. */
  effectCallback?: (span: Span, result: Answered<number | null>) => void;
  /** A local alias whose complete body is expanded in the qualified scope. */
  associatedAlias?: (name: string, declaration: DeclarationIdentity) => void;
  staticType?: (span: Span, result: Answered<TypeTerm>) => void;
  contextualParam?: (span: Span, result: Answered<TypeTerm>) => void;
  contextualBinders?: (span: Span, result: Answered<string[]>) => void;
  assignTypes?: (span: Span, result: Answered<{ functionType: TypeTerm; bagType: TypeTerm }>) => void;
  computedType?: (span: Span, result: Answered<TypeTerm>) => void;
  blockType?: (span: Span, result: Answered<BlockType>) => void;
  /** Told, for each client reference omitting arguments of a declaration,
   * the omitted arguments: each parameter's default at the arguments before
   * it, or the reason it has none. */
  completion?: (span: Span, result: Answered<TypeTerm[]>) => void;
  /** Told, for each client type application and each client call or
   * construction with explicit type arguments, the positions whose
   * parameters' kinds (`parameterKinds`), where one has no type meaning: a
   * type application's declaration's, a call's one signature's. */
  meaningless?: (span: Span, positions: readonly ParameterKind[]) => void;
  keyType?: (span: Span, keys: Answered<TypeTerm | null>) => void;
  mappedType?: (span: Span, members: readonly MappedMember[] | null) => void;
  symbolName?: (span: Span, result: Answered<number | { literal: string; value: string | number }>) => void;
}

export interface EnumAnswers {
  enumMember?: (span: Span, value: string | number | undefined) => void;
  /** Told each imported enum's local name and members: the client's
   * annotations read its type and its members' literal types. */
  importedEnum?: (local: string, members: readonly EnumMemberValue[], reverse: EnumReverse) => void;
  /** An ambient enum (`declare enum`, not `const`) joins the values as the
   * environment's object, at its members' object type (`enumMembersTerm`).
   * An enum with a member TypeScript computes no value for joins the
   * intrinsic `%Enum:E%` that builds its object (`enumIntrinsic`), and each
   * read of one of its members in such a member's initializer, bare or
   * `E.M`, `E["M"]`, is reported to `enumMemberRead` with the member's span. */
  enumMemberRead?: (span: Span, member: Span) => void;
  constEnumRead?: (span: Span, value: string | number) => void;
}


export interface DeclarationOptions extends DeclarationInput, DeclarationPolicy, RootRequests, BindingRequests, OperationRequests, TypeRequests, EnumRequests, BindingAnswers, OperationAnswers, TypeAnswers, EnumAnswers, DeclarationObservations {}

export interface DeclarationServices {
  input: DeclarationInput;
  policy: DeclarationPolicy;
  rootsRequested: RootRequests;
  bindingsRequested: BindingRequests;
  operationsRequested: OperationRequests;
  typesRequested: TypeRequests;
  enumsRequested: EnumRequests;
  bindingAnswers: BindingAnswers;
  operationAnswers: OperationAnswers;
  typeAnswers: TypeAnswers;
  enumAnswers: EnumAnswers;
  observations: DeclarationObservations;
}

/** Group requests and synchronous answer destinations by their owner.
 * Views alias the options: consumers supply their defaults where read,
 * and direct callback calls retain its receiver and select the destination
 * before evaluating arguments. */
function declarationServices(options: DeclarationOptions): DeclarationServices {
  return {
    input: options,
    policy: options,
    rootsRequested: options,
    bindingsRequested: options,
    operationsRequested: options,
    typesRequested: options,
    enumsRequested: options,
    bindingAnswers: options,
    operationAnswers: options,
    typeAnswers: options,
    enumAnswers: options,
    observations: options,
  };
}

/**
 * The declaration graph of `file`: one root per named import and per local
 * declaration at a span in `locals`, and every declaration reachable from them.
 * `client`, when given, is the parser's tree of the same file; TypeScript must
 * have read the same bytes, so the spans of both trees agree.
 */
export function collectDeclarations(file: string, options: DeclarationOptions = {}): DeclarationDocument {
  return collectDeclarationsFromServices(file, declarationServices(options));
}

type GraphFamily = {
  table: FamilyTable;
  members: Set<InterfaceDeclaration>;
  enums: readonly ts.EnumDeclaration[];
  literals: (type: TypeNode) => readonly TagValue[] | null;
  constants: readonly EnumMemberValue[];
};

interface PendingFunctionRequires {
  clauses: readonly string[];
  paramNames: readonly string[];
  hasReceiver: boolean;
  span: Span;
  what: string;
}

interface PendingComputedValue {
  index: number;
  reading: DeclarationReading;
  node: ts.FunctionDeclaration;
  what: string;
  external: boolean;
  span: Span;
}

interface PendingTermAnswer {
  span: Span;
  terms: TypeTerm[];
  failed: boolean;
  deliver: (settled: TypeTerm[]) => void;
  refuse: (msg: string) => void;
}

type Symbolic = CompilerSymbol;

interface GraphCaches {
  verifierText: string;
  errors: Map<string, readonly { readonly pos: number; readonly end: number; readonly text: string }[]>;
  brands: Set<string>;
  declarationByKey: Map<string, TypeDeclaration>;
  hostTypes: Map<Node, boolean>;
  enumMembers: Map<ts.EnumDeclaration, readonly EnumMemberValue[]>;
  guardPromises: Map<string, Map<string, readonly TagValue[]>>;
  families: Map<FamilyDescription, GraphFamily>;
  scanned: Map<string, readonly TagValue[]> | null;
  selectionSets: Map<string, Set<TagValue>>;
  associated: Map<TypeAliasDeclaration, boolean>;
  partners: Map<TypeDeclaration, readonly TypeDeclaration[]>;
  aliasNodes: Map<string, ts.TypeAliasDeclaration>;
  captures: Map<string, ts.TypeParameterDeclaration[]>;
  computedBoundsCache: Map<Node, boolean>;
  computedMembersCache: Map<TypeDeclaration, boolean>;
}

interface GraphOutputs {
  roots: { root: TypeRoot; node: TypeDeclaration }[];
  values: ValueRoot[];
  valueStarts: TypeDeclaration[];
  valueDeclarations: Node[];
  externalTypes: { what: string; type: TypeTerm; invariant?: boolean }[];
  symbols: DeclarationIdentity[];
  symbolIndex: Map<string, number>;
  specDefinitions: TypeDefinition[];
  collectionDefinitions: TypeDefinition[];
  viewsListed: Set<CollectionKind>;
  keysRead: Omit<RegExpKeys, "iterator"> | undefined;
  regexpDefinitions: TypeDefinition[];
  primitiveProtos: TypeDefinition[];
  arrayProto: TypeDefinition[];
  selections: TypeDefinition[];
}

interface GraphWork {
  statedDefinitions: Set<string>;
  programClasses: Set<string>;
  deferredTransforms: Map<string, MappedTransform>;
  nextTransformId: number;
  pendingFunctionRequires: Map<CallEffect, PendingFunctionRequires>;
  instantiatedApplications: WrittenApplication[];
  recordedInstantiatedApps: Set<string>;
  pendingComputedValues: PendingComputedValue[];
  computedMethodOwners: Set<string>;
  computedFunctionDecls: Set<Node>;
  instances: Map<string, DeclarationInstanceRequest>;
  instanceByKey: Map<string, DeclarationInstanceRequest>;
  assertionSpans: Span[];
  serializedReads: { span: Span; name: string }[];
  resolutionContextAt: Span | undefined;
  iteratorSymbol: number | null;
  intrinsicsListed: Set<string>;
  stableListed: boolean;
  contextualStarts: { node: TypeDeclaration; span: Span }[];
  pendingTermAnswers: PendingTermAnswer[];
  pendingComputedAnswers: { span: Span; result: Answered<TypeTerm> }[];
  blockStarts: { node: TypeDeclaration; span: Span }[];
  probe: ((request: ProbeRequest) => TypeTerm) | null;
  arrayDemand: KeyDemand;
  arraysAt: Span | null;
}

interface GraphState {
  checker: Checker;
  client: SourceFile;
  root: string;
  program: Program;
  probeProgram: ProbeProgram;
  exactOptional: ExactOptional;
  services: DeclarationServices;
  contracts: ActiveContracts;
  omittedSpans: readonly Span[];
  idOf: (file: SourceFile) => string;
  libraryFile: (file: SourceFile) => boolean;
  valueScope: (reading: DeclarationReading, node: Node, what: string, binders?: string[],
    captured?: (parameter: ts.TypeParameterDeclaration) => TypeTerm, effectBinders?: string[]) => TermScope;
  instantiateAt: (reading: DeclarationReading, declaration: Node, args: readonly TypeTerm[], use: Node | null) =>
    (node: TypeNode, bound?: boolean) => TypeTerm;
  cache: GraphCaches;
  outputs: GraphOutputs;
  work: GraphWork;
}

const LIBRARY_WRAPPERS = new Set(["Object", "Function", "Array", "ReadonlyArray", "String", "Number", "Boolean", "Symbol", "BigInt"]);

function refuseGraphAt(pos: Span, error: unknown): never {
  if (error instanceof DeclarationError) throw error;
  throw declarationError(pos, messageOf(error), error);
}

function toValueRoot(binding: ValueRoot["binding"], v: Omit<ValueRoot, "binding">): ValueRoot {
  return { binding, declaration: v.declaration, construct: v.construct, typeParams: v.typeParams, type: v.type };
}

function createGraphCaches(): GraphCaches {
  return {
    verifierText: `;${layoutFree(withoutBounds(readText(resolvableDeclaration)))}`,
    errors: new Map(),
    brands: new Set(),
    declarationByKey: new Map(),
    hostTypes: new Map(),
    enumMembers: new Map(),
    guardPromises: new Map(),
    families: new Map(),
    scanned: null,
    selectionSets: new Map(),
    associated: new Map(),
    partners: new Map(),
    aliasNodes: new Map(),
    captures: new Map(),
    computedBoundsCache: new Map(),
    computedMembersCache: new Map(),
  };
}

function createGraphOutputs(): GraphOutputs {
  return {
    roots: [],
    values: [],
    valueStarts: [],
    valueDeclarations: [],
    externalTypes: [],
    symbols: [],
    symbolIndex: new Map(),
    specDefinitions: [],
    collectionDefinitions: [],
    viewsListed: new Set(),
    keysRead: undefined,
    regexpDefinitions: [],
    primitiveProtos: [],
    arrayProto: [],
    selections: [],
  };
}

function createGraphWork(): GraphWork {
  return {
    statedDefinitions: new Set(),
    programClasses: new Set(),
    deferredTransforms: new Map(),
    nextTransformId: 0,
    pendingFunctionRequires: new Map(),
    instantiatedApplications: [],
    recordedInstantiatedApps: new Set(),
    pendingComputedValues: [],
    computedMethodOwners: new Set(),
    computedFunctionDecls: new Set(),
    instances: new Map(),
    instanceByKey: new Map(),
    assertionSpans: [],
    serializedReads: [],
    resolutionContextAt: undefined,
    iteratorSymbol: null,
    intrinsicsListed: new Set(),
    stableListed: false,
    contextualStarts: [],
    pendingTermAnswers: [],
    pendingComputedAnswers: [],
    blockStarts: [],
    probe: null,
    arrayDemand: emptyKeyDemand(),
    arraysAt: null,
  };
}

function createGraphState(checker: Checker, client: SourceFile, root: string, program: Program,
    probeProgram: ProbeProgram, exactOptional: ExactOptional, services: DeclarationServices,
    clientFile: string): GraphState {
  const { idOf, libraryFile } = moduleIds(clientFile, root, program);
  const stateRef: { current: GraphState | null } = { current: null };
  const state: GraphState = {
    checker,
    client,
    root,
    program,
    probeProgram,
    exactOptional,
    services,
    contracts: services.policy.contracts ?? defaultActiveContracts(),
    omittedSpans: services.rootsRequested.omitted ?? [],
    idOf,
    libraryFile,
    valueScope: (reading, node, what, binders, captured, effectBinders) => {
      const g = stateRef.current;
      if (!g) throw Error("graph state not initialized");
      return graphValueScope(g, reading, node, what, binders, captured, effectBinders);
    },
    instantiateAt: (reading, declaration, args, use) => {
      const g = stateRef.current;
      if (!g) throw Error("graph state not initialized");
      return graphInstantiateAt(g, reading, declaration, args, use);
    },
    cache: createGraphCaches(),
    outputs: createGraphOutputs(),
    work: createGraphWork(),
  };
  stateRef.current = state;
  return state;
}

export function collectDeclarationsFromServices(file: string, services: DeclarationServices): DeclarationDocument {
  const clientFile = resolve(file);
  return withProject(clientFile, services.input.tsconfigPath, (checker, client, root, program, probeProgram, exactOptional) => {
    if (exactOptional.exactOptional !== undefined) services.observations.exactOptional?.(exactOptional.exactOptional);
    if (services.input.client && services.input.client.getFullText() !== client.getFullText())
      throw declarationError([0, 0], "TypeScript client source bytes differ");
    const g = createGraphState(checker, client, root, program, probeProgram, exactOptional, services, clientFile);
    graphCheckOutsideViews(g, client);
    collectImportsAndRoots(g);
    collectPrototypes(g);
    collectIterationsAndIntrinsics(g);
    collectByteAndContextOps(g);
    collectOpenReads(g);
    collectRegexpAndLibraryOps(g);
    collectGlobalValues(g);
    collectBindingAnswers(g);
    collectPendingComputedAndContextual(g);
    collectEnumsAndTypeAnswers(g);
    const applications = sweepGraphApplications(g);
    return closeAndFinalizeGraph(g, applications);
  });
}

function graphLeft(g: GraphState, node: Node): boolean {
  return g.omittedSpans.length > 0 &&
    g.omittedSpans.some(([start, end]) => start <= node.getStart(g.client) && node.end <= end);
}

function graphProjectFile(g: GraphState, file: SourceFile): boolean {
  return !g.libraryFile(file) && !isHostFile(file.fileName) &&
    !file.fileName.split(sep).includes("node_modules");
}

function graphProgramFile(g: GraphState, file: SourceFile): boolean {
  return !file.isDeclarationFile && graphProjectFile(g, file);
}

function graphAmbient(node: Node): boolean {
  for (let at: Node | undefined = node; at; at = at.parent)
    if (at.flags & ts.NodeFlags.Ambient) return true;
  return false;
}

function graphWrittenClauses(g: GraphState, node: ts.FunctionDeclaration): string[] {
  const file = node.getSourceFile();
  return graphProjectFile(g, file)
    ? requiresTags(file.text.slice(node.pos, node.getStart(file))) : [];
}

function graphVerifierFile(g: GraphState, file: SourceFile): Effects<{ values: "any"; spines: "grow" }, boolean> {
  if (file.fileName === resolvableDeclaration) return true;
  const canonical = g.cache.verifierText;
  if (file.statements.length === 0) return false;
  for (const statement of file.statements) {
    const tokens = layoutFree(withoutBounds(statement.getText(file)));
    if (!canonical.includes(`;${tokens.endsWith(";") ? tokens : `${tokens};`}`)) return false;
  }
  return true;
}

function graphVerifierAlias(g: GraphState, identifier: Identifier): Effects<{ values: "any"; spines: "grow" }, string | null> {
  const declaration = targetOf(g.checker, identifier)?.declarations[0]?.resolve();
  return declaration && isTypeAlias(declaration) &&
    graphVerifierFile(g, declaration.getSourceFile()) ? declaration.name.text : null;
}

function graphSafeIntRef(g: GraphState, reference: ts.TypeReferenceNode): boolean {
  return ts.isIdentifier(reference.typeName) && graphVerifierAlias(g, reference.typeName) === "SafeInt";
}

function graphDenseRef(g: GraphState, reference: ts.TypeReferenceNode): boolean {
  return ts.isIdentifier(reference.typeName) && graphVerifierAlias(g, reference.typeName) === "Dense";
}

function graphAtMostConstraint(g: GraphState, tp: ts.TypeParameterDeclaration): ts.TypeReferenceNode | null {
  let c = tp.constraint;
  while (c && ts.isParenthesizedTypeNode(c)) c = c.type;
  if (!c || !ts.isTypeReferenceNode(c) || !ts.isIdentifier(c.typeName)) return null;
  const alias = graphVerifierAlias(g, c.typeName);
  if (alias === "AtMost") return c;
  if (alias === "Footprint" && !c.typeArguments?.length) return c;
  return null;
}

/** Syntactically scan a function parameter's `TypeNode` for an effect variable
 * in `varMap` (expanding local and imported `TypeAliasDeclaration`s and
 * stripping `| undefined | null`). Returns the 0-based effect-variable index
 * when the parameter is a callback `(…) => Effects<E, T>` / `Effects<E, T>`,
 * `null` when it mentions no effect variable, or a refusal on malformed use. */
function graphScanCallbackEffectVar(
  g: GraphState,
  typeNode: TypeNode,
  varMap: ReadonlyMap<string, number>,
  seen: readonly TypeAliasDeclaration[] = [],
): Answered<number | null> {
  const mentionsAny = (node: Node): string | null => {
    let found: string | null = null;
    const visit = (n: Node): void => {
      if (found !== null) return;
      if (ts.isTypeReferenceNode(n) && ts.isIdentifier(n.typeName) && !n.typeArguments?.length &&
          varMap.has(n.typeName.text)) {
        found = n.typeName.text;
        return;
      }
      n.forEachChild(visit);
    };
    visit(node);
    return found;
  };
  let cur: TypeNode = typeNode;
  while (ts.isParenthesizedTypeNode(cur)) cur = cur.type;
  if (ts.isUnionTypeNode(cur)) {
    const nonNullish: TypeNode[] = [];
    for (const part of cur.types) {
      let p = part;
      while (ts.isParenthesizedTypeNode(p)) p = p.type;
      if (p.kind === ts.SyntaxKind.UndefinedKeyword ||
          (ts.isLiteralTypeNode(p) && p.literal.kind === ts.SyntaxKind.NullKeyword)) continue;
      nonNullish.push(p);
    }
    if (nonNullish.length === 1 && nonNullish[0])
      return graphScanCallbackEffectVar(g, nonNullish[0], varMap, seen);
    const bad = mentionsAny(cur);
    if (bad !== null)
      return { ok: false, refused: `effect parameter \`${bad}\` in a union other than \`Callback | undefined | null\` is outside the fragment` };
    return { ok: true, value: null };
  }
  if (ts.isTypeReferenceNode(cur)) {
    if (ts.isIdentifier(cur.typeName)) {
      if (!cur.typeArguments?.length && varMap.has(cur.typeName.text))
        return { ok: false, refused: `effect parameter \`${cur.typeName.text}\` cannot be used directly as a parameter type` };
      const decl = targetOf(g.checker, cur.typeName)?.declarations[0]?.resolve();
      if (decl && isTypeAlias(decl) && !seen.includes(decl)) {
        const tps = decl.typeParameters ?? [];
        const targs = cur.typeArguments ?? [];
        const innerMap = new Map<string, number>();
        for (let i = 0; i < targs.length; i++) {
          const arg = targs[i];
          const tp = tps[i];
          if (!arg) continue;
          let a = arg;
          while (ts.isParenthesizedTypeNode(a)) a = a.type;
          if (ts.isTypeReferenceNode(a) && ts.isIdentifier(a.typeName) && !a.typeArguments?.length &&
              varMap.has(a.typeName.text)) {
            if (!tp) return { ok: false, refused: `effect parameter \`${a.typeName.text}\` passed to extra type argument` };
            const idx = varMap.get(a.typeName.text);
            if (idx !== undefined) innerMap.set(tp.name.text, idx);
          } else {
            const nested = mentionsAny(arg);
            if (nested !== null)
              return { ok: false, refused: `effect parameter \`${nested}\` nested inside a type argument is outside the fragment` };
          }
        }
        if (innerMap.size === 0) return { ok: true, value: null };
        const nextSeen: readonly TypeAliasDeclaration[] = [...seen, decl];
        return graphScanCallbackEffectVar(g, decl.type, innerMap, nextSeen);
      }
    }
    const bad = mentionsAny(cur);
    if (bad !== null)
      return { ok: false, refused: `effect parameter \`${bad}\` in a non-callback type reference is outside the fragment` };
    return { ok: true, value: null };
  }
  if (ts.isFunctionTypeNode(cur)) {
    for (const p of cur.parameters) {
      if (p.type) {
        const bad = mentionsAny(p.type);
        if (bad !== null)
          return { ok: false, refused: `effect parameter \`${bad}\` in a callback parameter type is outside the fragment` };
      }
    }
    if (!cur.type) return { ok: true, value: null };
    let ret: TypeNode = cur.type;
    while (ts.isParenthesizedTypeNode(ret)) ret = ret.type;
    if (ts.isTypeReferenceNode(ret) && ts.isIdentifier(ret.typeName)) {
      const alias = graphVerifierAlias(g, ret.typeName);
      if (alias === "Effects") {
        const [first, second] = ret.typeArguments ?? [];
        if (second) {
          const bad = mentionsAny(second);
          if (bad !== null)
            return { ok: false, refused: `effect parameter \`${bad}\` in a callback result type is outside the fragment` };
        }
        if (first) {
          let f = first;
          while (ts.isParenthesizedTypeNode(f)) f = f.type;
          if (ts.isTypeReferenceNode(f) && ts.isIdentifier(f.typeName) && !f.typeArguments?.length) {
            const idx = varMap.get(f.typeName.text);
            if (idx !== undefined) return { ok: true, value: idx };
          }
          const bad = mentionsAny(first);
          if (bad !== null)
            return { ok: false, refused: `effect parameter \`${bad}\` in a compound callback effect is outside the fragment` };
        }
        return { ok: true, value: null };
      }
    }
    const bad = mentionsAny(ret);
    if (bad !== null)
      return { ok: false, refused: `effect parameter \`${bad}\` in a callback return type must appear as \`Effects<${bad}, T>\`` };
    return { ok: true, value: null };
  }
  const bad = mentionsAny(cur);
  if (bad !== null)
    return { ok: false, refused: `effect parameter \`${bad}\` cannot appear in this parameter type` };
  return { ok: true, value: null };
}

function graphReadsErasedAnnotation(g: GraphState, node: Node, seen: Set<Node> = new Set()): "SafeInt" | "Dense" | null {
  if (seen.has(node)) return null;
  seen.add(node);
  const nameOfNode = (n: Node): Identifier | null => {
    const name = ts.isTypeReferenceNode(n) ? n.typeName : ts.isTypeQueryNode(n) ? n.exprName
      : ts.isExpressionWithTypeArguments(n) ? n.expression : null;
    if (!name) return null;
    if (ts.isIdentifier(name)) return name;
    if (ts.isQualifiedName(name)) return name.right;
    return ts.isPropertyAccessExpression(name) && ts.isIdentifier(name.name) ? name.name : null;
  };
  let found: "SafeInt" | "Dense" | null = null;
  const visit = (n: Node): void => {
    if (found) return;
    if (ts.isTypeReferenceNode(n)) {
      if (graphSafeIntRef(g, n)) { found = "SafeInt"; return; }
      if (graphDenseRef(g, n)) { found = "Dense"; return; }
    }
    const name = nameOfNode(n);
    if (name) for (const d of targetOf(g.checker, name)?.declarations ?? []) {
      const declaration = d.resolve();
      const file = declaration?.getSourceFile();
      if (declaration && file && !g.libraryFile(file) && !file.fileName.split(sep).includes("node_modules")) {
        const inner = graphReadsErasedAnnotation(g, declaration, seen);
        if (inner) { found = inner; return; }
      }
    }
    n.forEachChild(visit);
  };
  visit(node);
  return found;
}

function graphStatement(g: GraphState, reading: DeclarationReading, reference: ts.TypeReferenceNode, owner: string | null,
    alias: "Effects" | "Fresh" = "Effects"): boolean {
  if (!ts.isIdentifier(reference.typeName)) return false;
  if (graphVerifierAlias(g, reference.typeName) !== alias) return false;
  if (!graphProgramFile(g, reference.getSourceFile()) || graphAmbient(reference))
    throw Error(`\`${alias}\` outside the program's sources, or in an ambient declaration, states an effect of code no run checks`);
  if (reading.externalReads > 0)
    throw Error(`a value declared outside the program's sources is typed by a statement (\`${alias}\`), an effect of code no run checks`);
  const at = owner ?? reading.owner;
  if (at !== null) g.work.statedDefinitions.add(at);
  return true;
}

function graphCheckOutsideViews(g: GraphState, node: Node): void {
  if (graphLeft(g, node)) return;
  if (ts.isNewExpression(node)) {
    const symbol = g.checker.getSymbolAtLocation(node.expression);
    const target = symbol && symbol.flags & SymbolFlags.Alias ? g.checker.getAliasedSymbol(symbol) : symbol;
    const classes = (target?.declarations ?? []).map(d => d.resolve())
      .filter((d): d is ts.ClassDeclaration => !!d && ts.isClassDeclaration(d) && compilerApiFile(d.getSourceFile().fileName));
    for (const d of classes)
      refuseGraphAt([node.expression.getStart(g.client), node.expression.end], Error(
        `the constructor of ${d.name?.text ?? "a class"} is outside the named view ${d.name?.text ?? ""} of the compiler-API contract (compiler-api.mts, reading rule 4)`));
  }
  if (ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.name)) {
    const declarations = (g.checker.getTypeAtLocation(node.expression)?.getSymbol()?.declarations ?? [])
      .map(d => d.resolve()).filter((d): d is TypeDeclaration => !!d && isTypeDeclaration(d));
    for (const d of declarations) {
      if (!(ts.isClassDeclaration(d) || ts.isInterfaceDeclaration(d)) || !compilerApiFile(d.getSourceFile().fileName)) continue;
      const owner = d.name?.text ?? "";
      const view = hostViews.find(v => v.owner === owner);
      if (!view && !ts.isClassDeclaration(d)) continue;
      if (!(view?.members ?? []).some(m => m.name === node.name.text))
        refuseGraphAt([node.expression.getStart(g.client), node.expression.end], Error(
          `${owner}.${node.name.text} is outside the named view ${owner} of the compiler-API contract (compiler-api.mts, reading rule 4)`));
    }
  }
  node.forEachChild(child => graphCheckOutsideViews(g, child));
}

function graphClean(g: GraphState, node: Node, what: string): void {
  resolutionClean(g.program, g.client, g.cache.errors, g.services.observations, node, what);
}

function graphBrandKey(id: DeclarationIdentity): Effects<{ values: "any"; spines: "grow" }, string> {
  return `${id.module}#${id.name}#${id.span.join(":")}`;
}

function graphIdentityOf(g: GraphState, node: TypeDeclaration): DeclarationIdentity {
  const id = resolutionIdentityOf(g.idOf, g.cache.brands, graphBrandKey, node);
  g.cache.declarationByKey.set(definitionKey(id), node);
  return id;
}

function graphIsBrand(g: GraphState, id: DeclarationIdentity): Effects<{ values: "any"; spines: "grow" }, boolean> {
  return g.cache.brands.has(graphBrandKey(id));
}

function graphResolveDeclarations(g: GraphState, identifier: Identifier, what: string): Node[] {
  return resolutionResolveDeclarations(g.checker, file => graphVerifierFile(g, file), (node, w) => graphClean(g, node, w), g.idOf, identifier, what);
}

function graphHostType(g: GraphState, node: TypeDeclaration): boolean {
  const known = g.cache.hostTypes.get(node);
  if (known !== undefined) return known;
  g.cache.hostTypes.set(node, false);
  let result = false;
  const description = familyOfFile(node.getSourceFile().fileName);
  if (description) {
    const roots = description.marker === compilerApiFamily.marker ? hostTypeRoots : [description.root.name];
    if (ts.isClassDeclaration(node)) result = true;
    else if (ts.isInterfaceDeclaration(node))
      result = roots.includes(node.name.text) || (node.heritageClauses ?? []).some(clause =>
        clause.types.some(base => ts.isIdentifier(base.expression) &&
          (targetOf(g.checker, base.expression)?.declarations ?? []).some(d => {
            const target = d.resolve();
            return !!target && isTypeDeclaration(target) && graphHostType(g, target);
          })));
  }
  g.cache.hostTypes.set(node, result);
  return result;
}

function graphAmbientQualifiedType(g: GraphState, name: ts.QualifiedName): Identifier | null {
  let qualifier: ts.EntityName = name.left;
  for (;;) {
    const identifier = ts.isIdentifier(qualifier) ? qualifier : ts.isQualifiedName(qualifier) ? qualifier.right : null;
    if (!identifier) return null;
    const declarations = targetOf(g.checker, identifier)?.declarations ?? [];
    if (!declarations.length || !declarations.every(d => {
      const node = d.resolve();
      return node && ts.isModuleDeclaration(node) &&
        node.getSourceFile().isDeclarationFile && !g.libraryFile(node.getSourceFile());
    })) return null;
    if (!ts.isQualifiedName(qualifier)) break;
    qualifier = qualifier.left;
  }
  const declarations = targetOf(g.checker, name.right)?.declarations ?? [];
  return declarations.length > 0 && declarations.every(d => {
    const node = d.resolve();
    return node && (isTypeAlias(node) || ts.isInterfaceDeclaration(node)) &&
      node.getSourceFile().isDeclarationFile && !g.libraryFile(node.getSourceFile());
  }) ? name.right : null;
}

function graphMemberName(g: GraphState, name: ts.EntityName): Identifier | null {
  if (ts.isIdentifier(name)) return name;
  if (!ts.isIdentifier(name.left)) return graphAmbientQualifiedType(g, name);
  const declarations = (g.checker.getSymbolAtLocation(name.left)?.declarations ?? []).map(d => d.resolve());
  const [declaration] = declarations;
  if (declaration && ts.isNamespaceImport(declaration)) return name.right;
  const intl = name.left.text === "Intl" && declarations.length > 0 && declarations.every(d =>
    !!d && ts.isModuleDeclaration(d) && g.libraryFile(d.getSourceFile()));
  const stated = intl && graphStatedType(g, (targetOf(g.checker, name.right)?.declarations ?? []).map(d => d.resolve()));
  return stated ? name.right : graphAmbientQualifiedType(g, name);
}

function graphEnumsOf(g: GraphState, identifier: Identifier): ts.EnumDeclaration[] | null {
  const nodes = (targetOf(g.checker, identifier)?.declarations ?? []).map(d => d.resolve());
  const enums = nodes.filter((n): n is ts.EnumDeclaration => !!n && ts.isEnumDeclaration(n));
  return enums.length && enums.length === nodes.length ? enums : null;
}

function graphEnumMembersOf(g: GraphState, enums: readonly ts.EnumDeclaration[], what: string): EnumMemberValue[] {
  return enums.flatMap(e => {
    graphClean(g, e, what);
    const known = g.cache.enumMembers.get(e);
    if (known) return known;
    const members = e.members.map(m => {
      if (!ts.isIdentifier(m.name) && !ts.isStringLiteral(m.name)) throw Error(`an enum member of ${what} needs a plain name`);
      const value = g.checker.getConstantValue(m);
      if (typeof value === "number" && !Number.isFinite(value))
        throw Error(`an enum member of ${what} that is NaN or infinite has no literal type`);
      return { name: m.name.text, value };
    });
    g.cache.enumMembers.set(e, members);
    return members;
  });
}

function graphReadableHostEnum(g: GraphState, enums: readonly ts.EnumDeclaration[], name: string, bound: boolean | null): boolean {
  if (enums.every(e => compilerApiFile(e.getSourceFile().fileName)) && hostEnums.some(h => h.name === name)) return bound !== false;
  const [first] = enums;
  const description = first ? familyOfFile(first.getSourceFile().fileName) : null;
  return !!description && description.tag.constants.enum === name && bound !== false &&
    enums.every(e => familyOfFile(e.getSourceFile().fileName) === description) &&
    tagEnumMatches(description, graphEnumMembersOf(g, enums, name));
}

function graphEnumReverse(g: GraphState, enums: readonly ts.EnumDeclaration[], name: string): EnumReverse {
  if (enums.every(e => graphProgramFile(g, e.getSourceFile()) && !(e.flags & ts.NodeFlags.Ambient))) return "stated";
  return enums.every(e => isHostFile(e.getSourceFile().fileName)) && graphReadableHostEnum(g, enums, name, null) ? "stated" : "none";
}

function graphBaseDeclarations(g: GraphState, d: InterfaceDeclaration): InterfaceDeclaration[] {
  return (d.heritageClauses ?? []).flatMap(clause => clause.types.map(base => {
    if (!ts.isIdentifier(base.expression) || base.typeArguments?.length)
      throw Error(`the family ${familyOfFile(d.getSourceFile().fileName)?.marker ?? ""} reads no base ${base.getText(d.getSourceFile())} of ${d.name.text}`);
    const targets = (targetOf(g.checker, base.expression)?.declarations ?? []).map(x => x.resolve());
    const [only] = targets;
    if (!only || targets.length !== 1 || !ts.isInterfaceDeclaration(only))
      throw Error(`the base ${base.expression.text} of ${d.name.text} is not one interface`);
    return only;
  }));
}

function graphIsFamilyRoot(d: InterfaceDeclaration): boolean {
  const description = familyOfFile(d.getSourceFile().fileName);
  return !!description && d.name.text === description.root.name &&
    d.getText(d.getSourceFile()).split("\n")[0]?.trim() === description.root.text;
}

function graphRootOf(g: GraphState, d: InterfaceDeclaration, seen: Set<InterfaceDeclaration> = new Set()): InterfaceDeclaration | null {
  if (seen.has(d)) return null;
  seen.add(d);
  if (graphIsFamilyRoot(d)) return d;
  for (const b of graphBaseDeclarations(g, d)) {
    const r = graphRootOf(g, b, seen);
    if (r) return r;
  }
  return null;
}

function graphFamilyFiles(g: GraphState, root: InterfaceDeclaration, description: FamilyDescription): SourceFile[] {
  const files: SourceFile[] = [];
  const visit = (file: SourceFile): void => {
    if (files.includes(file) || familyOfFile(file.fileName) !== description) return;
    files.push(file);
    for (const statement of file.statements)
      if ((ts.isImportDeclaration(statement) || ts.isExportDeclaration(statement)) && statement.moduleSpecifier) {
        const module = g.checker.getSymbolAtLocation(statement.moduleSpecifier)?.declarations[0]?.resolve();
        if (module && ts.isSourceFile(module)) visit(module);
      }
  };
  visit(root.getSourceFile());
  return files;
}

function graphFamilyLiteralsAlong(g: GraphState, enums: readonly ts.EnumDeclaration[],
    constants: readonly EnumMemberValue[], primitive: "number" | "string",
    type: TypeNode, seen: Set<Node>): TagValue[] | null {
  if (ts.isParenthesizedTypeNode(type)) return graphFamilyLiteralsAlong(g, enums, constants, primitive, type.type, seen);
  if (ts.isUnionTypeNode(type)) {
    const collected: TagValue[] = [];
    for (const t of type.types) {
      const p = graphFamilyLiteralsAlong(g, enums, constants, primitive, t, seen);
      if (p === null) return null;
      collected.push(...p);
    }
    return [...new Set(collected)].sort(compareTags);
  }
  if (!ts.isTypeReferenceNode(type) || type.typeArguments?.length) return null;
  if (ts.isQualifiedName(type.typeName)) {
    const owner = graphMemberName(g, type.typeName.left);
    const named = owner ? graphEnumsOf(g, owner) : null;
    if (!named || !named.every(e => enums.includes(e))) return null;
    const member = type.typeName.right.text;
    const value = constants.find(c => c.name === member)?.value;
    return typeof value === primitive && value !== undefined ? [value] : null;
  }
  if (!ts.isIdentifier(type.typeName)) return null;
  const target = (targetOf(g.checker, type.typeName)?.declarations ?? []).map(d => d.resolve());
  const [only] = target;
  if (!only || target.length !== 1 || seen.has(only)) return null;
  if (isTypeAlias(only) && !only.typeParameters?.length && isHostFile(only.getSourceFile().fileName)) {
    seen.add(only);
    return graphFamilyLiteralsAlong(g, enums, constants, primitive, only.type, seen);
  }
  return null;
}

function graphFamilyFrom(g: GraphState, start: InterfaceDeclaration): GraphFamily | null {
  const familyDescription = familyOfFile(start.getSourceFile().fileName);
  if (!familyDescription) return null;
  const known = g.cache.families.get(familyDescription);
  if (known) return known.members.has(start) ? known : null;
  const root = graphRootOf(g, start);
  if (!root) return null;
  const reachesRoot = new Map<InterfaceDeclaration, boolean>();
  const reaching = (d: InterfaceDeclaration): boolean => {
    const cached = reachesRoot.get(d);
    if (cached !== undefined) return cached;
    reachesRoot.set(d, false);
    const result = d === root || (d.heritageClauses ?? []).some(clause => clause.types.some(base =>
      ts.isIdentifier(base.expression) && (targetOf(g.checker, base.expression)?.declarations ?? [])
        .some(x => { const t = x.resolve(); return !!t && ts.isInterfaceDeclaration(t) && reaching(t); })));
    reachesRoot.set(d, result);
    return result;
  };
  const interfaces = graphFamilyFiles(g, root, familyDescription).flatMap(file => file.statements.filter(ts.isInterfaceDeclaration))
    .filter(reaching);
  const tagType = root.members.find(m => nameOf(m)?.getText(root.getSourceFile()) === familyDescription.tag.field);
  const tagName = tagType && ts.isPropertySignatureDeclaration(tagType) && tagType.type &&
    ts.isTypeReferenceNode(tagType.type) && ts.isIdentifier(tagType.type.typeName) ? tagType.type.typeName : null;
  const enums = tagName && tagName.text === familyDescription.tag.constants.enum ? graphEnumsOf(g, tagName) : null;
  if (!enums) throw Error(`the root ${root.name.text} states no ${familyDescription.tag.field} of the enum ${familyDescription.tag.constants.enum}`);
  const constants = graphEnumMembersOf(g, enums, familyDescription.tag.constants.enum);
  const primitive = familyDescription.tag.primitive;
  const values = [...new Set(constants.flatMap((c): TagValue[] => typeof c.value === primitive && c.value !== undefined ? [c.value] : []))]
    .sort(compareTags);
  const literalsRead = new Map<TypeNode, readonly TagValue[] | null>();
  const literals = (type: TypeNode): readonly TagValue[] | null => {
    if (literalsRead.has(type)) return literalsRead.get(type) ?? null;
    const vals = graphFamilyLiteralsAlong(g, enums, constants, primitive, type, new Set());
    literalsRead.set(type, vals);
    return vals;
  };
  const graph: FamilyGraph = {
    interfaces,
    bases: d => graphBaseDeclarations(g, d),
    literals,
    values,
    constantName: (value): Effects<{}, string> =>
      constants.find(c => c.value === value)?.name ?? String(value),
    tagParameter: d => {
      const own = d.members.find(m => nameOf(m)?.getText(d.getSourceFile()) === familyDescription.tag.field);
      const type = own && ts.isPropertySignatureDeclaration(own) ? own.type : undefined;
      const name = type && ts.isTypeReferenceNode(type) && ts.isIdentifier(type.typeName) ? type.typeName.text : null;
      return name !== null && (d.typeParameters ?? []).some(p => p.name.text === name) ? name : null;
    },
    questioned: m => (ts.isPropertySignatureDeclaration(m) || ts.isMethodSignatureDeclaration(m)) &&
      m.postfixToken?.kind === ts.SyntaxKind.QuestionToken,
    name: m => { const n = nameOf(m); return n && ts.isIdentifier(n) ? n.text : null; },
    text: m => m.getText(m.getSourceFile()).trim(),
    mentions: (m, parameter) => {
      const visit = (n: Node): boolean => (ts.isTypeReferenceNode(n) && ts.isIdentifier(n.typeName) &&
        n.typeName.text === parameter) || (n.forEachChild(visit) ?? false);
      return visit(m);
    },
    fail: message => { throw Error(`the family ${familyDescription.marker}: ${message}`); },
  };
  const family: GraphFamily = { table: familyTable(familyDescription, graph), members: new Set(interfaces), enums, literals, constants };
  g.cache.families.set(familyDescription, family);
  return family.members.has(start) ? family : null;
}

function graphGuardConstants(g: GraphState, declaration: FunctionDeclaration, entry: GuardEntry): readonly EnumMemberValue[] {
  const familyDescription = familyOfGuard(entry);
  if (familyOfFile(declaration.getSourceFile().fileName) !== familyDescription)
    throw Error(`the guard ${entry.name} is declared outside the installation of its family ${familyDescription.marker}`);
  const type = declaration.parameters[0]?.type;
  const name = type && ts.isTypeReferenceNode(type) && !type.typeArguments?.length ? graphMemberName(g, type.typeName) : null;
  if (!name || name.text !== entry.domain)
    throw Error(`the guard ${entry.name} takes a parameter its entry's domain ${entry.domain} does not name`);
  if (entry.kind === "tag") {
    const enums = graphEnumsOf(g, name);
    if (!enums || name.text !== familyDescription.tag.constants.enum ||
        !enums.every(e => familyOfFile(e.getSourceFile().fileName) === familyDescription))
      throw Error(`the tag guard ${entry.name} takes no ${familyDescription.tag.constants.enum} of the family ${familyDescription.marker}`);
    return graphEnumMembersOf(g, enums, name.text);
  }
  for (const d of (targetOf(g.checker, name)?.declarations ?? []).map(x => x.resolve()))
    if (d && ts.isInterfaceDeclaration(d)) {
      const fam = graphFamilyFrom(g, d);
      if (fam && fam.table.description === familyDescription) return fam.constants;
    }
  throw Error(`the guard ${entry.name} takes no member of the family ${familyDescription.marker}`);
}

function graphProgramClosureFrom(g: GraphState, start: SourceFile): SourceFile[] {
  const files: SourceFile[] = [];
  const visit = (file: SourceFile): void => {
    if (files.includes(file) || !graphProgramFile(g, file)) return;
    files.push(file);
    for (const statement of file.statements) {
      if (!ts.isImportDeclaration(statement)) continue;
      const clause = statement.importClause;
      if (!clause || (clause.phaseModifier === ts.SyntaxKind.TypeKeyword)) continue;
      const bindings = clause.namedBindings;
      if (bindings && ts.isNamespaceImport(bindings)) {
        for (const declaration of (targetOf(g.checker, bindings.name)?.declarations ?? []).map(x => x.resolve()))
          if (declaration) visit(declaration.getSourceFile());
      }
      const names = [...(clause.name ? [clause.name] : []),
        ...(bindings && ts.isNamedImports(bindings) ? bindings.elements.filter(e => !e.isTypeOnly).map(e => e.name) : [])];
      for (const name of names)
        for (const declaration of (targetOf(g.checker, name)?.declarations ?? []).map(x => x.resolve())) {
          if (!declaration || !ts.isFunctionDeclaration(declaration) || !declaration.body) continue;
          visit(declaration.getSourceFile());
        }
    }
  };
  visit(start);
  return files;
}

function graphProgramClosure(g: GraphState): SourceFile[] {
  return graphProgramClosureFrom(g, g.client);
}

function graphScanSelection(g: GraphState, files: readonly SourceFile[]): Map<string, readonly TagValue[]> {
  const foundBy = new Map<string, Set<TagValue>>();
  const add = (description: FamilyDescription, value: TagValue): void => {
    const set = foundBy.get(description.marker) ?? new Set<TagValue>();
    foundBy.set(description.marker, set);
    set.add(value);
  };
  const constant = (expression: Node): void => {
    while (ts.isParenthesizedExpression(expression)) expression = expression.expression;
    if (!ts.isPropertyAccessExpression(expression) || !ts.isIdentifier(expression.name)) return;
    const declaration = targetOf(g.checker, expression.name)?.declarations[0]?.resolve();
    const description = declaration ? familyOfFile(declaration.getSourceFile().fileName) : null;
    if (!declaration || !ts.isEnumMember(declaration) || !description) return;
    const owner = declaration.parent;
    if (!ts.isEnumDeclaration(owner)) return;
    const family = g.cache.families.get(description);
    if (family ? !family.enums.includes(owner) : owner.name.text !== description.tag.constants.enum) return;
    const value = g.checker.getConstantValue(declaration);
    if (typeof value === description.tag.primitive && value !== undefined) add(description, value);
  };
  const seenAliases = new Set<Node>();
  const namedType = (type: TypeNode): void => {
    if (ts.isParenthesizedTypeNode(type)) namedType(type.type);
    else if (ts.isUnionTypeNode(type)) type.types.forEach(namedType);
    else if (ts.isTypeReferenceNode(type)) named(type);
  };
  const named = (reference: ts.TypeReferenceNode): void => {
    const name = graphMemberName(g, reference.typeName);
    if (!name) return;
    for (const d of (targetOf(g.checker, name)?.declarations ?? []).map(x => x.resolve())) {
      if (!d || !isHostFile(d.getSourceFile().fileName)) continue;
      if (isTypeAlias(d) && !d.typeParameters?.length && !seenAliases.has(d)) {
        seenAliases.add(d);
        namedType(d.type);
      }
      if (!ts.isInterfaceDeclaration(d)) continue;
      const fam = graphFamilyFrom(g, d);
      if (!fam) continue;
      const tag = fam.table.tagOf(d);
      const [argument] = reference.typeArguments ?? [];
      const values = tag.k === "literal" ? tag.values
        : tag.k === "parameter" && argument ? fam.literals(argument) ?? [] : [];
      for (const v of values) add(fam.table.description, v);
    }
  };
  const equality: readonly ts.SyntaxKind[] = [ts.SyntaxKind.EqualsEqualsEqualsToken,
    ts.SyntaxKind.ExclamationEqualsEqualsToken, ts.SyntaxKind.EqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsToken];
  const guardNames = new Set(activeFamilies().flatMap(d => d.guards.guards.map(gd => gd.name)));
  const guardName = (name: Identifier): void => {
    if (!guardNames.has(name.text)) return;
    const declaration = targetOf(g.checker, name)?.declarations[0]?.resolve();
    if (!declaration || !ts.isFunctionDeclaration(declaration) || !declaration.name) return;
    const entry = selectionGuard(declaration.getSourceFile().fileName, declaration.name.text);
    if (!entry) return;
    const constants = graphGuardConstants(g, declaration, entry);
    for (const tag of entry.tags) {
      const value = constants.find(c => c.name === tag)?.value;
      if (value !== undefined) add(familyOfGuard(entry), value);
    }
  };
  const visit = (node: Node): void => {
    if (ts.isBinaryExpression(node) && equality.includes(node.operatorToken.kind)) {
      constant(node.left);
      constant(node.right);
    }
    if (ts.isIdentifier(node)) guardName(node);
    if (ts.isCaseClause(node)) constant(node.expression);
    if (ts.isTypeReferenceNode(node)) named(node);
    node.forEachChild(visit);
  };
  files.forEach(visit);
  const memberSets = (type: TypeNode, out: TagValue[][], seen: Set<Node>): void => {
    if (ts.isParenthesizedTypeNode(type)) return memberSets(type.type, out, seen);
    if (ts.isUnionTypeNode(type)) return type.types.forEach(t => memberSets(t, out, seen));
    if (!ts.isTypeReferenceNode(type)) return;
    const name = graphMemberName(g, type.typeName);
    if (!name) return;
    for (const d of (targetOf(g.checker, name)?.declarations ?? []).map(x => x.resolve())) {
      if (!d || !isHostFile(d.getSourceFile().fileName)) continue;
      if (isTypeAlias(d) && !d.typeParameters?.length && !seen.has(d)) {
        seen.add(d);
        memberSets(d.type, out, seen);
      }
      if (!ts.isInterfaceDeclaration(d)) continue;
      const fam = graphFamilyFrom(g, d);
      const tag = fam?.table.tagOf(d);
      const [argument] = type.typeArguments ?? [];
      const values = fam && tag?.k === "parameter" && argument ? fam.literals(argument) : null;
      if (values && values.length > 1) out.push([...values]);
    }
  };
  for (const family of g.cache.families.values()) {
    const found = foundBy.get(family.table.description.marker);
    if (!found) continue;
    const done = new Set<TagValue>();
    const open: TagValue[][] = [];
    const pending = [...found];
    while (pending.length) {
      for (let t = pending.pop(); t !== undefined; t = pending.pop()) {
        if (done.has(t)) continue;
        done.add(t);
        const source = family.table.shapes.get(t);
        if (!source) continue;
        for (const member of family.table.sourceMembers(source))
          for (const element of member.members)
            if (ts.isPropertySignatureDeclaration(element) && element.type) memberSets(element.type, open, new Set());
      }
      for (let i = open.length - 1; i >= 0; i--) {
        const set = open[i];
        if (!set || !set.some(v => found.has(v))) continue;
        open.splice(i, 1);
        for (const v of set) if (!found.has(v)) { found.add(v); pending.push(v); }
      }
    }
  }
  return new Map([...foundBy].map(([marker, values]) => [marker, [...values].sort(compareTags)]));
}

function graphScan(g: GraphState): Map<string, readonly TagValue[]> {
  return g.cache.scanned ??= graphScanSelection(g, graphProgramClosure(g));
}

function graphFamilyOf(g: GraphState, node: InterfaceDeclaration): { table: FamilyTable; selection: ReadonlySet<TagValue> } | null {
  const found = graphFamilyFrom(g, node);
  if (!found) return null;
  const marker = found.table.description.marker;
  const given = g.services.policy.familySelection;
  const selected = given ? given(marker) : graphScan(g).get(marker);
  const set = g.cache.selectionSets.get(marker) ?? new Set(selected ?? []);
  g.cache.selectionSets.set(marker, set);
  return { table: found.table, selection: set };
}

function graphEnumTypeAt(g: GraphState, identifier: Identifier, at: SourceFile, span: Span): TypeTerm | null {
  const enums = graphEnumsOf(g, identifier);
  if (!enums) return null;
  const what = `${g.idOf(at)}#${identifier.text}`;
  const members = graphEnumMembersOf(g, enums, what);
  if (isHostFile(at.fileName) && !members.every(m => typeof m.value === "string"))
    return { k: "atom", name: "number", span };
  const parts = members.map((m): TypeTerm =>
    m.value === undefined ? { k: "atom", name: "number", span } : literalTerm(m.value, span));
  return parts.length ? { k: "union", parts, span } : { k: "atom", name: "never", span };
}

function graphEnumerated(g: GraphState, node: TypeNode, span: Span): TypeTerm | null {
  if (ts.isTypeQueryNode(node) && !node.typeArguments?.length) {
    const named = graphMemberName(g, node.exprName);
    const enums = named ? graphEnumsOf(g, named) : null;
    return named && enums ? enumMembersTerm(graphEnumMembersOf(g, enums, named.text), span, graphEnumReverse(g, enums, enums[0]?.name.text ?? named.text)) : null;
  }
  if (!ts.isTypeReferenceNode(node) || !ts.isQualifiedName(node.typeName)) return null;
  const owner = graphMemberName(g, node.typeName.left);
  const enums = owner ? graphEnumsOf(g, owner) : null;
  if (!owner || !enums) return null;
  const name = node.typeName.right.text;
  const member = graphEnumMembersOf(g, enums, owner.text).find(m => m.name === name);
  if (!member) throw Error(`${owner.text} has no member ${name}`);
  return member.value === undefined ? { k: "atom", name: "number", span } : literalTerm(member.value, span);
}

function graphResolveDeclaration(g: GraphState, identifier: Identifier, what: string): Node {
  return resolutionResolveDeclaration((id, w) => graphResolveDeclarations(g, id, w), identifier, what);
}

function graphAwaited(g: GraphState, reference: ts.TypeReferenceNode): boolean {
  if (!ts.isIdentifier(reference.typeName)) return false;
  const target = targetOf(g.checker, reference.typeName);
  const declarations = target?.declarations.map(d => d.resolve()) ?? [];
  const [only] = declarations;
  return declarations.length === 1 && !!only && isTypeAlias(only) &&
    only.name.text === "Awaited" && g.libraryFile(only.getSourceFile());
}

function graphAssociatedAlong(g: GraphState, node: TypeAliasDeclaration, seen: Set<TypeAliasDeclaration>): boolean {
  if (seen.has(node)) return false;
  seen.add(node);
  const visit = (part: Node): boolean => {
    if (ts.isTypeReferenceNode(part)) {
      if (graphAwaited(g, part)) return true;
      const target = ts.isIdentifier(part.typeName) ? targetOf(g.checker, part.typeName)?.declarations[0]?.resolve() : undefined;
      if (target && isTypeAlias(target) && graphAssociatedAlong(g, target, seen)) return true;
    }
    return part.forEachChild(visit) ?? false;
  };
  return visit(node.type);
}

function graphAssociatedAlias(g: GraphState, node: TypeAliasDeclaration): boolean {
  const known = g.cache.associated.get(node);
  if (known !== undefined) return known;
  const result = graphAssociatedAlong(g, node, new Set());
  g.cache.associated.set(node, result);
  return result;
}

function graphDeclarationOf(g: GraphState, nodes: readonly Node[], what: string): TypeDeclaration {
  return resolutionDeclarationOf((n, w) => graphClean(g, n, w), g.idOf, g.cache.partners, g.cache.aliasNodes,
    n => graphIdentityOf(g, n), nodes, what);
}

function graphLookup(g: GraphState, identifier: Identifier, what: string): TypeDeclaration {
  return resolutionLookup((id, w) => graphResolveDeclarations(g, id, w), (ns, w) => graphDeclarationOf(g, ns, w), identifier, what);
}

function graphAliasOf(g: GraphState, reference: ts.TypeReferenceNode): TypeAliasDeclaration | null {
  return resolutionAliasOf((id, w) => graphLookup(g, id, w), ts.isIdentifier(reference.typeName)
    ? reference.typeName : graphAmbientQualifiedType(g, reference.typeName));
}

function graphDefineSpec(g: GraphState, definition: TypeDefinition): void {
  if (g.outputs.specDefinitions.some(d => d.declaration.module === definition.declaration.module &&
      d.declaration.name === definition.declaration.name)) return;
  g.outputs.specDefinitions.push(definition);
  for (const named of namedDefinitions(definition)) graphDefineSpec(g, named);
}

function graphStatedType(g: GraphState, nodes: readonly (Node | undefined)[]): TypeEntry | null {
  const entry = resolutionStatedType(g.libraryFile, nodes, g.contracts.types);
  if (entry !== null && g.contracts.userEntries.has(entry) && entry.meta !== undefined) {
    const firstNode = nodes.find((n): n is Node => n !== undefined);
    const pkgPin: CheckedPackagePin | null = entry.meta.packagePin !== undefined && firstNode !== undefined
      ? verifyPackagePin(firstNode.getSourceFile().fileName, entry.meta.packagePin, entry.meta)
      : null;
    const prov = provenanceForEntry(
      g.contracts, entry, "type",
      { declModule: entry.definition.declaration.module, declName: entry.definition.declaration.name },
      entry.parts.map(p => `[${p.origin}] ${p.heading}`), entry.meta, pkgPin,
    );
    if (prov !== null) g.services.observations.contractUsed?.(prov);
  }
  return entry;
}

function graphIsStatedType(g: GraphState, identifier: Identifier): boolean {
  return graphStatedType(g, (targetOf(g.checker, identifier)?.declarations ?? []).map(d => d.resolve())) !== null;
}

function graphLibrary(g: GraphState, identifier: Identifier, what: string): LibraryType | null {
  return resolutionLibrary(g.checker, ns => graphStatedType(g, ns), def => graphDefineSpec(g, def), g.libraryFile,
    (n, w) => graphClean(g, n, w), g.idOf, g.exactOptional, identifier, what);
}
function graphEquation(g: GraphState, reading: DeclarationReading, node: TypeDeclaration): TypeTerm | null {
  const source = node.getSourceFile();
  const parts = g.cache.partners.get(node) ?? [node];
  const isLib = ts.isInterfaceDeclaration(node) && !node.typeParameters?.length &&
    parts.every(part => g.libraryFile(part.getSourceFile()));
  if (isLib && node.name.text === "Function") return { k: "callable", span: [node.getStart(source), node.end] };
  if (isLib && node.name.text === "Error") {
    const membersList = parts.flatMap(part => ts.isInterfaceDeclaration(part)
      ? part.members.map(m => m.getText(part.getSourceFile()).trim()) : []);
    if (membersList.some(m => !reviewedErrorMembers.includes(m)))
      throw Error(`the library's Error declares a member not reviewed: ${membersList.filter(m => !reviewedErrorMembers.includes(m)).join(" ")}`);
    return errorInstance([node.getStart(source), node.end]);
  }
  return isLib ? graphLibraryRegExp(g, reading, node.name.text, parts) : null;
}

function graphLibraryRegExp(g: GraphState, reading: DeclarationReading, name: string, parts: readonly TypeDeclaration[]): TypeTerm | null {
  if (name === "RegExp") {
    const membersList = parts.flatMap(part => ts.isInterfaceDeclaration(part)
      ? part.members.map(m => m.getText(part.getSourceFile()).trim()) : []);
    for (const { name: member, text } of reviewedRegExpMembers)
      if (!membersList.includes(text)) throw Error(`RegExp.${member} is not declared as reviewed: ${text}`);
  }
  return libraryRegExpTerm(name, () => { graphNativeMatches(g); return graphRegexpKeys(g, reading); });
}

function graphCheckCaptures(g: GraphState, node: Node): void {
  const erased = graphReadsErasedAnnotation(g, node);
  if (erased === "SafeInt")
    throw Error("TypeScript evaluates this form reading the verifier's `SafeInt` as `number`, which erases it: " +
      "a computed type, a key type or a mapped type over `SafeInt` is outside the fragment");
  if (erased === "Dense")
    throw Error("TypeScript evaluates this form reading the verifier's `Dense<T>` as `T`, which erases it: " +
      "a computed type, a key type or a mapped type over `Dense` is outside the fragment");
  const visit = (n: Node): void => {
    if (ts.isTypeReferenceNode(n)) {
      const typeName = n.typeName;
      if (ts.isIdentifier(typeName)) {
        const spelling = typeName.text;
        for (const d of graphTypeDeclarationsOf(g, typeName))
          if (graphInBlock(d)) {
            const what = `${g.idOf(d.getSourceFile())}#${spelling}`;
            for (const p of graphCapturedOf(g, d)) graphCapturedAt(g, n, what)(p);
          }
      }
    }
    n.forEachChild(visit);
  };
  visit(node);
}

function graphKeyTypeOf(g: GraphState, node: TypeNode): TypeTerm | null {
  graphCheckCaptures(g, node);
  const type = g.checker.getTypeFromTypeNode(node);
  return type ? literalUnion(type, [node.getStart(node.getSourceFile()), node.end]) : null;
}

function graphMappedModifiersOf(g: GraphState, node: ts.MappedTypeNode): MappedMember[] | null {
  graphCheckCaptures(g, node);
  const type = g.checker.getTypeFromTypeNode(node);
  const mappedMembers: MappedMember[] = [];
  if (type) {
    for (const p of g.checker.getPropertiesOfType(type)) {
      mappedMembers.push({ name: p.name,
        optional: (p.flags & SymbolFlags.Optional) !== 0, readonly: compatibilityMappedReadonly(p) });
    }
  }
  return mappedMembers.length ? mappedMembers : null;
}

function graphLiteralKeyOf(g: GraphState, name: Identifier | ts.PropertyAccessExpression): string | null {
  const type = g.checker.getTypeAtLocation(name);
  if (!type) return null;
  if (isStringLiteralType(type)) return type.value;
  if (isNumberLiteralType(type) && Number.isFinite(type.value)) return numericKey(String(type.value));
  return null;
}

function graphIsLibraryValue(g: GraphState, name: Identifier): boolean {
  return resolutionIsLibraryValue(g.checker, g.libraryFile, name);
}

function graphSymbolOf(g: GraphState, written: Identifier | ts.PropertyAccessExpression): number {
  return resolutionSymbolOf((id, w) => graphResolveDeclaration(g, id, w), (n, w) => graphClean(g, n, w),
    g.idOf, id => graphIsLibraryValue(g, id), g.outputs.symbolIndex, g.outputs.symbols, written);
}

function graphPrivateOf(g: GraphState, member: Node): number {
  return resolutionPrivateOf(g.idOf, g.outputs.symbolIndex, g.outputs.symbols, member);
}

function graphPrivateNameOf(g: GraphState, name: ts.PrivateIdentifier): number {
  return resolutionPrivateNameOf(g.checker, m => graphPrivateOf(g, m), name);
}

function graphIsLibraryDecl(g: GraphState, node: Node): boolean {
  return g.libraryFile(node.getSourceFile());
}

function graphIsComputedAlias(g: GraphState, node: Node): node is TypeAliasDeclaration {
  return computedAlias(node, ref => graphAliasOf(g, ref), new Set(), n => graphIsLibraryDecl(g, n));
}

function graphResolveDeclRef(g: GraphState, reference: ts.TypeReferenceNode | ts.ExpressionWithTypeArguments): TypeDeclaration | null {
  const name = ts.isTypeReferenceNode(reference)
    ? (ts.isIdentifier(reference.typeName) ? reference.typeName : graphAmbientQualifiedType(g, reference.typeName))
    : (ts.isIdentifier(reference.expression) ? reference.expression : null);
  if (!name) return null;
  try {
    const decls = graphTypeDeclarationsOf(g, name).filter(isTypeDeclaration);
    if (!decls.length || decls.every(d => graphIsLibraryDecl(g, d))) return null;
    return graphDeclarationOf(g, decls, name.text);
  } catch (error) {
    passToolFailure(error);
    return null;
  }
}

function graphComputedMembers(g: GraphState, node: TypeDeclaration): boolean {
  const cached = g.cache.computedMembersCache.get(node);
  if (cached !== undefined) return cached;
  const result = elaborationComputedMembers(
    g.cache.partners,
    ref => graphAliasOf(g, ref),
    node,
    n => graphIsLibraryDecl(g, n),
    ref => graphResolveDeclRef(g, ref),
    new Set(),
    g.cache.computedMembersCache,
  );
  g.cache.computedMembersCache.set(node, result);
  return result;
}

function graphComputedBounds(g: GraphState, node: TypeDeclaration, seen: Set<Node> = new Set()): boolean {
  const cached = g.cache.computedBoundsCache.get(node);
  if (cached !== undefined) return cached;
  if (isTypeAlias(node) || !node.typeParameters?.length || seen.has(node)) return false;
  seen.add(node);
  const names = new Set(node.typeParameters.map(p => p.name.text));
  const mentions = (part: Node): boolean =>
    (ts.isTypeReferenceNode(part) && ts.isIdentifier(part.typeName) && names.has(part.typeName.text)) ||
    (part.forEachChild(c => mentions(c) || undefined) ?? false);
  const hasComputed = (part: Node): boolean => {
    if (ts.isTypeNode(part) && !ts.isExpressionWithTypeArguments(part) && mentions(part)) {
      if (computedForm(part) !== null || ts.isMappedTypeNode(part)) return true;
      if (ts.isTypeReferenceNode(part)) {
        const alias = graphAliasOf(g, part);
        if (alias && graphIsComputedAlias(g, alias)) return true;
        if (ts.isIdentifier(part.typeName)) {
          const decls = graphTypeDeclarationsOf(g, part.typeName).filter(isTypeDeclaration);
          if (decls.some(d => graphComputedMembers(g, d) || graphComputedBounds(g, d, new Set(seen)))) return true;
        }
      }
    }
    return part.forEachChild(c => hasComputed(c) || undefined) ?? false;
  };
  const result = (g.cache.partners.get(node) ?? [node]).some(part =>
    (part.typeParameters ?? []).some(p =>
      (!!p.constraint && hasComputed(p.constraint)) || (!!p.defaultType && hasComputed(p.defaultType))));
  g.cache.computedBoundsCache.set(node, result);
  return result;
}

function graphIsComputedGenericFunction(g: GraphState, node: ts.FunctionDeclaration | ts.MethodSignatureDeclaration): boolean {
  if (!node.typeParameters?.length) return false;
  const names = new Set(node.typeParameters.map(p => p.name.text));
  const mentions = (part: Node): boolean =>
    (ts.isTypeReferenceNode(part) && ts.isIdentifier(part.typeName) && names.has(part.typeName.text)) ||
    (part.forEachChild(c => mentions(c) || undefined) ?? false);
  const hasComputed = (part: Node): boolean => {
    if (ts.isTypeNode(part) && !ts.isExpressionWithTypeArguments(part) && mentions(part)) {
      if (computedForm(part) !== null || ts.isMappedTypeNode(part)) return true;
      if (ts.isTypeReferenceNode(part)) {
        const alias = graphAliasOf(g, part);
        if (alias && graphIsComputedAlias(g, alias)) return true;
        if (ts.isIdentifier(part.typeName)) {
          const decls = graphTypeDeclarationsOf(g, part.typeName).filter(isTypeDeclaration);
          if (decls.some(d => graphComputedMembers(g, d) || graphComputedBounds(g, d))) return true;
        }
      }
    }
    return part.forEachChild(c => hasComputed(c) || undefined) ?? false;
  };
  return node.typeParameters.some(p => (!!p.constraint && hasComputed(p.constraint)) || (!!p.defaultType && hasComputed(p.defaultType))) ||
    node.parameters.some(p => !!p.type && hasComputed(p.type)) ||
    (!!node.type && hasComputed(node.type));
}

function graphRegisterFunctionRequires(g: GraphState, source: SourceFile, what: string): TermScope["functionRequires"] {
  if (!graphProjectFile(g, source)) return undefined;
  return (fnNode, clauses, forms, paramNames, hasReceiver): Extract<TypeTerm, { k: "function" }>[] => {
    const span: Span = [fnNode.getStart(source), fnNode.end];
    const out: Extract<TypeTerm, { k: "function" }>[] = [];
    for (const f of forms) {
      const eff: CallEffect = f.effect.spec !== undefined
        ? { exits: f.effect.exits, promise: f.effect.promise, requires: f.effect.requires, pre: f.effect.pre, spec: f.effect.spec }
        : { exits: f.effect.exits, promise: f.effect.promise, requires: f.effect.requires, pre: f.effect.pre };
      g.work.pendingFunctionRequires.set(eff, { clauses, paramNames, hasReceiver, span, what });
      out.push({ k: "function", effect: eff, receiver: f.receiver, params: f.params, rest: f.rest, result: f.result, span: f.span });
    }
    return out;
  };
}

function graphInstanceOf(g: GraphState, node: TypeDeclaration, args: readonly TypeTerm[], use: Node | null, span: Span): TypeTerm {
  return elaborationInstanceOf(g.work.instances, g.work.instanceByKey, n => graphIdentityOf(g, n), node, args, use, span);
}

function graphValueScope(g: GraphState, reading: DeclarationReading, node: Node, what: string, binders: string[] = [],
    captured?: (parameter: ts.TypeParameterDeclaration) => TypeTerm, effectBinders: string[] = []): TermScope {
  const source = node.getSourceFile();
  const functionRequires = graphRegisterFunctionRequires(g, source, what);
  return {
    source,
    annotation: false,
    ...(g.exactOptional.exactOptional === undefined ? {} : { exactOptional: g.exactOptional.exactOptional }),
    awaited: ref => graphAwaited(g, ref),
    stated: part => graphStatement(g, reading, part, null),
    fresh: part => graphStatement(g, reading, part, null, "Fresh"),
    safeInt: ref => graphSafeIntRef(g, ref),
    dense: ref => graphDenseRef(g, ref),
    footprint: ref => ts.isIdentifier(ref.typeName) && graphVerifierAlias(g, ref.typeName) === "Footprint",
    atMost: ref => ts.isIdentifier(ref.typeName) && graphVerifierAlias(g, ref.typeName) === "AtMost",
    join: ref => ts.isIdentifier(ref.typeName) && graphVerifierAlias(g, ref.typeName) === "Join",
    isEffectParam: name => effectBinders.includes(name),
    ...(functionRequires ? { functionRequires } : {}),
    associatedAlias: part => {
      const target = ts.isIdentifier(part.typeName) ? targetOf(g.checker, part.typeName)?.declarations[0]?.resolve() : undefined;
      return target && isTypeAlias(target) && graphAssociatedAlias(g, target) ? target : null;
    },
    equation: (reference) => {
      const alias = reference.reference.target && g.cache.aliasNodes.get(aliasKey(reference.reference.target));
      const parameters = alias ? graphParametersOf(g, alias).map(p => p.name.text) : [];
      if (!alias || reference.args.length !== parameters.length) return null;
      let body = alias.type;
      while (ts.isParenthesizedTypeNode(body)) body = body.type;
      if (!(ts.isArrayTypeNode(body) || ts.isTupleTypeNode(body) || ts.isTypeReferenceNode(body) ||
          (ts.isTypeOperatorNode(body) && body.operator === ts.SyntaxKind.ReadonlyKeyword)))
        return null;
      return g.instantiateAt(reading, alias, reference.args, null)(body);
    },
    symbol: w => graphSymbolOf(g, w),
    literalKey: w => graphLiteralKeyOf(g, w),
    computed: (part, pos, read) => computedType(graphComputedContext(g, reading), part, pos, read),
    mappedTransform: (mappedNode, objectNode, keyName) =>
      graphMakeMappedTransform(g, reading, g.valueScope(reading, node, what, binders, captured), mappedNode, objectNode, keyName),
    keys: n => graphKeyTypeOf(g, n),
    modifiers: n => graphMappedModifiersOf(g, n),
    enumerated: (n, sp) => graphEnumerated(g, n, sp),
    fail: (_node, message) => { throw Error(`${message} in ${what}`); },
    named: (part, pos, read) => {
      const name = graphMemberName(g, part.typeName);
      if (!name) throw Error(`a qualified type reference in ${what}`);
      if (ts.isIdentifier(part.typeName) && binders.includes(name.text) &&
          !graphTypeDeclarationsOf(g, name).some(isTypeDeclaration)) {
        if (part.typeArguments?.length) throw Error(`type parameter applied as constructor: ${name.text}`);
        return { k: "binder", name: name.text, span: pos };
      }
      const enumType = graphEnumTypeAt(g, name, source, pos);
      if (enumType) {
        if (part.typeArguments?.length) throw Error(`an enum type takes no type arguments: ${name.text}`);
        return enumType;
      }
      const known = graphLibrary(g, name, `${g.idOf(source)}#${name.text}`);
      if (known) return libraryTerm(known, libraryArguments(known, part.typeArguments ?? [], read, n => graphKeyTypeOf(g, n)), pos,
        message => { throw Error(`${message} in ${what}`); });
      const targetNode = graphLookup(g, name, `${g.idOf(source)}#${name.text}`);
      if (graphIsComputedAlias(g, targetNode)) return computedType(graphComputedContext(g, reading), part, pos, read);
      const args = part.typeArguments ?? [];
      const target = `${graphIdentityOf(g, targetNode).module}#${name.text}`;
      const argTerms = withoutMeaning(args, graphMeaningless(g, name), arg => read(arg),
        (_arg, message) => { throw Error(message); }, false, n => effectBinders.includes(n));
      const completed = graphCompleteArguments(g, reading, targetNode, argTerms, part, target, captured ?? (parameter => {
        if (!binders.includes(parameter.name.text))
          throw Error(`${target} closes over the type parameter ${parameter.name.text}, which ${what} does not bind`);
        return graphCapturedAt(g, part, target)(parameter);
      }));
      if (graphComputedMembers(g, targetNode)) return graphInstanceOf(g, targetNode, completed, part, pos);
      g.outputs.valueStarts.push(targetNode);
      return { k: "reference", reference: { name: name.text, span: pos,
        arguments: args.map((arg): Span => [arg.getStart(source), arg.end]), target: graphIdentityOf(g, targetNode) },
        args: completed, span: pos };
    },
  };
}

function graphBindersOf(g: GraphState, reading: DeclarationReading, parameters: readonly ts.TypeParameterDeclaration[] | undefined, node: Node, what: string): {
  names: string[];
  effectNames: string[];
  typeParams: SourceTypeParameter<TypeTerm>[];
} {
  const names: string[] = [];
  const effectNames: string[] = [];
  const typeParams: SourceTypeParameter<TypeTerm>[] = [];
  for (const p of parameters ?? []) {
    if (p.defaultType) throw Error(`a type parameter default of an imported value is outside the fragment: ${what}`);
    if (graphAtMostConstraint(g, p) !== null) {
      effectNames.push(p.name.text);
      continue;
    }
    const bound = p.constraint ? typeTerm(g.valueScope(reading, node, what, [...names], undefined, [...effectNames]), p.constraint, p) : null;
    names.push(p.name.text);
    typeParams.push({ name: p.name.text, bound, resolution: null });
  }
  return { names, effectNames, typeParams };
}

function graphSkipParenthesized(e: Node): Node {
  return ts.isParenthesizedExpression(e) ? graphSkipParenthesized(e.expression) : e;
}

function graphValueOf(g: GraphState, reading: DeclarationReading, declared: readonly Node[], what: string, guard: GuardEntry | null = null, bound: boolean = false): Omit<ValueRoot, "binding"> {
  let external = false;
  for (const n of declared) {
    if (!graphProgramFile(g, n.getSourceFile()) || graphAmbient(n)) { external = true; break; }
  }
  const nested = { ...reading, externalReads: reading.externalReads + (external ? 1 : 0) };
  const read = graphValueRead(g, nested, declared, what, bound);
  if (external) {
    g.outputs.externalTypes.push({ what, type: read.type });
    for (const tp of read.typeParams)
      if (tp.bound) g.outputs.externalTypes.push({ what: `${what}<${tp.name}>`, type: tp.bound, invariant: true });
  }
  return declared.some(n => isHostFile(n.getSourceFile().fileName))
    ? { ...read, type: graphGuardReading(g, declared, hostBrands(read.type, true, id => graphIsBrand(g, id), message => { throw Error(`${message} in ${what}`); }), guard) }
    : read;
}

function graphGuardReading(g: GraphState, declared: readonly Node[], type: TypeTerm, guard: GuardEntry | null): TypeTerm {
  const [node] = declared;
  if (!node || declared.length !== 1 || !ts.isFunctionDeclaration(node) || !node.name || !node.type ||
      !ts.isTypePredicateNode(node.type)) return type;
  const forms = type.k === "intersection" ? type.parts : [type];
  const plain = forms.filter((f): f is Extract<TypeTerm, { k: "function" }> => f.k === "function" && f.effect.promise === null);
  const [one] = plain;
  if (!one || plain.length !== 1) throw Error(`the guard ${node.name.text} has no one plain signature`);
  const entry = guard;
  const stated = compilerApiFile(node.getSourceFile().fileName) &&
      installationPath(node.getSourceFile().fileName) === "dist/api/sync/api.d.ts"
    ? statedGuards.find(gd => gd.name === node.name?.text) : undefined;
  if (stated) {
    if (node.getText(node.getSourceFile()).trim() !== stated.text)
      throw Error(`the stated guard ${stated.name} is not declared as reviewed: ${stated.text}`);
    const promises = forms.filter((f): f is Extract<TypeTerm, { k: "function" }> => f.k === "function" && f.effect.promise !== null);
    const [promise] = promises;
    if (!promise || promises.length !== 1) throw Error(`the stated guard ${stated.name} has no one promise signature`);
    return { k: "intersection", span: one.span, parts: [{ ...one, effect: emptyEffect },
      { ...promise, effect: footprintEffect(emptyFootprint, { promise: promise.effect.promise }) }] };
  }
  if (!entry || entry.name !== node.name.text) return one;
  const constants = graphGuardConstants(g, node, entry);
  const values = entry.tags.map(name => {
    const value = constants.find(c => c.name === name)?.value;
    if (value === undefined) throw Error(`the family's constants hold no ${name}, a tag of ${entry.name}`);
    return value;
  });
  const span = one.span;
  let promised: TypeTerm;
  if (entry.kind === "tag") {
    const parts = values.map(v => literalTerm(v, span));
    const [only] = parts;
    promised = only && parts.length === 1 ? only : parts.length ? { k: "union", parts, span } : { k: "atom", name: "never", span };
  } else {
    const name = `guard.${entry.name}`;
    const marker = familyOfGuard(entry).marker;
    const promises = g.cache.guardPromises.get(marker) ?? new Map<string, readonly TagValue[]>();
    g.cache.guardPromises.set(marker, promises);
    promises.set(name, values);
    promised = { k: "reference", span, args: [], reference: { name, span, arguments: [],
      target: { module: `tscert/family/${marker}`, name, span: [0, 0] } } };
  }
  const rest: TypeTerm = { k: "atom", name: "unknown", span };
  const plainForm = { ...one, effect: emptyEffect };
  const promiseForm = { ...one, effect: footprintEffect(emptyFootprint, { promise: { guards: { param: 0 } } }), result: promised };
  return { k: "intersection", span, parts: [plainForm, promiseForm, { ...plainForm, rest }, { ...promiseForm, rest }] };
}

function graphValueRead(g: GraphState, reading: DeclarationReading, declared: readonly Node[], what: string, bound: boolean): Omit<ValueRoot, "binding"> {
  const nodes = declared.filter(n => !ts.isInterfaceDeclaration(n) && !isTypeAlias(n));
  g.outputs.valueDeclarations.push(...nodes);
  const [node] = nodes;
  if (!node) throw Error(`unresolved value ${what}`);
  const source = node.getSourceFile();
  const span: Span = [node.getStart(source), node.end];
  const builder = compilerApiFile(source.fileName) ? installationPath(source.fileName) : null;
  if (builder !== null && hostNodeBuilders.includes(builder))
    throw Error(`${what} builds nodes outside the node invariant, which the compiler-API contract refuses (${builder})`);
  const enums = nodes.filter(ts.isEnumDeclaration);
  if (enums.length) {
    if (enums.length !== nodes.length) throw Error(`TypeScript found ${nodes.length} declarations for ${what}`);
    if (enums.some(e => e.modifiers?.some(m => m.kind === ts.SyntaxKind.ConstKeyword)))
      throw Error(`the imported const enum ${what} has no object: its reads are its members' values, which TypeScript inlines`);
    const name = enums[0]?.name.text ?? what;
    if (enums.some(e => isHostFile(e.getSourceFile().fileName)) && !graphReadableHostEnum(g, enums, name, bound))
      throw Error(`the host enum ${name} is not one the compiler-API contract reads (compiler-api.mts), nor a family's tag enum its runtime object matches`);
    return { declaration: { module: g.idOf(source), name, span }, construct: false, typeParams: [],
      type: enumMembersTerm(graphEnumMembersOf(g, enums, what), span, graphEnumReverse(g, enums, name)) };
  }
  if (nodes.length > 1) {
    const overloads = nodes.filter((n): n is ts.FunctionDeclaration => ts.isFunctionDeclaration(n) && !n.body);
    if (!overloads.length || !nodes.every(ts.isFunctionDeclaration) || nodes.length - overloads.length > 1)
      throw Error(`TypeScript found ${nodes.length} declarations for ${what}`);
    for (const n of nodes) {
      if (ts.isFunctionDeclaration(n) && statedResult(g.valueScope(reading, n, what), n.type, n).stated)
        throw Error(`a statement (\`Effects\`) on an overloaded declaration is outside the fragment: ${what}`);
      if (ts.isFunctionDeclaration(n) && graphWrittenClauses(g, n).length > 0)
        throw Error(`a precondition (\`@requires\`) on an overloaded declaration is outside the fragment: ${what}`);
      const nFile = n.getSourceFile();
      const nTrivia = nFile.text.slice(n.pos, n.getStart(nFile));
      if (graphProjectFile(g, nFile) && ensuresTags(nTrivia).length > 0)
        throw Error(`a postcondition (\`@ensures\`) on an overloaded declaration is outside the fragment: ${what}`);
      if (graphProjectFile(g, nFile) && callbackRequiresTags(nTrivia).length > 0)
        throw Error(`a callback precondition (\`@callbackRequires\`) on an overloaded declaration is outside the fragment: ${what}`);
    }
    if (overloads.length > 1) {
      const [first] = overloads;
      const parametersText = (o: ts.FunctionDeclaration): string =>
        (o.typeParameters ?? []).map(p => p.getText(o.getSourceFile())).join(",");
      if (first && overloads.some(o => parametersText(o) !== parametersText(first) ||
          (!!first.typeParameters?.length && o.getSourceFile() !== first.getSourceFile())))
        throw Error(`an overloaded generic function whose overloads state different type parameters is outside the fragment: ${what}`);
      const firstTypeParams = first?.typeParameters;
      if (firstTypeParams?.length)
        for (const part of firstTypeParams) graphClean(g, part, `${g.idOf(source)}#${first?.name?.text ?? what}`);
      const { names, typeParams } = graphBindersOf(g, reading, first?.typeParameters, first ?? node, what);
      const forms: FunctionTerm[] = [];
      for (const o of overloads) {
        const at: Span = [o.getStart(source), o.end];
        for (const part of [...o.parameters, ...(o.type ? [o.type] : [])])
          graphClean(g, part, `${g.idOf(source)}#${o.name?.text ?? what}`);
        forms.push(...signatures(g.valueScope(reading, o, what, names), o.parameters, o.type, o, at, true));
      }
      return { declaration: { module: g.idOf(source), name: overloads[0]?.name?.text ?? what, span },
        construct: false, typeParams, type: oneTerm(forms, span) };
    }
    return graphValueOf(g, reading, overloads, what);
  }
  const graphCallableValue = (
    fn: ts.FunctionDeclaration | ts.ArrowFunction | ts.FunctionExpression,
    declaration: DeclarationIdentity,
    own: boolean,
    readRequires: boolean = own,
  ): Omit<ValueRoot, "binding"> => {
    const { names, effectNames, typeParams } = graphBindersOf(g, reading, fn.typeParameters, fn, what);
    const clauses = readRequires ? closureTags(fn, "requires") : [];
    const synchronous = !fn.modifiers?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword);
    const plainNames = synchronous && fn.parameters.every(clauseParameterName);
    const firstParam = fn.parameters[0];
    const firstParamName = firstParam?.name;
    const invariants: ImportedInvariants = {
      receiver: !ts.isArrowFunction(fn) && !!firstParamName && ts.isIdentifier(firstParamName) && firstParamName.text === "this",
      params: fn.parameters.map(p => own && synchronous && plainParameter(p)),
      kept: fn.parameters.map(p => own && synchronous && plainParameter(p) && parameterKept(p, fn.body)),
      result: own && synchronous,
      ensures: own ? closureTags(fn, "ensures") : [],
      ensuresParameters: plainNames
        ? fn.parameters.map(p => ts.isIdentifier(p.name) ? p.name.text : "") : null };
    if (clauses.length > 0 || own)
      g.services.observations.requires?.(declaration, clauses,
        plainNames ? fn.parameters.map(p => ts.isIdentifier(p.name) ? p.name.text : "") : null, invariants);
    return { declaration, construct: false, typeParams,
      type: oneTerm(signature(g.valueScope(reading, fn, what, names, undefined, effectNames), fn.parameters, fn.type, fn, span, true), span) };
  };
  if (ts.isFunctionDeclaration(node) && node.name) {
    for (const part of [...(node.typeParameters ?? []), ...node.parameters, ...(node.type ? [node.type] : [])])
      graphClean(g, part, `${g.idOf(source)}#${node.name.text}`);
    const declaration = { module: g.idOf(source), name: node.name.text, span };
    const own = graphProgramFile(g, source) && !graphAmbient(node) && !!node.body;
    const projectFile = graphProjectFile(g, source);
    const trivia = source.text.slice(node.pos, node.getStart(source));
    const writtenEnsures = projectFile ? ensuresTags(trivia) : [];
    if (!own && writtenEnsures.length > 0)
      throw Error(`\`@ensures\` outside the program's sources, or in an ambient declaration, states a postcondition of code no run checks: ${what}`);
    if (!own && projectFile && callbackRequiresTags(trivia).length > 0)
      throw Error(`\`@callbackRequires\` outside the program's sources, or in an ambient declaration, states a guarantee of code no run checks: ${what}`);
    const clauses = graphWrittenClauses(g, node);
    const synchronous = !node.modifiers?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword);
    const plainNames = synchronous && node.parameters.every(clauseParameterName);
    const firstParam = node.parameters[0];
    const firstParamName = firstParam?.name;
    const invariants: ImportedInvariants = {
      receiver: !!firstParamName && ts.isIdentifier(firstParamName) && firstParamName.text === "this",
      params: node.parameters.map(p => (own || projectFile) && synchronous && plainParameter(p)),
      kept: node.parameters.map(p => own && synchronous && plainParameter(p) && parameterKept(p, node.body)),
      result: own && synchronous, ensures: own ? writtenEnsures : [],
      ensuresParameters: synchronous && node.parameters.every(p => !p.dotDotDotToken && ts.isIdentifier(p.name))
        ? node.parameters.map(p => ts.isIdentifier(p.name) ? p.name.text : "") : null };
    const recordObservation = (): void => {
      if (clauses.length > 0 || own || (projectFile && synchronous && node.parameters.some(plainParameter)))
        g.services.observations.requires?.(declaration, clauses,
          plainNames ? node.parameters.map(p => ts.isIdentifier(p.name) ? p.name.text : "") : null, invariants);
    };
    const readPoly = (): Omit<ValueRoot, "binding"> => {
      const { names, effectNames, typeParams } = graphBindersOf(g, reading, node.typeParameters, node, what);
      const type = oneTerm(signature(g.valueScope(reading, node, what, names, undefined, effectNames), node.parameters, node.type, node, span, true), span);
      recordObservation();
      return { declaration, construct: false, typeParams, type };
    };
    if (graphIsComputedGenericFunction(g, node)) {
      const savedStarts = g.outputs.valueStarts.length;
      try {
        return readPoly();
      } catch (error) {
        passToolFailure(error);
        if (clauses.length > 0) throw error;
        g.outputs.valueStarts = g.outputs.valueStarts.slice(0, savedStarts);
        g.work.computedFunctionDecls.add(node);
        recordObservation();
        return { declaration, construct: false, typeParams: [], type: { k: "callable", span } };
      }
    }
    return readPoly();
  }
  if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name)) {
    const varName = node.name;
    const varText = varName.text;
    const list = node.parent;
    const constant = ts.isVariableDeclarationList(list) && (list.flags & ts.NodeFlags.Const) !== 0;
    if (constant && !node.type && node.initializer && literal(node.initializer)) {
      const type = g.checker.getTypeAtLocation(varName);
      const term = type ? inferredTerm(g.checker, type, span, 0, true) : null;
      if (!term)
        throw Error(`a declared value must be an annotated constant, function or class, or a constant initialized by a primitive literal or an object or array literal of such: ${what}`);
      graphClean(g, node, `${g.idOf(source)}#${varText}`);
      return { declaration: { module: g.idOf(source), name: varText, span }, construct: false,
        typeParams: [], type: term };
    }
    if (constant && node.initializer && graphSkipParenthesized(node.initializer).kind === ts.SyntaxKind.RegularExpressionLiteral) {
      const { pattern, flags } = literalParts(graphSkipParenthesized(node.initializer).getText(node.getSourceFile()));
      graphClean(g, node, `${g.idOf(source)}#${varText}`);
      return { declaration: { module: g.idOf(source), name: varText, span }, construct: false,
        typeParams: [], type: nativeRegExp(regexpShape(pattern, flags), graphNativeMatches(g)) };
    }
    const fn = node.initializer && graphSkipParenthesized(node.initializer);
    if (constant && !node.type && fn && (ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) && !fn.asteriskToken && fn.type &&
        fn.parameters.every(p => !!p.type || literalDefaultName(p) !== null)) {
      for (const part of [...(fn.typeParameters ?? []), ...fn.parameters, fn.type])
        graphClean(g, part, `${g.idOf(source)}#${varText}`);
      const declaration = { module: g.idOf(source), name: varText, span };
      const stmt = ts.isVariableDeclarationList(list) ? list.parent : undefined;
      const promoted = stmt !== undefined && ts.isVariableStatement(stmt) && ts.isSourceFile(stmt.parent) &&
        certifiableConstFunctionStmt(stmt) !== null;
      const program = graphProgramFile(g, source) && !graphAmbient(node);
      return graphCallableValue(fn, declaration, program && promoted, program);
    }
    if (!constant || !node.type)
      throw Error(`a declared value must be an annotated constant, function or class: ${what}`);
    graphClean(g, node, `${g.idOf(source)}#${varText}`);
    const type = node.type;
    if (!node.initializer && graphProjectFile(g, source)) {
      const stmt = ts.isVariableDeclarationList(list) && ts.isVariableStatement(list.parent) ? list.parent : null;
      const declTrivia = source.text.slice(node.pos, node.getStart(source));
      const stmtTrivia = stmt ? source.text.slice(stmt.pos, stmt.getStart(source)) : "";
      if (ensuresTags(declTrivia).length > 0 || ensuresTags(stmtTrivia).length > 0)
        throw Error(`\`@ensures\` outside the program's sources, or in an ambient declaration, states a postcondition of code no run checks: ${what}`);
      if (callbackRequiresTags(declTrivia).length > 0 || callbackRequiresTags(stmtTrivia).length > 0)
        throw Error(`\`@callbackRequires\` outside the program's sources, or in an ambient declaration, states a guarantee of code no run checks: ${what}`);
      let unwrapped: TypeNode = type;
      while (ts.isParenthesizedTypeNode(unwrapped)) unwrapped = unwrapped.type;
      if (!ts.isFunctionTypeNode(unwrapped) && (requiresTags(declTrivia).length > 0 || requiresTags(stmtTrivia).length > 0))
        throw Error(`a precondition (\`@requires\`) on a variable declaration requires a function type in ${what}`);
    }
    const unique = ts.isTypeOperatorNode(type) && type.operator === ts.SyntaxKind.UniqueKeyword &&
      type.type.kind === ts.SyntaxKind.SymbolKeyword;
    const symbol = unique ? (() => { try { return graphSymbolOf(g, varName); } catch (error) { passToolFailure(error); return null; } })() : null;
    return { declaration: { module: g.idOf(source), name: varText, span }, construct: false,
      typeParams: [], type: symbol === null ? typeTerm(g.valueScope(reading, node, what), type, node)
        : { k: "unique", symbol, span: [type.getStart(source), type.end] } };
  }
  if (ts.isClassDeclaration(node) && node.name && compilerApiFile(source.fileName))
    return { declaration: graphIdentityOf(g, node), construct: false, typeParams: [],
      type: { k: "object", fields: [], stringIndex: null, calls: [], span } };
  if (ts.isClassDeclaration(node) && node.name) {
    const className = node.name;
    graphClean(g, node, `${g.idOf(source)}#${className.text}`);
    const { names, typeParams } = graphBindersOf(g, reading, node.typeParameters, node, what);
    const scope = g.valueScope(reading, node, what, names);
    const constructor = node.members.find(ts.isConstructorDeclaration);
    if (constructor && graphProjectFile(g, source)) {
      const ctorTrivia = source.text.slice(constructor.pos, constructor.getStart(source));
      if (requiresTags(ctorTrivia).length > 0)
        throw Error(`a precondition (\`@requires\`) on a constructor declaration is outside the fragment: ${what}`);
      if (ensuresTags(ctorTrivia).length > 0)
        throw Error(`a postcondition (\`@ensures\`) on a constructor declaration is outside the fragment: ${what}`);
      if (callbackRequiresTags(ctorTrivia).length > 0)
        throw Error(`a callback precondition (\`@callbackRequires\`) on a constructor declaration is outside the fragment: ${what}`);
    }
    const params: TypeTerm[] = [];
    for (const p of constructor?.parameters ?? []) {
      if (!ts.isIdentifier(p.name) || p.dotDotDotToken)
        throw Error(`an imported class constructor needs plain parameters: ${what}`);
      const type = typeTerm(scope, p.type, p);
      params.push(p.questionToken || p.initializer ? optionalTerm(type, [p.getStart(source), p.end]) : type);
    }
    const identity = graphIdentityOf(g, node);
    g.outputs.valueStarts.push(node);
    const nameSpan: Span = [className.getStart(source), className.end];
    return { declaration: identity, construct: true, typeParams, type: { k: "constructor",
      effect: ordinaryEffect, params, rest: null,
      result: { k: "reference", reference: { name: node.name.text, span: nameSpan,
        arguments: names.map(() => nameSpan), target: identity },
        args: names.map(name => ({ k: "binder", name, span: nameSpan })), span: nameSpan }, span } };
  }
  throw Error(`${what} is not an annotated constant, function or class`);
}

function nodeTextsForReview(node: Node): string[] {
  const sf = node.getSourceFile();
  const own = node.getText(sf).trim();
  const out = [own];
  if (ts.isVariableDeclaration(node)) {
    const stmt = node.parent?.parent;
    if (stmt && ts.isVariableStatement(stmt)) {
      const full = stmt.getText(sf).trim();
      if (!out.includes(full)) out.push(full);
    }
  }
  return out;
}

function graphModuleValue(
    g: GraphState,
    declared: readonly Node[],
    entries: readonly ModuleEntry[],
    what: string,
    bindingInfo: { readonly specifier: string; readonly imported: string; readonly local: string; readonly isNode: boolean },
): Omit<ValueRoot, "binding"> {
  for (const definition of entries.flatMap(e => e.definitions ?? [])) graphDefineSpec(g, definition);
  const callable = declared.filter(n => !ts.isModuleDeclaration(n));
  const allowedOrigin = (node: Node): boolean =>
    bindingInfo.isNode
      ? g.idOf(node.getSourceFile()).includes("@types/node/")
      : node.getSourceFile().isDeclarationFile;
  if (entries.length && entries.every(e => e.constant)) {
    const [entry] = entries;
    if (entries.length !== 1 || entries.some(e => e.stated.binders.length || e.stated.params.length || e.stated.rest || e.effect))
      throw Error(`${what} is reviewed as a constant with parameters or an effect`);
    let match: Node | undefined;
    if (entry && callable.length === 1) {
      const expected = reviewedTexts(entry);
      for (const n of callable) {
        if ((ts.isPropertySignatureDeclaration(n) || ts.isVariableDeclaration(n)) &&
            allowedOrigin(n) && nodeTextsForReview(n).some(t => expected.includes(t))) {
          match = n;
          break;
        }
      }
    }
    if (!entry || !match) {
      if (entry?.meta !== undefined) {
        const found = callable.map(n => reviewedText(nodeTextsForReview(n).at(-1) ?? "")).join(" | ");
        throw Error(
          `${entry.meta.file}:${entry.meta.line}: module export \`${what}\` (${bindingInfo.specifier}) no longer matches @reviewed pin: ` +
          `expected ${JSON.stringify(entry.signature)}, found ${JSON.stringify(found)}; re-audit and update the contract`,
        );
      }
      throw Error(`${what} is not declared as reviewed: ${entries.map(e => e.signature).join(" ")}`);
    }
    const source = match.getSourceFile();
    const pkgPin: CheckedPackagePin | null = entry.meta?.packagePin !== undefined
      ? verifyPackagePin(source.fileName, entry.meta.packagePin, entry.meta)
      : null;
    const prov = provenanceForEntry(
      g.contracts, entry, "module",
      { specifier: bindingInfo.specifier, imported: bindingInfo.imported, local: bindingInfo.local },
      reviewedTexts(entry), entry.meta, pkgPin,
    );
    if (prov !== null) g.services.observations.contractUsed?.(prov);
    const span: Span = [match.getStart(source), match.end];
    return { declaration: { module: g.idOf(source), name: what, span }, construct: false, typeParams: [],
      type: { ...entry.stated.result, span } };
  }
  if (entries.some(e => e.constant)) throw Error(`${what} is reviewed both as a constant and as a function`);
  const [variable] = callable;
  const list = variable?.parent;
  const typeName = variable && callable.length === 1 && ts.isVariableDeclaration(variable) && variable.type &&
    ts.isTypeReferenceNode(variable.type) && ts.isIdentifier(variable.type.typeName) && !variable.type.typeArguments?.length
    ? variable.type.typeName : undefined;
  if (typeName && !(list && ts.isVariableDeclarationList(list) && (list.flags & ts.NodeFlags.Const) !== 0))
    throw Error(`${what} is a variable ${bindingInfo.isNode ? "Node's" : "the module's"} declarations do not declare \`const\``);
  const callTyped = typeName ? graphTypeDeclarationsOf(g, typeName) : [];
  const [callInterface] = callTyped;
  const viaInterface = callInterface && callTyped.length === 1 && ts.isInterfaceDeclaration(callInterface)
    ? callInterface : null;
  const functionBase = (base: ts.ExpressionWithTypeArguments): boolean => ts.isIdentifier(base.expression) &&
    base.expression.text === "Function" && !base.typeArguments?.length &&
    graphTypeDeclarationsOf(g, base.expression).some(ts.isInterfaceDeclaration) &&
    graphTypeDeclarationsOf(g, base.expression).every(d => g.libraryFile(d.getSourceFile()));
  if (viaInterface && !(viaInterface.heritageClauses ?? []).every(clause => clause.types.every(functionBase)))
    throw Error(`${what}'s declared type has a base other than Function`);
  const overloads: readonly Node[] = viaInterface
    ? viaInterface.members.filter(ts.isCallSignatureDeclaration)
    : callable.filter(n =>
      (ts.isFunctionDeclaration(n) && !n.body) ||
      ts.isMethodSignatureDeclaration(n) ||
      (!bindingInfo.isNode && ts.isVariableDeclaration(n) && n.type !== undefined && ts.isFunctionTypeNode(n.type)));
  if (viaInterface && overloads.length !== viaInterface.members.length)
    throw Error(`${what}'s declared type has members besides its call signatures`);
  if (!overloads.length || (!viaInterface && overloads.length !== callable.length) ||
      overloads.some(o => !allowedOrigin(o))) {
    if (bindingInfo.isNode) {
      throw Error(`${what} is not a function Node's declarations declare, as the audited library-modules spec states it`);
    }
    throw Error(`${what} (${bindingInfo.specifier}) must resolve to an external .d.ts declaration to use a foreign contract`);
  }
  const forms: { module: string; span: Span; term: FunctionTerm }[] = [];
  let binders: string[] | null = null;
  for (const entry of entries) {
    const texts = reviewedTexts(entry);
    let match: Node | undefined;
    for (const o of overloads) {
      if (nodeTextsForReview(o).some(t => texts.includes(t))) { match = o; break; }
    }
    if (!match) {
      if (entry.meta !== undefined) {
        const found = overloads.map(o => reviewedText(nodeTextsForReview(o).at(-1) ?? "")).join(" | ");
        throw Error(
          `${entry.meta.file}:${entry.meta.line}: module export \`${what}\` (${bindingInfo.specifier}) no longer matches @reviewed pin: ` +
          `expected ${JSON.stringify(entry.signature)}, found ${JSON.stringify(found)}; re-audit and update the contract`,
        );
      }
      throw Error(`${what} is not declared as reviewed: ${entry.signature}`);
    }
    const source = match.getSourceFile();
    const pkgPin: CheckedPackagePin | null = entry.meta?.packagePin !== undefined
      ? verifyPackagePin(source.fileName, entry.meta.packagePin, entry.meta)
      : null;
    const prov = provenanceForEntry(
      g.contracts, entry, "module",
      { specifier: bindingInfo.specifier, imported: bindingInfo.imported, local: bindingInfo.local },
      texts, entry.meta, pkgPin,
    );
    if (prov !== null) g.services.observations.contractUsed?.(prov);
    const rawMod = g.idOf(source);
    const useMetaMod = !isDeclarationFilePath(rawMod) && entry.meta?.file !== undefined;
    const mod = useMetaMod && entry.meta !== undefined ? entry.meta.file : rawMod;
    const span: Span = [match.getStart(source), match.end];
    const declSpan: Span = useMetaMod ? [0, 0] : span;
    const effect = entry.effect ?? ordinaryEffect;
    if (binders === null) binders = [...entry.stated.binders];
    else if (JSON.stringify(binders) !== JSON.stringify(entry.stated.binders)) {
      throw Error(`${what} states overloads with different type parameters`);
    }
    const plain: FunctionTerm = { k: "function", effect, receiver: null,
      params: entry.stated.params, rest: entry.stated.rest ?? null, result: entry.stated.result, span };
    if (!entry.promise) {
      forms.push({ module: mod, span: declSpan, term: plain });
      continue;
    }
    const promise = entry.promise.kind === "guards"
      ? { guards: { param: entry.promise.param } }
      : { asserts: { param: entry.promise.param } };
    const guarded: FunctionTerm = {
      ...plain, effect: withPromise(effect, promise), result: entry.promise.type };
    forms.push({ module: mod, span: declSpan, term: plain });
    forms.push({ module: mod, span: declSpan, term: guarded });
    if (entry.promise.kind === "guards" && entry.stated.rest === undefined) {
      const rest: TypeTerm = { k: "atom", name: "unknown", span };
      forms.push({ module: mod, span: declSpan, term: { ...plain, rest } });
      forms.push({ module: mod, span: declSpan, term: { ...guarded, rest } });
    }
  }
  const [first] = forms;
  if (!first) throw Error(`${what} has no reviewed overload`);
  const terms: FunctionTerm[] = [];
  for (const f of forms) terms.push(f.term);
  const typeParams: SourceTypeParameter<TypeTerm>[] = (binders ?? []).map(name => ({ name, bound: null, resolution: null }));
  return { declaration: { module: first.module, name: what, span: first.span }, construct: false, typeParams,
    type: oneTerm(terms, first.term.span) };
}

function isDeclarationFilePath(path: string): boolean {
  return path.endsWith(".d.ts") || path.endsWith(".d.mts") || path.endsWith(".d.cts");
}

/** Whether `node` is genuinely an ambient `declare function` (no body) or
 * `declare const` (no initializer). Excludes `--omit`ted real functions,
 * left-out module functions, `declare class`, and mutable `declare let`/`var`. */
function isGenuineAmbientValueDecl(node: Node): boolean {
  if (!graphAmbient(node)) return false;
  if (ts.isFunctionDeclaration(node)) return node.body === undefined;
  if (ts.isVariableDeclaration(node)) {
    const list = node.parent;
    return node.initializer === undefined &&
      list !== undefined && ts.isVariableDeclarationList(list) &&
      (list.flags & ts.NodeFlags.Const) !== 0;
  }
  return false;
}

/** Resolve an ambient declaration (`declare function` or `declare const`) through
 * explicitly adopted `@origin ambient` contract entries, verifying every overload
 * matches its `@reviewed` text verbatim and recording user-contract provenance. */
function graphAmbientContractValue(
    g: GraphState,
    declared: readonly Node[],
    entries: readonly GlobalEntry[],
    what: string,
): Omit<ValueRoot, "binding"> {
  // Never silently drop inline TScert contract tags (@requires/@ensures/@invariant/@callbackRequires)
  // written on the ambient declaration in source when substituting an adopted ambient contract.
  for (const node of declared) {
    const source = node.getSourceFile();
    const trivias: string[] = [source.text.slice(node.pos, node.getStart(source))];
    if (ts.isVariableDeclaration(node)) {
      const stmt = node.parent?.parent;
      if (stmt && ts.isVariableStatement(stmt)) {
        trivias.push(source.text.slice(stmt.pos, stmt.getStart(source)));
      }
    }
    for (const trivia of trivias) {
      if (requiresTags(trivia).length > 0 || ensuresTags(trivia).length > 0 ||
          invariantTags(trivia).length > 0 || callbackRequiresTags(trivia).length > 0) {
        const firstMeta = entries[0]?.meta;
        const loc = firstMeta ? `${firstMeta.file}:${firstMeta.line}` : what;
        throw Error(
          `${loc}: ambient declaration \`${what}\` carries inline TScert JSDoc tags (@requires/@ensures/@invariant/@callbackRequires) ` +
          `that would be bypassed by the adopted ambient contract; move those clauses into the adopted contract file`,
        );
      }
    }
  }
  for (const definition of entries.flatMap(e => e.definitions ?? [])) graphDefineSpec(g, definition);
  const resolveStated = (s: NonNullable<GlobalEntry["stated"]>): Stated =>
    typeof s === "function"
      ? s(
          (name, args) => graphLibraryReference(g, emptyDeclarationReading, name, args),
          (kind, args) => graphCollectionView(g, emptyDeclarationReading, kind, args),
          element => graphCollectionIterator(g, emptyDeclarationReading, element),
        )
      : s;
  const resolveForms = (f: NonNullable<GlobalEntry["forms"]>): Stated[] =>
    typeof f === "function"
      ? f(
          (name, args) => graphLibraryReference(g, emptyDeclarationReading, name, args),
          (kind, args) => graphCollectionView(g, emptyDeclarationReading, kind, args),
          element => graphCollectionIterator(g, emptyDeclarationReading, element),
        )
      : f;

  const matchedNodes = new Set<Node>();
  const terms: TypeTerm[] = [];
  let firstModule: string | null = null;
  let firstDeclSpan: Span | null = null;
  let firstTermSpan: Span | null = null;
  let binders: string[] | null = null;

  for (const entry of entries) {
    const match = declared.find(n => nodeTextsForReview(n).includes(entry.signature));
    if (!match) {
      const loc = entry.meta ? `${entry.meta.file}:${entry.meta.line}` : what;
      const found = declared.map(n => reviewedText(nodeTextsForReview(n).at(-1) ?? "")).join(" | ");
      throw Error(
        `${loc}: ambient declaration \`${what}\` no longer matches @reviewed pin: ` +
        `expected ${JSON.stringify(entry.signature)}, found ${JSON.stringify(found)}; ` +
        `re-audit the declaration and update the contract`,
      );
    }
    matchedNodes.add(match);
    const source = match.getSourceFile();
    const rawMod = g.idOf(source);
    const useMetaMod = !isDeclarationFilePath(rawMod) && entry.meta?.file !== undefined;
    const mod = useMetaMod && entry.meta !== undefined ? entry.meta.file : rawMod;
    const span: Span = [match.getStart(source), match.end];
    const declSpan: Span = useMetaMod ? [0, 0] : span;
    if (firstModule === null) { firstModule = mod; firstDeclSpan = declSpan; firstTermSpan = span; }
    const prov = provenanceForEntry(
      g.contracts, entry, "ambient",
      { specifier: ambientSpecifier, imported: what, local: what },
      [entry.signature], entry.meta, null,
    );
    if (prov !== null) g.services.observations.contractUsed?.(prov);

    const entryForms: Stated[] = entry.forms !== undefined
      ? resolveForms(entry.forms)
      : entry.stated !== undefined ? [resolveStated(entry.stated)] : [];
    if (entryForms.length === 0) {
      throw Error(`${entry.meta ? `${entry.meta.file}:${entry.meta.line}` : what}: ambient contract for \`${what}\` states no signature`);
    }
    // `declare const x: T;` (where T is a value or function type) has empty params & no rest
    // and its `result` holds the full TypeTerm.
    if (ts.isVariableDeclaration(match) && entryForms.length === 1) {
      const only = entryForms[0];
      if (only && only.params.length === 0 && only.rest === undefined && only.binders.length === 0) {
        terms.push({ ...only.result, span });
        continue;
      }
    }
    for (const form of entryForms) {
      if (binders === null) binders = [...form.binders];
      else if (JSON.stringify(binders) !== JSON.stringify(form.binders)) {
        throw Error(`${what}: ambient contract overloads state different type parameters`);
      }
      const effect = form.effect ?? entry.effect ?? ordinaryEffect;
      terms.push({
        k: "function",
        effect,
        receiver: null,
        params: form.params,
        rest: form.rest ?? null,
        result: form.result,
        span,
      });
    }
  }
  const unreviewed = declared.find(n => !matchedNodes.has(n));
  if (unreviewed !== undefined) {
    const firstMeta = entries[0]?.meta;
    const loc = firstMeta ? `${firstMeta.file}:${firstMeta.line}` : what;
    throw Error(
      `${loc}: ambient declaration \`${what}\` has an unreviewed overload: ` +
      `${JSON.stringify(reviewedText(nodeTextsForReview(unreviewed).at(-1) ?? ""))}; ` +
      `audit and pin every overload in the contract`,
    );
  }
  if (firstModule === null || firstDeclSpan === null || firstTermSpan === null || terms.length === 0) {
    throw Error(`${what}: ambient contract matched no declaration`);
  }
  const typeParams: SourceTypeParameter<TypeTerm>[] = (binders ?? []).map(name => ({ name, bound: null, resolution: null }));
  return {
    declaration: { module: firstModule, name: what, span: firstDeclSpan },
    construct: false,
    typeParams,
    type: terms.length === 1 && terms[0] !== undefined ? terms[0] : { k: "intersection", parts: terms, span: firstTermSpan },
  };
}

function graphComputedContext(g: GraphState, reading: DeclarationReading): ComputedContext {
  return {
    checker: g.checker,
    annotation: (type, at, binders) => {
      const what = `${g.idOf(at.getSourceFile())}#${type.getText(at.getSourceFile())}`;
      graphClean(g, type, what);
      return typeTerm(g.valueScope(reading, at, what, binders), type, at);
    },
    body: alias => {
      const what = `${g.idOf(alias.getSourceFile())}#${alias.name.text}`;
      graphClean(g, alias.type, what);
      let body = alias.type;
      while (ts.isParenthesizedTypeNode(body)) body = body.type;
      return typeTerm({ ...g.valueScope(reading, alias, what), body }, alias.type, alias);
    },
    method: node => {
      const source = node.getSourceFile();
      const what = `${g.idOf(source)}#${node.getText(source)}`;
      const owner = node.parent;
      const parts = (ts.isInterfaceDeclaration(owner) ? g.checker.getSymbolAtLocation(owner.name)?.declarations ?? [] : [])
        .map(d => d.resolve());
      let libPart = g.libraryFile(source);
      if (!libPart) {
        for (const d of parts) if (d && g.libraryFile(d.getSourceFile())) { libPart = true; break; }
      }
      if (libPart)
        throw Error(`${what} is a method of a standard library interface, read through its library spec`);
      graphClean(g, node, what);
      const span: Span = [node.getStart(source), node.end];
      const forms = signatures(g.valueScope(reading, node, what), node.parameters, node.type, node, span);
      if (!node.type || forms.some(f => f.receiver))
        throw Error(`${what}: an optional method with a \`this\` parameter or no result type is outside the fragment`);
      return oneTerm(forms.map(f => ({ ...f, receiver: { k: "self", span } })), span);
    },
    value: (nodes, what) => {
      const v = graphValueOf(g, reading, nodes, what);
      const typeParams: readonly unknown[] = v.typeParams;
      return { typeParams, type: v.type };
    },
    alias: ref => graphAliasOf(g, ref),
    referenceAlias: reference => g.cache.aliasNodes.get(aliasKey(reference.reference.target)) ?? null,
    applied: (alias, args, use) => {
      const closedArgs: TypeTerm[] = [];
      const cap = graphCapturedAt(g, use, `${g.idOf(alias.getSourceFile())}#${alias.name.text}`);
      for (const p of graphCapturedOf(g, alias)) closedArgs.push(cap(p));
      const inst = g.instantiateAt(reading, alias, [...closedArgs, ...args], use);
      return part => inst(part);
    },
    equation: reference => g.valueScope(reading, g.client, "an alias's equation").equation?.(reference) ?? null,
    captures: node => graphCheckCaptures(g, node),
    unique: type => {
      const nodes = (type.getSymbol()?.declarations ?? []).map(d => d.resolve());
      const [node, ...more] = nodes;
      const name = node && (ts.isVariableDeclaration(node) || ts.isPropertySignatureDeclaration(node)) &&
        node.name && ts.isIdentifier(node.name) ? node.name : null;
      if (!name || more.length)
        throw Error(`the unique symbol ${g.checker.typeToString(type)} is declared by no one constant`);
      return graphSymbolOf(g, name);
    },
    isLibrary: n => graphIsLibraryDecl(g, n),
    conditionalTarget: ref => graphConditionalTargetInfo(g, reading, ref),
    conditionalMember: ref => graphConditionalMemberInfo(g, reading, ref),
    withBindings: (branch, bindings, baseRead) => graphReadWithInferBindings(g, reading, branch, bindings, baseRead),
  };
}

function graphTypeDeclarationsOf(g: GraphState, name: Identifier): Effects<{ values: "any"; spines: "grow" }, Node[]> {
  return resolutionTypeDeclarationsOf(g.checker, name);
}

function graphDeclarationParts(g: GraphState, name: Identifier): Effects<{ values: "any"; spines: "grow" }, readonly Node[] | null> {
  const parts = graphTypeDeclarationsOf(g, name).filter(isTypeDeclaration);
  return parts.length ? parts : null;
}

function graphFrameArgument(g: GraphState, applied: ts.TypeReferenceNode, position: number): Effects<{ values: "any"; spines: "grow" }, boolean> {
  if (position !== 0 || !ts.isIdentifier(applied.typeName)) return false;
  const alias = graphVerifierAlias(g, applied.typeName);
  return alias === "Effects";
}

function graphKindsOf(g: GraphState, parts: readonly Node[]): Effects<{ values: "any"; spines: "grow" }, readonly ParameterKind[]> {
  const kinds = parameterKinds(parts,
    (name: Identifier): Effects<{ values: "any"; spines: "grow" }, readonly Node[] | null> => graphDeclarationParts(g, name),
    (applied: ts.TypeReferenceNode, pos: number): Effects<{ values: "any"; spines: "grow" }, boolean> => graphFrameArgument(g, applied, pos));
  for (const part of parts)
    childrenOf(part, "typeParameters").filter(ts.isTypeParameterDeclaration).forEach((parameter, index) => {
      if (kinds[index] === "frame" && parameter.defaultType)
        throw Error(`the default of ${parameter.name.text}: ${FRAME_ARGUMENT}`);
    });
  return kinds;
}

function graphMeaningless(g: GraphState, name: Identifier): readonly ParameterKind[] {
  const parts = graphDeclarationParts(g, name);
  return parts ? graphKindsOf(g, parts) : [];
}

function graphProbe(g: GraphState, request: ProbeRequest): TypeTerm {
  const fn = g.work.probe ?? (g.work.probe = makeProbe({ program: g.program, checker: g.checker }, g.probeProgram,
    name => graphSymbolOf(g, name),
    (name, args, span) => {
      const node = graphLookup(g, name, name.text);
      if (args.length !== graphParametersOf(g, node).length)
        throw Error(`the computed type ${name.text} does not state every declaration argument`);
      if (graphComputedMembers(g, node)) throw Error(`the computed result ${name.text} needs a written application to read its computed members`);
      g.outputs.valueStarts.push(node);
      return { k: "reference", reference: { name: name.text, target: graphIdentityOf(g, node), arguments: args.map(() => span), span }, args, span };
    }));
  return fn(request);
}

function graphNodeKey(n: Node): string {
  return `${n.getSourceFile().fileName}:${n.kind}:${n.pos}:${n.end}`;
}

function graphSameNode(a: Node, b: Node): boolean {
  return graphNodeKey(a) === graphNodeKey(b);
}

function graphResolvesTo(g: GraphState, parameter: ts.TypeParameterDeclaration, at: Node): boolean {
  return (g.checker.resolveName(parameter.name.text, SymbolFlags.Type, at, false)?.declarations ?? [])
    .some(d => { const n = d.resolve(); return !!n && graphSameNode(n, parameter); });
}

function graphInBlock(declaration: Node): boolean {
  const block = declaration.parent;
  return isTypeDeclaration(declaration) && !!block && !ts.isSourceFile(block) && !ts.isModuleBlock(block);
}

function graphMentioned(g: GraphState, declaration: Node, found: Set<string>, seen: Set<string>): void {
  const name = nameOf(declaration);
  const parts = name && ts.isIdentifier(name) ? graphTypeDeclarationsOf(g, name).filter(isTypeDeclaration) : [declaration];
  for (const part of parts) {
    if (seen.has(graphNodeKey(part))) continue;
    seen.add(graphNodeKey(part));
    const visit = (n: Node): void => {
      const spelled = ts.isTypeReferenceNode(n) ? n.typeName
        : ts.isExpressionWithTypeArguments(n) ? n.expression : null;
      if (spelled && ts.isIdentifier(spelled))
        for (const d of graphTypeDeclarationsOf(g, spelled)) {
          if (ts.isTypeParameterDeclaration(d)) found.add(graphNodeKey(d));
          else if (graphInBlock(d)) graphMentioned(g, d, found, seen);
        }
      n.forEachChild(visit);
    };
    visit(part);
  }
}

function graphCapturedOf(g: GraphState, declaration: Node): ts.TypeParameterDeclaration[] {
  const block = declaration.parent;
  if (!graphInBlock(declaration) || !block) return [];
  const known = g.cache.captures.get(graphNodeKey(declaration));
  if (known) return known;
  const found = new Set<string>();
  graphMentioned(g, declaration, found, new Set());
  const groups: ts.TypeParameterDeclaration[][] = [];
  for (let at: Node | undefined = block; at; at = at.parent)
    groups.unshift(childrenOf(at, "typeParameters").filter((p): p is ts.TypeParameterDeclaration =>
      ts.isTypeParameterDeclaration(p) && found.has(graphNodeKey(p))));
  const result = groups.flat();
  let hidden: ts.TypeParameterDeclaration | undefined;
  for (const p of result) {
    if (!graphResolvesTo(g, p, block)) {
      hidden = p;
      break;
    }
  }
  if (hidden) throw Error(`${g.idOf(declaration.getSourceFile())}#${nameOf(declaration)?.getText(declaration.getSourceFile()) ?? "a type"} ` +
    `names a type closing over the type parameter ${hidden.name.text}, which a nearer declaration of that name hides at its block`);
  g.cache.captures.set(graphNodeKey(declaration), result);
  return result;
}

function graphParametersOf(g: GraphState, declaration: Node): MergedParameter[] {
  return resolutionParametersOf(name => graphTypeDeclarationsOf(g, name), decl => graphCapturedOf(g, decl), declaration);
}

function graphCapturedAt(g: GraphState, use: Node, what: string): (parameter: ts.TypeParameterDeclaration) => TypeTerm {
  return (parameter: ts.TypeParameterDeclaration): TypeTerm => {
    if (!graphResolvesTo(g, parameter, use))
      throw Error(`${what} closes over the type parameter ${parameter.name.text}, which a nearer declaration of that name hides here`);
    return { k: "binder", name: parameter.name.text, span: [use.getStart(use.getSourceFile()), use.end] };
  };
}
function graphHasOpenTypeParam(term: TypeTerm): Effects<{ values: "any"; spines: "grow" }, boolean> {
  let open = false;
  visitType(term, t => { if (t.k === "binder" || t.k === "parameter") open = true; });
  return open;
}

function graphSameSyntaxNode(a: Node, b: Node): boolean {
  let la: Node = a;
  while (ts.isParenthesizedTypeNode(la)) la = la.type;
  let lb: Node = b;
  while (ts.isParenthesizedTypeNode(lb)) lb = lb.type;
  if (la.kind !== lb.kind) return false;
  const as: Node[] = [], bs: Node[] = [];
  la.forEachChild(c => void as.push(c));
  lb.forEachChild(c => void bs.push(c));
  if (!as.length && !bs.length) return la.getText(la.getSourceFile()) === lb.getText(lb.getSourceFile());
  if (as.length !== bs.length) return false;
  for (let i = 0; i < as.length; i++) {
    const c = as[i], d = bs[i];
    if (!c || !d || !graphSameSyntaxNode(c, d)) return false;
  }
  return true;
}

function graphRecordInstantiatedApplication(g: GraphState, reading: DeclarationReading, targetNode: TypeDeclaration,
    completed: readonly TypeTerm[], use: Node | null, span: Span, siteName: string): void {
  if (completed.some(graphHasOpenTypeParam)) return;
  const params = graphParametersOf(g, targetNode);
  if (!params.some(p => p.constraint) && !graphComputedBounds(g, targetNode)) return;
  const targetId = graphIdentityOf(g, targetNode);
  const dedupKey = `[${identityText(targetId)},${termsText(completed)}]`;
  if (g.work.recordedInstantiatedApps.has(dedupKey)) return;
  g.work.recordedInstantiatedApps.add(dedupKey);
  if (params.some(p => p.constraint)) {
    const inst = g.instantiateAt(reading, targetNode, completed, use);
    const bounds: (TypeTerm | null)[] = [];
    for (const p of params) bounds.push(p.constraint ? inst(p.constraint, true) : null);
    const clientSpan: Span | null = use && use.getSourceFile() === g.client ? [use.getStart(g.client), use.end] : null;
    const paramSpans: { name: string; span: Span }[] = [];
    for (const p of params) {
      const pNode = p.name.parent ?? p.name;
      const pf = pNode.getSourceFile();
      paramSpans.push({ name: p.name.text, span: [pNode.getStart(pf), pNode.end] });
    }
    g.work.instantiatedApplications.push({
      scope: [],
      reference: { name: targetId.name, span, arguments: [], target: targetId },
      parameters: paramSpans,
      args: [...completed],
      bounds,
      span: clientSpan,
      site: siteName,
    });
  }
  if (graphComputedBounds(g, targetNode) && !graphComputedMembers(g, targetNode)) {
    const bodyInst = g.instantiateAt(reading, targetNode, completed, use);
    const targetCaptured = (parameter: ts.TypeParameterDeclaration): TypeTerm => {
      const index = params.findIndex(p => p.name.parent && graphNodeKey(p.name.parent) === graphNodeKey(parameter));
      const argument = completed[index];
      if (!argument) throw Error(`${siteName} has no argument for the captured type parameter ${parameter.name.text}`);
      return argument;
    };
    const walkBody = (n: Node): void => {
      if (ts.isTypeReferenceNode(n)) {
        const typeName = n.typeName;
        if (ts.isIdentifier(typeName)) {
          const spelling = typeName.text;
          const decls = graphTypeDeclarationsOf(g, typeName).filter(isTypeDeclaration);
          const [first] = decls;
          if (first && !graphIsLibraryDecl(g, first) && !graphIsComputedAlias(g, first)) {
            const target = graphDeclarationOf(g, decls, spelling);
            if (graphParametersOf(g, target).some(p => p.constraint) || graphComputedBounds(g, target)) {
              const argTerms: TypeTerm[] = [];
              for (const a of n.typeArguments ?? []) argTerms.push(bodyInst(a));
              const full = graphCompleteArguments(g, reading, target, argTerms, use, target.name?.text ?? spelling, targetCaptured);
              graphRecordInstantiatedApplication(g, reading, target, full, use, span, siteName);
            }
          }
        }
      }
      n.forEachChild(walkBody);
    };
    for (const part of g.cache.partners.get(targetNode) ?? [targetNode]) {
      if (ts.isInterfaceDeclaration(part) || ts.isClassDeclaration(part)) {
        for (const m of part.members) walkBody(m);
        for (const h of part.heritageClauses ?? []) walkBody(h);
      }
    }
  }
}

const PRIMITIVE_WRAPPER_NAMES = new Set(["Object", "String", "Number", "Boolean", "Symbol", "BigInt"]);
const PRESERVING_LIBRARY_TYPES = new Set([
  "Array", "ReadonlyArray", "Map", "ReadonlyMap", "Set", "ReadonlySet",
  "Promise", "Partial", "Readonly", "Required",
]);

function graphCollectDeclShapeInfo(g: GraphState, decl: TypeDeclaration, visited: Set<string> = new Set()): {
  requiredProps: string[]; allProps: string[]; hasNominalMember: boolean; hasComputedKey: boolean;
  hasStringIndex: boolean; hasAnyIndex: boolean; hasCallOrConstruct: boolean; propsComplete: boolean;
} {
  const key = definitionKey(graphIdentityOf(g, decl));
  if (visited.has(key))
    return {
      requiredProps: [], allProps: [], hasNominalMember: false, hasComputedKey: false,
      hasStringIndex: false, hasAnyIndex: false, hasCallOrConstruct: false, propsComplete: true,
    };
  visited.add(key);
  const requiredProps: string[] = [];
  const allProps: string[] = [];
  let hasNominalMember = false;
  let hasComputedKey = false;
  let hasStringIndex = false;
  let hasAnyIndex = false;
  let hasCallOrConstruct = false;
  let propsComplete = true;
  const addProp = (name: string, optional: boolean): void => {
    if (!allProps.includes(name)) allProps.push(name);
    if (!optional && !requiredProps.includes(name)) requiredProps.push(name);
  };
  const mergeSub = (sub: ReturnType<typeof graphCollectDeclShapeInfo>): void => {
    for (const rp of sub.requiredProps) addProp(rp, false);
    for (const ap of sub.allProps) if (!allProps.includes(ap)) allProps.push(ap);
    if (sub.hasNominalMember) hasNominalMember = true;
    if (sub.hasComputedKey) hasComputedKey = true;
    if (sub.hasStringIndex) hasStringIndex = true;
    if (sub.hasAnyIndex) hasAnyIndex = true;
    if (sub.hasCallOrConstruct) hasCallOrConstruct = true;
    if (!sub.propsComplete) propsComplete = false;
  };
  const parts = g.cache.partners.get(decl) ?? [decl];
  for (const part of parts) {
    if (ts.isInterfaceDeclaration(part) || ts.isClassDeclaration(part)) {
      for (const member of part.members) {
        if (ts.isClassDeclaration(part) && (ts.isPropertyDeclaration(member) || ts.isMethodDeclaration(member) ||
            ts.isGetAccessorDeclaration(member) || ts.isSetAccessorDeclaration(member)) &&
            member.modifiers?.some(m => m.kind === ts.SyntaxKind.StaticKeyword)) continue;
        if (ts.isIndexSignatureDeclaration(member)) {
          hasAnyIndex = true;
          const pt = member.parameters[0]?.type;
          if (pt && pt.kind === ts.SyntaxKind.StringKeyword) hasStringIndex = true;
          continue;
        }
        if (ts.isCallSignatureDeclaration(member) || ts.isConstructSignatureDeclaration(member)) {
          hasCallOrConstruct = true;
          continue;
        }
        if (ts.isConstructorDeclaration(member)) {
          for (const p of member.parameters) {
            if (!p.modifiers?.length) continue;
            if (p.modifiers.some(m => m.kind === ts.SyntaxKind.PrivateKeyword || m.kind === ts.SyntaxKind.ProtectedKeyword))
              hasNominalMember = true;
            if (ts.isIdentifier(p.name)) addProp(p.name.text, !!p.questionToken);
          }
          continue;
        }
        if (ts.isPropertySignatureDeclaration(member) || ts.isMethodSignatureDeclaration(member) ||
            ts.isPropertyDeclaration(member) || ts.isMethodDeclaration(member) ||
            ts.isGetAccessorDeclaration(member) || ts.isSetAccessorDeclaration(member)) {
          const mods = childrenOf(member, "modifiers");
          if (mods.some(m => m.kind === ts.SyntaxKind.PrivateKeyword || m.kind === ts.SyntaxKind.ProtectedKeyword))
            hasNominalMember = true;
          const optional = childOf(member, "postfixToken")?.kind === ts.SyntaxKind.QuestionToken ||
            !!childOf(member, "questionToken");
          const mName = member.name;
          if (mName && ts.isPrivateIdentifier(mName)) hasNominalMember = true;
          else if (mName && ts.isComputedPropertyName(mName)) { hasNominalMember = true; hasComputedKey = true; }
          else if (mName && (ts.isIdentifier(mName) || ts.isStringLiteral(mName))) addProp(mName.text, optional);
          else if (mName && ts.isNumericLiteral(mName)) addProp(numericKey(mName.text), optional);
        }
      }
      for (const clause of part.heritageClauses ?? []) {
        if (clause.token !== ts.SyntaxKind.ExtendsKeyword) continue;
        for (const expr of clause.types) {
          const base = graphResolveDeclRef(g, expr);
          if (!base) { propsComplete = false; continue; }
          mergeSub(graphCollectDeclShapeInfo(g, base, visited));
        }
      }
    } else if (isTypeAlias(part)) {
      let body = part.type;
      while (ts.isParenthesizedTypeNode(body)) body = body.type;
      if (ts.isTypeLiteralNode(body)) {
        for (const member of body.members) {
          if (ts.isIndexSignatureDeclaration(member)) {
            hasAnyIndex = true;
            const pt = member.parameters[0]?.type;
            if (pt && pt.kind === ts.SyntaxKind.StringKeyword) hasStringIndex = true;
          } else if (ts.isCallSignatureDeclaration(member) || ts.isConstructSignatureDeclaration(member)) {
            hasCallOrConstruct = true;
          } else if (ts.isPropertySignatureDeclaration(member) || ts.isMethodSignatureDeclaration(member) ||
              ts.isGetAccessorDeclaration(member) || ts.isSetAccessorDeclaration(member)) {
            const optional = childOf(member, "postfixToken")?.kind === ts.SyntaxKind.QuestionToken ||
              !!childOf(member, "questionToken");
            const mName = member.name;
            if (mName && ts.isComputedPropertyName(mName)) { hasNominalMember = true; hasComputedKey = true; }
            else if (mName && (ts.isIdentifier(mName) || ts.isStringLiteral(mName))) addProp(mName.text, optional);
            else if (mName && ts.isNumericLiteral(mName)) addProp(numericKey(mName.text), optional);
          }
        }
      } else if (ts.isTypeReferenceNode(body)) {
        const base = graphResolveDeclRef(g, body);
        if (!base) propsComplete = false;
        else mergeSub(graphCollectDeclShapeInfo(g, base, visited));
      } else {
        propsComplete = false;
      }
    }
  }
  return { requiredProps, allProps, hasNominalMember, hasComputedKey, hasStringIndex, hasAnyIndex, hasCallOrConstruct, propsComplete };
}

function graphNodeMentionsAny(node: Node, names: ReadonlySet<string>): boolean {
  if (ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName) && names.has(node.typeName.text)) return true;
  let found = false;
  node.forEachChild(c => { if (!found && graphNodeMentionsAny(c, names)) found = true; });
  return found;
}

const NON_ABSORBING_PRIMITIVE_KINDS = new Set([
  ts.SyntaxKind.StringKeyword,
  ts.SyntaxKind.NumberKeyword,
  ts.SyntaxKind.BigIntKeyword,
  ts.SyntaxKind.BooleanKeyword,
  ts.SyntaxKind.SymbolKeyword,
  ts.SyntaxKind.NullKeyword,
  ts.SyntaxKind.UndefinedKeyword,
  ts.SyntaxKind.VoidKeyword,
  ts.SyntaxKind.NeverKeyword,
]);

/** Whether a sibling union arm `node` cannot absorb TypeScript's object
 * variance probes (refusing `unknown`, `any`, `object`, `{}`, boxed wrappers,
 * empty declarations, open type parameters, and computed aliases). */
function graphIsNonAbsorbingUnionArm(g: GraphState, node: TypeNode, depth: number): boolean {
  if (depth > 16) return false;
  let n = node;
  while (ts.isParenthesizedTypeNode(n)) n = n.type;
  if (NON_ABSORBING_PRIMITIVE_KINDS.has(n.kind) || ts.isLiteralTypeNode(n)) return true;
  if (ts.isTypeLiteralNode(n)) return n.members.length > 0;
  if (ts.isArrayTypeNode(n) || ts.isTupleTypeNode(n) || ts.isFunctionTypeNode(n) || ts.isConstructorTypeNode(n))
    return true;
  if (ts.isTypeOperatorNode(n)) {
    if (n.operator === ts.SyntaxKind.UniqueKeyword) return true;
    if (n.operator === ts.SyntaxKind.ReadonlyKeyword) return graphIsNonAbsorbingUnionArm(g, n.type, depth + 1);
    return false;
  }
  if (ts.isUnionTypeNode(n) || ts.isIntersectionTypeNode(n))
    return n.types.every(t => graphIsNonAbsorbingUnionArm(g, t, depth + 1));
  if (ts.isTypeReferenceNode(n)) {
    const target = graphResolveDeclRef(g, n);
    if (!target) return false;
    if (isTypeAlias(target)) {
      const targetIsComputed: boolean = graphIsComputedAlias(g, target);
      if (targetIsComputed) return false;
      return graphIsNonAbsorbingUnionArm(g, target.type, depth + 1);
    }
    if (ts.isClassDeclaration(target) || ts.isInterfaceDeclaration(target)) {
      if (graphIsLibraryDecl(g, target) && !!target.name && PRIMITIVE_WRAPPER_NAMES.has(target.name.text))
        return false;
      const shape = graphCollectDeclShapeInfo(g, target);
      return shape.allProps.length > 0 || shape.hasNominalMember || shape.hasComputedKey ||
        shape.hasAnyIndex || shape.hasCallOrConstruct;
    }
  }
  return false;
}

/** Whether an intersection operand `node` may reduce to `never` (direct
 * `never`, an alias unfolding to `never`, a computed alias, or an open
 * parameter other than `paramName`). */
function graphMayReduceToNever(
  g: GraphState,
  node: TypeNode,
  paramName: string,
  shadowed: ReadonlySet<string>,
  depth: number,
): boolean {
  if (depth > 16) return true;
  let n = node;
  while (ts.isParenthesizedTypeNode(n)) n = n.type;
  if (n.kind === ts.SyntaxKind.NeverKeyword) return true;
  if (NON_ABSORBING_PRIMITIVE_KINDS.has(n.kind) || n.kind === ts.SyntaxKind.ObjectKeyword ||
      n.kind === ts.SyntaxKind.UnknownKeyword || ts.isLiteralTypeNode(n) || ts.isTypeLiteralNode(n) ||
      ts.isArrayTypeNode(n) || ts.isTupleTypeNode(n) || ts.isFunctionTypeNode(n) || ts.isConstructorTypeNode(n))
    return false;
  if (ts.isTypeOperatorNode(n)) {
    if (n.operator === ts.SyntaxKind.UniqueKeyword) return false;
    if (n.operator === ts.SyntaxKind.ReadonlyKeyword)
      return graphMayReduceToNever(g, n.type, paramName, shadowed, depth + 1);
    return true;
  }
  if (ts.isIntersectionTypeNode(n))
    return n.types.some(t => graphMayReduceToNever(g, t, paramName, shadowed, depth + 1));
  if (ts.isUnionTypeNode(n))
    return n.types.every(t => graphMayReduceToNever(g, t, paramName, shadowed, depth + 1));
  if (ts.isTypeReferenceNode(n)) {
    if (ts.isIdentifier(n.typeName) && !n.typeArguments?.length &&
        n.typeName.text === paramName && !shadowed.has(paramName))
      return false;
    const target = graphResolveDeclRef(g, n);
    if (!target) return true;
    if (isTypeAlias(target)) {
      const targetIsComputed: boolean = graphIsComputedAlias(g, target);
      if (targetIsComputed) return true;
      return graphMayReduceToNever(g, target.type, "", new Set(), depth + 1);
    }
    return !(ts.isClassDeclaration(target) || ts.isInterfaceDeclaration(target));
  }
  return true;
}

/** Whether `node` denotes a provably non-empty `Record` key type (`string`,
 * `number`, `symbol`, a string/numeric literal, a union containing one, or a
 * non-computed alias unfolding to one). */
function graphIsProvablyNonEmptyKey(g: GraphState, node: TypeNode, depth: number): boolean {
  if (depth > 16) return false;
  let n = node;
  while (ts.isParenthesizedTypeNode(n)) n = n.type;
  if (n.kind === ts.SyntaxKind.StringKeyword || n.kind === ts.SyntaxKind.NumberKeyword ||
      n.kind === ts.SyntaxKind.SymbolKeyword) return true;
  if (ts.isLiteralTypeNode(n)) {
    return ts.isStringLiteral(n.literal) || ts.isNumericLiteral(n.literal) ||
      (ts.isPrefixUnaryExpression(n.literal) && ts.isNumericLiteral(n.literal.operand));
  }
  if (ts.isUnionTypeNode(n)) return n.types.some(t => graphIsProvablyNonEmptyKey(g, t, depth + 1));
  if (ts.isTypeReferenceNode(n)) {
    const target = graphResolveDeclRef(g, n);
    if (!target || !isTypeAlias(target)) return false;
    const targetIsComputed: boolean = graphIsComputedAlias(g, target);
    if (targetIsComputed) return false;
    return graphIsProvablyNonEmptyKey(g, target.type, depth + 1);
  }
  return false;
}

/** Whether `node` uses `paramName` in at least one non-erasing (preserving)
 * type position so TypeScript's conditional `infer` recovers the type argument
 * faithfully rather than dropping it to `unknown` or failing structurally. */
function graphTypeNodePreservesParam(
  g: GraphState,
  node: TypeNode,
  paramName: string,
  shadowed: ReadonlySet<string>,
  seen: Set<string>,
): boolean {
  let n = node;
  while (ts.isParenthesizedTypeNode(n)) n = n.type;
  if (ts.isTypeReferenceNode(n)) {
    if (ts.isIdentifier(n.typeName) && !n.typeArguments?.length &&
        n.typeName.text === paramName && !shadowed.has(paramName))
      return true;
    const args = n.typeArguments ?? [];
    if (!args.length) return false;
    const preservedIndices: number[] = [];
    for (let i = 0; i < args.length; i++) {
      const arg = args[i];
      if (arg && graphTypeNodePreservesParam(g, arg, paramName, shadowed, seen)) preservedIndices.push(i);
    }
    if (!preservedIndices.length) return false;
    if (ts.isIdentifier(n.typeName)) {
      if (n.typeName.text === "Record") {
        const libDecls = graphTypeDeclarationsOf(g, n.typeName).filter(isTypeDeclaration);
        if (libDecls.length && libDecls.every(d => graphIsLibraryDecl(g, d))) {
          return preservedIndices.includes(1) && !!args[0] && graphIsProvablyNonEmptyKey(g, args[0], 0);
        }
      } else if (PRESERVING_LIBRARY_TYPES.has(n.typeName.text)) {
        const libDecls = graphTypeDeclarationsOf(g, n.typeName).filter(isTypeDeclaration);
        if (libDecls.length && libDecls.every(d => graphIsLibraryDecl(g, d))) return true;
      }
    }
    const target = graphResolveDeclRef(g, n);
    if (!target) return false;
    return preservedIndices.some(i => graphParamPreservedInDecl(g, target, i, seen));
  }
  if (ts.isUnionTypeNode(n)) {
    let preserved = false;
    for (const t of n.types) {
      if (graphTypeNodePreservesParam(g, t, paramName, shadowed, seen)) {
        preserved = true;
      } else if (!graphIsNonAbsorbingUnionArm(g, t, 0)) {
        return false;
      }
    }
    return preserved;
  }
  if (ts.isIntersectionTypeNode(n)) {
    if (n.types.some(t => graphMayReduceToNever(g, t, paramName, shadowed, 0))) return false;
    return n.types.some(t => graphTypeNodePreservesParam(g, t, paramName, shadowed, seen));
  }
  if (ts.isConditionalTypeNode(n)) {
    return graphTypeNodePreservesParam(g, n.trueType, paramName, shadowed, seen) &&
      graphTypeNodePreservesParam(g, n.falseType, paramName, shadowed, seen);
  }
  if (ts.isArrayTypeNode(n)) return graphTypeNodePreservesParam(g, n.elementType, paramName, shadowed, seen);
  if (ts.isTupleTypeNode(n))
    return n.elements.some(e => graphTypeNodePreservesParam(g, e, paramName, shadowed, seen));
  if (ts.isOptionalTypeNode(n) || ts.isRestTypeNode(n) || ts.isNamedTupleMember(n))
    return graphTypeNodePreservesParam(g, n.type, paramName, shadowed, seen);
  if (ts.isTypeOperatorNode(n))
    return n.operator === ts.SyntaxKind.ReadonlyKeyword && graphTypeNodePreservesParam(g, n.type, paramName, shadowed, seen);
  if (ts.isFunctionTypeNode(n) || ts.isConstructorTypeNode(n)) {
    const next = new Set(shadowed);
    for (const tp of n.typeParameters ?? []) next.add(tp.name.text);
    if (n.type && graphTypeNodePreservesParam(g, n.type, paramName, next, seen)) return true;
    return n.parameters.some(p => !!p.type && graphTypeNodePreservesParam(g, p.type, paramName, next, seen));
  }
  if (ts.isTypeLiteralNode(n))
    return n.members.some(m => graphMemberPreservesParam(g, m, paramName, shadowed, seen));
  return false;
}

function graphMemberPreservesParam(
  g: GraphState,
  member: Node,
  paramName: string,
  shadowed: ReadonlySet<string>,
  seen: Set<string>,
): boolean {
  const next = new Set(shadowed);
  for (const tp of childrenOf(member, "typeParameters").filter(ts.isTypeParameterDeclaration))
    next.add(tp.name.text);
  if (ts.isPropertySignatureDeclaration(member) || ts.isPropertyDeclaration(member))
    return !!member.type && graphTypeNodePreservesParam(g, member.type, paramName, next, seen);
  if (ts.isMethodSignatureDeclaration(member) || ts.isMethodDeclaration(member) ||
      ts.isCallSignatureDeclaration(member) || ts.isConstructSignatureDeclaration(member)) {
    if (member.type && graphTypeNodePreservesParam(g, member.type, paramName, next, seen)) return true;
    return member.parameters.some(p => !!p.type && graphTypeNodePreservesParam(g, p.type, paramName, next, seen));
  }
  if (ts.isIndexSignatureDeclaration(member))
    return !!member.type && graphTypeNodePreservesParam(g, member.type, paramName, next, seen);
  if (ts.isConstructorDeclaration(member))
    return member.parameters.some(p => !!p.modifiers?.length && !!p.type &&
      graphTypeNodePreservesParam(g, p.type, paramName, next, seen));
  return false;
}

function graphParamPreservedInDecl(
  g: GraphState,
  decl: TypeDeclaration,
  paramIndex: number,
  seen: Set<string>,
): boolean {
  const key = `${definitionKey(graphIdentityOf(g, decl))}:${paramIndex}`;
  if (seen.has(key)) return false;
  seen.add(key);
  const merged = graphParametersOf(g, decl);
  const paramName = merged[paramIndex]?.name.text;
  if (!paramName) return false;
  const empty = new Set<string>();
  if (isTypeAlias(decl))
    return graphTypeNodePreservesParam(g, decl.type, paramName, empty, seen);
  for (const part of g.cache.partners.get(decl) ?? [decl]) {
    if (!ts.isInterfaceDeclaration(part) && !ts.isClassDeclaration(part)) continue;
    for (const member of part.members) {
      if (ts.isClassDeclaration(part) && (ts.isPropertyDeclaration(member) || ts.isMethodDeclaration(member)) &&
          member.modifiers?.some(m => m.kind === ts.SyntaxKind.StaticKeyword)) continue;
      if (graphMemberPreservesParam(g, member, paramName, empty, seen)) return true;
    }
    for (const clause of part.heritageClauses ?? []) {
      if (clause.token !== ts.SyntaxKind.ExtendsKeyword) continue;
      for (const expr of clause.types) {
        const args = expr.typeArguments ?? [];
        if (!args.length) continue;
        const baseTarget = graphResolveDeclRef(g, expr);
        if (!baseTarget) continue;
        for (let i = 0; i < args.length; i++) {
          const arg = args[i];
          if (arg && graphTypeNodePreservesParam(g, arg, paramName, empty, seen) &&
              graphParamPreservedInDecl(g, baseTarget, i, seen))
            return true;
        }
      }
    }
  }
  return false;
}

function graphConditionalTargetInfo(g: GraphState, reading: DeclarationReading, ref: ts.TypeReferenceNode): ConditionalTargetInfo | null {
  const name = graphMemberName(g, ref.typeName);
  if (!name) return null;
  const decls = graphTypeDeclarationsOf(g, name).filter(isTypeDeclaration);
  if (!decls.length) return null;
  let target = graphDeclarationOf(g, decls, name.text);
  for (let steps = 0; steps < 8 && isTypeAlias(target); steps++) {
    let body = target.type;
    while (ts.isParenthesizedTypeNode(body)) body = body.type;
    if (!ts.isTypeReferenceNode(body)) break;
    const ownParams = (target.typeParameters ?? []).map(p => p.name.text);
    const bodyArgs = body.typeArguments ?? [];
    const sameOrder = ownParams.length === bodyArgs.length && bodyArgs.every((a, i) =>
      ts.isTypeReferenceNode(a) && ts.isIdentifier(a.typeName) && !a.typeArguments?.length && a.typeName.text === ownParams[i]);
    if (!sameOrder) break;
    const innerName = graphMemberName(g, body.typeName);
    if (!innerName) break;
    const innerDecls = graphTypeDeclarationsOf(g, innerName).filter(isTypeDeclaration);
    if (!innerDecls.length) break;
    target = graphDeclarationOf(g, innerDecls, innerName.text);
  }
  const targetIsComputed: boolean = graphIsComputedAlias(g, target);
  if (targetIsComputed) return null;
  const merged = graphParametersOf(g, target);
  if (merged.some(p => p.captured)) return null;
  const ownNames = new Set(merged.map(p => p.name.text));
  const paramBounds: (TypeTerm | null)[] = [];
  for (const p of merged) {
    if (!p.constraint || graphNodeMentionsAny(p.constraint, ownNames)) { paramBounds.push(null); continue; }
    try {
      paramBounds.push(typeTerm(g.valueScope(reading, target, `${g.idOf(target.getSourceFile())}#${target.name?.text ?? name.text}`), p.constraint, p.name.parent ?? target));
    } catch (error) {
      passToolFailure(error);
      paramBounds.push(null);
    }
  }
  const shape = graphCollectDeclShapeInfo(g, target);
  const isClassOrInterface = ts.isClassDeclaration(target) || ts.isInterfaceDeclaration(target);
  let allParamsUsed = true;
  for (let i = 0; i < merged.length; i++) {
    if (!graphParamPreservedInDecl(g, target, i, new Set())) { allParamsUsed = false; break; }
  }
  return {
    identity: graphIdentityOf(g, target),
    paramCount: merged.length,
    paramBounds,
    requiredProps: shape.requiredProps,
    hasNominalMember: shape.hasNominalMember,
    isClassOrInterface,
    allParamsUsed,
    isLibraryWrapper: graphIsLibraryDecl(g, target) && !!target.name && LIBRARY_WRAPPERS.has(target.name.text),
  };
}

function graphResolveReference(g: GraphState, ref: Extract<TypeTerm, { k: "reference" }>): {
  decl: TypeDeclaration;
  args: readonly TypeTerm[];
  instantiated: boolean;
} | null {
  const key = definitionKey(ref.reference.target);
  const inst = g.work.instanceByKey.get(key);
  if (inst) return { decl: inst.node, args: inst.args, instantiated: true };
  const decl = g.cache.declarationByKey.get(key);
  return decl ? { decl, args: ref.args, instantiated: false } : null;
}

function graphHasRepresentationTag(g: GraphState, decl: TypeDeclaration): boolean {
  const file = decl.getSourceFile();
  if (!graphProgramFile(g, file) || !(isTypeAlias(decl) || ts.isInterfaceDeclaration(decl)) ||
      decl.typeParameters?.length || (g.cache.partners.get(decl)?.length ?? 1) !== 1) return false;
  return representationTags(file.text.slice(decl.pos, decl.getStart(file))).length > 0;
}

function graphConditionalMemberInfo(g: GraphState, reading: DeclarationReading, ref: Extract<TypeTerm, { k: "reference" }>): MemberReferenceInfo | null {
  const resolved = graphResolveReference(g, ref);
  if (!resolved) {
    const key = definitionKey(ref.reference.target);
    const spec = g.outputs.specDefinitions.find(d => definitionKey(d.declaration) === key);
    if (spec?.expression?.k === "object")
      return { unfolded: null, bases: [], props: null, hasStringIndex: false, isObjectDeclaration: true };
    return null;
  }
  const { decl, args: effectiveArgs, instantiated } = resolved;
  const originalIdentity = graphIdentityOf(g, decl);
  const opaqueRepresentation = graphIsBrand(g, originalIdentity) || graphHasRepresentationTag(g, decl);
  const instInfo = instantiated ? { instantiated: { identity: originalIdentity, args: effectiveArgs } } : {};
  if (isTypeAlias(decl)) {
    const declIsComputed: boolean = graphIsComputedAlias(g, decl);
    if (declIsComputed) return null;
    const unfolded = g.instantiateAt(reading, decl, effectiveArgs, null)(decl.type);
    return { ...instInfo, unfolded, bases: [], props: null, hasStringIndex: false, opaqueRepresentation };
  }
  const inst = g.instantiateAt(reading, decl, effectiveArgs, null);
  const bases: TypeTerm[] = [];
  for (const part of g.cache.partners.get(decl) ?? [decl]) {
    if (!ts.isInterfaceDeclaration(part) && !ts.isClassDeclaration(part)) continue;
    for (const clause of part.heritageClauses ?? []) {
      if (clause.token !== ts.SyntaxKind.ExtendsKeyword) continue;
      for (const expr of clause.types) {
        const baseExpr = expr.expression;
        if (!ts.isIdentifier(baseExpr)) continue;
        const baseSpelling = baseExpr.text;
        const baseDecls = graphTypeDeclarationsOf(g, baseExpr).filter(isTypeDeclaration);
        if (!baseDecls.length) continue;
        const baseNode = graphDeclarationOf(g, baseDecls, baseSpelling);
        const argTerms: TypeTerm[] = [];
        for (const a of expr.typeArguments ?? []) argTerms.push(inst(a));
        const completed = graphCompleteArguments(g, reading, baseNode, argTerms, null, baseNode.name?.text ?? baseSpelling);
        const span: Span = [expr.getStart(expr.getSourceFile()), expr.end];
        bases.push({
          k: "reference",
          reference: { name: baseNode.name?.text ?? baseSpelling, span, arguments: [], target: graphIdentityOf(g, baseNode) },
          args: completed,
          span,
        });
      }
    }
  }
  const shape = graphCollectDeclShapeInfo(g, decl);
  const isObjectDeclaration = ts.isClassDeclaration(decl) || ts.isInterfaceDeclaration(decl);
  const isPrimitiveWrapper = graphIsLibraryDecl(g, decl) && !!decl.name && PRIMITIVE_WRAPPER_NAMES.has(decl.name.text);
  const isEmptyDeclaration = isObjectDeclaration && !graphIsLibraryDecl(g, decl) &&
    shape.allProps.length === 0 && !shape.hasNominalMember && !shape.hasComputedKey && !shape.hasAnyIndex && !shape.hasCallOrConstruct;
  return {
    ...instInfo,
    unfolded: null,
    bases,
    props: shape.propsComplete ? shape.allProps : null,
    hasStringIndex: shape.hasStringIndex,
    hasAnyIndex: shape.hasAnyIndex,
    hasCallOrConstruct: shape.hasCallOrConstruct,
    hasNominalMember: shape.hasNominalMember,
    hasComputedKey: shape.hasComputedKey,
    opaqueRepresentation,
    isEmptyDeclaration,
    isPrimitiveWrapper,
    isObjectDeclaration,
  };
}

function graphReferenceKeysOf(g: GraphState, reading: DeclarationReading, ref: Extract<TypeTerm, { k: "reference" }>, span: Span): TypeTerm | null {
  const resolved = graphResolveReference(g, ref);
  if (!resolved) return null;
  const { decl, args: effectiveArgs } = resolved;
  if (graphIsLibraryDecl(g, decl) || graphHostType(g, decl) || ts.isClassDeclaration(decl)) return null;
  if (isTypeAlias(decl)) {
    const declIsComputed: boolean = graphIsComputedAlias(g, decl);
    if (declIsComputed) return null;
    const unfolded = g.instantiateAt(reading, decl, effectiveArgs, null)(decl.type);
    return keyofTerm(unfolded, span, r => graphReferenceKeysOf(g, reading, r, span));
  }
  const keyParts: TypeTerm[] = [];
  let hasString = false;
  let hasNumber = false;
  let hasSymbol = false;
  const seenKeys = new Set<string>();
  const visited = new Set<string>();
  const walkIface = (iface: TypeDeclaration): boolean => {
    const k = definitionKey(graphIdentityOf(g, iface));
    if (visited.has(k)) return true;
    visited.add(k);
    if (!ts.isInterfaceDeclaration(iface)) return false;
    for (const part of g.cache.partners.get(iface) ?? [iface]) {
      if (!ts.isInterfaceDeclaration(part)) return false;
      for (const m of part.members) {
        if (ts.isIndexSignatureDeclaration(m)) {
          const pt = m.parameters[0]?.type;
          if (!pt) return false;
          if (pt.kind === ts.SyntaxKind.StringKeyword) { hasString = true; hasNumber = true; }
          else if (pt.kind === ts.SyntaxKind.NumberKeyword) hasNumber = true;
          else if (pt.kind === ts.SyntaxKind.SymbolKeyword) hasSymbol = true;
          else return false;
        } else if (ts.isPropertySignatureDeclaration(m) || ts.isMethodSignatureDeclaration(m)) {
          const mn = m.name;
          if (ts.isIdentifier(mn) || ts.isStringLiteral(mn)) {
            if (!seenKeys.has(`s:${mn.text}`)) {
              seenKeys.add(`s:${mn.text}`);
              keyParts.push({ k: "literal", name: "string", text: mn.text, span });
            }
          } else if (ts.isNumericLiteral(mn)) {
            const nk = numericKey(mn.text);
            if (!seenKeys.has(`s:${nk}`)) {
              seenKeys.add(`s:${nk}`);
              keyParts.push({ k: "literal", name: "string", text: nk, span });
            }
          } else if (ts.isComputedPropertyName(mn) && (ts.isIdentifier(mn.expression) || ts.isPropertyAccessExpression(mn.expression))) {
            const lit = graphLiteralKeyOf(g, mn.expression);
            if (lit !== null) {
              if (!seenKeys.has(`s:${lit}`)) {
                seenKeys.add(`s:${lit}`);
                keyParts.push({ k: "literal", name: "string", text: lit, span });
              }
            } else {
              const sym = graphSymbolOf(g, mn.expression);
              if (!seenKeys.has(`u:${sym}`)) {
                seenKeys.add(`u:${sym}`);
                keyParts.push({ k: "unique", symbol: sym, span });
              }
            }
          } else return false;
        }
      }
      for (const clause of part.heritageClauses ?? []) {
        if (clause.token !== ts.SyntaxKind.ExtendsKeyword) continue;
        for (const expr of clause.types) {
          const baseExpr = expr.expression;
          if (!ts.isIdentifier(baseExpr)) return false;
          const baseSpelling = baseExpr.text;
          const baseDecls = graphTypeDeclarationsOf(g, baseExpr).filter(isTypeDeclaration);
          if (!baseDecls.length) return false;
          if (!walkIface(graphDeclarationOf(g, baseDecls, baseSpelling))) return false;
        }
      }
    }
    return true;
  };
  if (!walkIface(decl)) return null;
  if (hasString) keyParts.push({ k: "atom", name: "string", span });
  if (hasNumber) keyParts.push({ k: "atom", name: "number", span });
  if (hasSymbol) keyParts.push({ k: "atom", name: "symbol", span });
  const [only] = keyParts;
  if (!only) return { k: "atom", name: "never", span };
  return keyParts.length === 1 ? only : { k: "union", parts: keyParts, span };
}

function graphReadWithInferBindings(g: GraphState, reading: DeclarationReading, branch: TypeNode,
    bindings: ReadonlyMap<string, TypeTerm>, baseRead: (n: TypeNode) => TypeTerm,
    baseScope?: TermScope): TypeTerm {
  if (!bindings.size) return baseRead(branch);
  const source = branch.getSourceFile();
  const fallback = baseScope ?? g.valueScope(reading, branch, `${g.idOf(source)}#${branch.getText(source)}`);
  const boundScope: TermScope = {
    ...fallback,
    source,
    named: (part, pos, read) => {
      if (ts.isIdentifier(part.typeName) && !part.typeArguments?.length) {
        const bound = bindings.get(part.typeName.text);
        if (bound) return bound;
      }
      const result = fallback.named(part, pos, read);
      if (result.k === "reference") {
        const typeName = part.typeName;
        if (ts.isIdentifier(typeName)) {
          const spelling = typeName.text;
          const decls = graphTypeDeclarationsOf(g, typeName).filter(isTypeDeclaration);
          const [firstDecl] = decls;
          if (firstDecl && !graphIsLibraryDecl(g, firstDecl)) {
            const target = graphDeclarationOf(g, decls, spelling);
            const resolvedArgs = graphResolveReference(g, result)?.args ?? result.args;
            graphRecordInstantiatedApplication(g, reading, target, resolvedArgs, null, pos, `${g.idOf(source)}#${spelling}`);
          }
        }
      }
      return result;
    },
  };
  return typeTerm(boundScope, branch);
}

function graphRecordShapeOf(g: GraphState, reading: DeclarationReading, ref: Extract<TypeTerm, { k: "reference" }>,
    seen: ReadonlySet<string> = new Set()): Extract<TypeTerm, { k: "object" }> | null {
  const key = definitionKey(ref.reference.target);
  if (seen.has(key)) return null;
  const resolved = graphResolveReference(g, ref);
  if (!resolved) return null;
  const { decl, args: effectiveArgs } = resolved;
  if (graphIsLibraryDecl(g, decl) || graphHostType(g, decl) || ts.isClassDeclaration(decl)) return null;
  const nextSeen = new Set([...seen, key]);
  if (isTypeAlias(decl)) {
    const declIsComputed: boolean = graphIsComputedAlias(g, decl);
    if (declIsComputed) return null;
    const body = g.instantiateAt(reading, decl, effectiveArgs, null)(decl.type);
    if (body.k === "object" && !body.calls.length && !body.prototype && !body.host && !body.view) return body;
    if (body.k === "reference" && !deferredOf(body)) return graphRecordShapeOf(g, reading, body, nextSeen);
    return null;
  }
  if (!ts.isInterfaceDeclaration(decl)) return null;
  const parts = g.cache.partners.get(decl) ?? [decl];
  const ownParts: Extract<TypeTerm, { k: "object" }>[] = [];
  for (const part of parts) {
    if (!ts.isInterfaceDeclaration(part)) return null;
    const file = part.getSourceFile();
    const span: Span = [part.getStart(file), part.end];
    const partScope = graphInstantiateAtScope(g, reading, part, effectiveArgs, null);
    const m = members(partScope, part.members, part, span, true);
    if (m.k !== "object" || m.calls.length || m.prototype || m.host || m.view) return null;
    ownParts.push(m);
  }
  const keyStr = (n: PropertyKey) => (typeof n === "string" ? n : `[symbol ${n.symbol}]`);
  const mergeObj = (acc: Extract<TypeTerm, { k: "object" }>, add: Extract<TypeTerm, { k: "object" }>): Extract<TypeTerm, { k: "object" }> | null => {
    const fields = [...acc.fields];
    for (const f of add.fields) {
      const existing = fields.find(x => keyStr(x.name) === keyStr(f.name));
      if (!existing) fields.push(f);
      else if (termText(existing.type) !== termText(f.type) || existing.optional !== f.optional || existing.readonly !== f.readonly) return null;
    }
    const mergeIdx = (a: typeof acc.stringIndex, b: typeof acc.stringIndex): typeof acc.stringIndex | "conflict" => {
      if (!a) return b;
      if (!b) return a;
      if (termText(a.value) !== termText(b.value) || a.readonly !== b.readonly) return "conflict";
      return a;
    };
    const stringIndex = mergeIdx(acc.stringIndex, add.stringIndex);
    const numberIndex = mergeIdx(acc.numberIndex ?? null, add.numberIndex ?? null);
    const symbolIndex = mergeIdx(acc.symbolIndex ?? null, add.symbolIndex ?? null);
    if (stringIndex === "conflict" || numberIndex === "conflict" || symbolIndex === "conflict") return null;
    return {
      k: "object",
      fields,
      stringIndex,
      ...(numberIndex ? { numberIndex } : {}),
      ...(symbolIndex ? { symbolIndex } : {}),
      calls: [],
      span: acc.span,
    };
  };
  const firstOwn = ownParts[0];
  if (!firstOwn) return null;
  let shape: Extract<TypeTerm, { k: "object" }> = firstOwn;
  for (const p of ownParts.slice(1)) {
    const merged = mergeObj(shape, p);
    if (!merged) return null;
    shape = merged;
  }
  const inst = g.instantiateAt(reading, decl, effectiveArgs, null);
  for (const part of parts) {
    if (!ts.isInterfaceDeclaration(part)) continue;
    for (const clause of part.heritageClauses ?? []) {
      if (clause.token !== ts.SyntaxKind.ExtendsKeyword) continue;
      for (const expr of clause.types) {
        const baseExpr = expr.expression;
        if (!ts.isIdentifier(baseExpr)) return null;
        const baseSpelling = baseExpr.text;
        const baseDecls = graphTypeDeclarationsOf(g, baseExpr).filter(isTypeDeclaration);
        if (!baseDecls.length) return null;
        const baseNode = graphDeclarationOf(g, baseDecls, baseSpelling);
        const argTerms: TypeTerm[] = [];
        for (const a of expr.typeArguments ?? []) argTerms.push(inst(a));
        const completed = graphCompleteArguments(g, reading, baseNode, argTerms, null, baseNode.name?.text ?? baseSpelling);
        const span: Span = [expr.getStart(expr.getSourceFile()), expr.end];
        const baseShape = graphRecordShapeOf(g, reading, {
          k: "reference",
          reference: { name: baseNode.name?.text ?? baseSpelling, span, arguments: [], target: graphIdentityOf(g, baseNode) },
          args: completed,
          span,
        }, nextSeen);
        if (!baseShape) return null;
        const merged = mergeObj(shape, baseShape);
        if (!merged) return null;
        shape = merged;
      }
    }
  }
  return shape;
}

function graphEvaluateTermConditional(
  g: GraphState,
  reading: DeclarationReading,
  scope: TermScope,
  part: ts.ConditionalTypeNode,
  pos: Span,
  read: (n: TypeNode) => TypeTerm,
  ownParamNames: readonly string[] | null,
  allowLiteralCond: boolean = true,
): TypeTerm | null {
  const tupleNeverInner = isTupleNeverConditional(part);
  if (tupleNeverInner) {
    return evaluateTupleNeverConditional(part, read(tupleNeverInner), pos, branch => typeTerm(scope, branch));
  }
  let check = part.checkType;
  while (ts.isParenthesizedTypeNode(check)) check = check.type;
  const nakedName = ownParamNames && ts.isTypeReferenceNode(check) && ts.isIdentifier(check.typeName) &&
    !check.typeArguments?.length && ownParamNames.includes(check.typeName.text) ? check.typeName.text : null;
  const bareRef = isBareReferenceConditional(part);
  if (isReferenceInferConditional(part) || (bareRef && graphConditionalTargetInfo(g, reading, bareRef))) {
    const checkTerm = read(part.checkType);
    return evaluateConditionalOnTerm({
      body: part,
      checkTerm,
      distributive: nakedName !== null,
      span: pos,
      readBranch: (branch, bindings) =>
        graphReadWithInferBindings(g, reading, branch, bindings, n => typeTerm(scope, n), scope),
      targetInfo: ref => graphConditionalTargetInfo(g, reading, ref),
      memberInfo: ref => graphConditionalMemberInfo(g, reading, ref),
    });
  }
  if (!allowLiteralCond && !hasObjectExtendsSyntax(part)) return null;
  const checkTerm = read(part.checkType);
  const extTerm = read(part.extendsType);
  return evaluateLiteralConditional(
    part,
    checkTerm,
    extTerm,
    nakedName !== null,
    nakedName,
    pos,
    (branch, bindings) => graphReadWithInferBindings(g, reading, branch, bindings, n => typeTerm(scope, n), scope),
    ref => graphConditionalMemberInfo(g, reading, ref),
  );
}

function graphMakeMappedTransform(g: GraphState, reading: DeclarationReading, baseScope: TermScope,
    mappedNode: ts.MappedTypeNode, objectNode: TypeNode | null, keyName: string): MappedTransform {
  const id = `t${g.work.nextTransformId++}`;
  const apply = (fieldType: TypeTerm, keyTerm: TypeTerm, span: Span): TypeTerm => {
    const valueNode = mappedNode.type;
    if (!valueNode) throw Error("mapped type missing value type");
    const memberScopeRef: { current: TermScope | null } = { current: null };
    const memberScope: TermScope = {
      ...baseScope,
      source: mappedNode.getSourceFile(),
      keys: () => null,
      record: ref => graphRecordShapeOf(g, reading, ref),
      named: (part, pos, read) => {
        if (ts.isIdentifier(part.typeName) && !part.typeArguments?.length && part.typeName.text === keyName)
          return keyTerm;
        const alias = graphAliasOf(g, part);
        if (alias && graphIsComputedAlias(g, alias)) {
          const argTerms: TypeTerm[] = [];
          for (const a of part.typeArguments ?? []) argTerms.push(read(a));
          const completed = graphCompleteArguments(g, reading, alias, argTerms, null, alias.name.text);
          if (!completed.some(graphHasOpenTypeParam)) {
            graphRecordInstantiatedApplication(g, reading, alias, completed, null, pos, `${g.idOf(mappedNode.getSourceFile())}#${alias.name.text}`);
            return g.instantiateAt(reading, alias, completed, null)(alias.type);
          }
        }
        return baseScope.named(part, pos, read);
      },
      computed: (part, pos, read) => {
        if (ts.isIndexedAccessTypeNode(part)) {
          let idx = part.indexType;
          while (ts.isParenthesizedTypeNode(idx)) idx = idx.type;
          if (objectNode && ts.isTypeReferenceNode(idx) && ts.isIdentifier(idx.typeName) && !idx.typeArguments?.length &&
              idx.typeName.text === keyName && graphSameSyntaxNode(part.objectType, objectNode))
            return fieldType;
          const obj = read(part.objectType);
          const k = read(part.indexType);
          const proj = projectTerm(obj, k, pos, r => graphRecordShapeOf(g, reading, r) ?? graphConditionalMemberInfo(g, reading, r)?.unfolded ?? null);
          if (proj) return proj;
        }
        if (ts.isConditionalTypeNode(part) && memberScopeRef.current) {
          const cond = graphEvaluateTermConditional(g, reading, memberScopeRef.current, part, pos, read, null);
          if (cond) return cond;
        }
        if (ts.isTypeOperatorNode(part) && part.operator === ts.SyntaxKind.KeyOfKeyword) {
          const target = read(part.type);
          const keys = keyofTerm(target, pos, r => graphReferenceKeysOf(g, reading, r, pos));
          if (keys) return keys;
        }
        if (ts.isIntersectionTypeNode(part)) {
          const ops: TypeTerm[] = [];
          for (const t of part.types) ops.push(read(t));
          const reduced = reduceLiteralIntersection(ops, pos);
          if (reduced) return reduced;
        }
        return baseScope.computed ? baseScope.computed(part, pos, read) : computedType(graphComputedContext(g, reading), part, pos, read);
      },
      mappedTransform: (innerMapped, innerObj, innerKey) =>
        memberScopeRef.current ? graphMakeMappedTransform(g, reading, memberScopeRef.current, innerMapped, innerObj, innerKey) : null,
    };
    memberScopeRef.current = memberScope;
    return typeTerm(memberScope, valueNode, mappedNode);
  };
  const transform: MappedTransform = { id, apply };
  g.work.deferredTransforms.set(id, transform);
  return transform;
}

function graphInstantiateAtScope(g: GraphState, reading: DeclarationReading, declaration: Node, args: readonly TypeTerm[], use: Node | null): TermScope {
  const source = declaration.getSourceFile();
  const what = `${g.idOf(source)}#${nameOf(declaration)?.getText(source) ?? "a declaration"}`;
  const merged = graphParametersOf(g, declaration);
  const parameters = merged.map(p => p.name.text);
  const argumentOf = (part: Node): TypeTerm | undefined => {
    const index = ts.isTypeReferenceNode(part) && ts.isIdentifier(part.typeName) && !part.typeArguments?.length
      ? parameters.lastIndexOf(part.typeName.text) : -1;
    return index < 0 ? undefined : args[index];
  };
  const paramSet = new Set(parameters);
  const namesParameter = (n: Node): boolean => graphNodeMentionsAny(n, paramSet);
  const captured = (parameter: ts.TypeParameterDeclaration): TypeTerm => {
    const index = merged.findIndex(p => p.name.parent && graphNodeKey(p.name.parent) === graphNodeKey(parameter));
    const argument = args[index];
    if (!argument) throw Error(`${what} has no argument for the captured type parameter ${parameter.name.text}`);
    return argument;
  };
  const outer = g.valueScope(reading, declaration, what, [], captured);
  const scopeRef: { current: TermScope | null } = { current: null };
  const evaluate: ComputedHook = (part, pos, read) => {
    if (!namesParameter(part)) return computedType(graphComputedContext(g, reading), part, pos, read);
    const canProbe = !!use && !ts.isCallExpression(use) && isTypeDeclaration(declaration) && !merged.some(p => p.captured);
    if (ts.isTypeOperatorNode(part) && part.operator === ts.SyntaxKind.KeyOfKeyword) {
      if (canProbe && use) {
        graphComputedContext(g, reading).captures(part);
        return graphProbe(g, { declaration, parameters: merged, form: part, use, span: pos, what });
      }
      const target = read(part.type);
      const keys = keyofTerm(target, pos, r => graphReferenceKeysOf(g, reading, r, pos), true);
      if (keys) return keys;
    }
    if (ts.isConditionalTypeNode(part) && scopeRef.current) {
      const cond = graphEvaluateTermConditional(g, reading, scopeRef.current, part, pos, read, parameters, !canProbe);
      if (cond) return cond;
    }
    if (ts.isIndexedAccessTypeNode(part)) {
      const obj = read(part.objectType);
      const idx = read(part.indexType);
      const proj = projectTerm(obj, idx, pos, r => graphRecordShapeOf(g, reading, r) ?? graphConditionalMemberInfo(g, reading, r)?.unfolded ?? null);
      if (proj) return proj;
    }
    if (ts.isIntersectionTypeNode(part)) {
      const ops: TypeTerm[] = [];
      for (const t of part.types) ops.push(read(t));
      const reduced = reduceLiteralIntersection(ops, pos);
      if (reduced) return reduced;
    }
    if (ts.isTypeReferenceNode(part)) {
      const alias = graphAliasOf(g, part);
      if (alias && graphIsComputedAlias(g, alias)) {
        let body = alias.type;
        while (ts.isParenthesizedTypeNode(body)) body = body.type;
        const mappedIndexed = ts.isIndexedAccessTypeNode(body) && (() => {
          let obj = body.objectType;
          while (ts.isParenthesizedTypeNode(obj)) obj = obj.type;
          return ts.isMappedTypeNode(obj);
        })();
        const paramExtIndex = ts.isConditionalTypeNode(body) ? (() => {
          let ext = body.extendsType;
          while (ts.isParenthesizedTypeNode(ext)) ext = ext.type;
          return ts.isTypeReferenceNode(ext) && ts.isIdentifier(ext.typeName) && !ext.typeArguments?.length
            ? graphParametersOf(g, alias).findIndex(p => ts.isIdentifier(ext.typeName) && p.name.text === ext.typeName.text)
            : -1;
        })() : -1;
        const termComputed = ts.isMappedTypeNode(body) ||
          ts.isIntersectionTypeNode(body) ||
          mappedIndexed ||
          (ts.isConditionalTypeNode(body) && (
            isTupleNeverConditional(body) !== null ||
            isReferenceInferConditional(body) ||
            isPrimitiveOrObjectExtendsSyntax(body) ||
            (() => { const b = isBareReferenceConditional(body); return !!b && !!graphConditionalTargetInfo(g, reading, b); })()
          ));
        if (termComputed || !canProbe || paramExtIndex >= 0) {
          const argTerms: TypeTerm[] = [];
          for (const a of part.typeArguments ?? []) argTerms.push(read(a));
          const completed = graphCompleteArguments(g, reading, alias, argTerms, null, alias.name.text, captured);
          const paramExtAtom = paramExtIndex >= 0 && completed[paramExtIndex] !== undefined && isCondExtendsAtom(completed[paramExtIndex]);
          if ((termComputed || !canProbe || paramExtAtom) && !completed.some(graphHasOpenTypeParam)) {
            graphRecordInstantiatedApplication(g, reading, alias, completed, null, pos, what);
            return g.instantiateAt(reading, alias, completed, null)(alias.type);
          }
        }
      }
    }
    if (!use) throw Error(`${what}: ${part.getText(source)} names the declaration's parameters, ` +
      "and is evaluated only at an application written in source");
    if (merged.some(p => p.captured)) throw Error(`${what}: ${part.getText(source)} names the parameters of ` +
      "a type declared in a block, which TypeScript evaluates only where it closes over no type parameter");
    graphComputedContext(g, reading).captures(part);
    return graphProbe(g, { declaration, parameters: merged, form: part, use, span: pos, what });
  };
  const scope: TermScope = { ...outer,
    keys: part => (namesParameter(part) ? null : graphKeyTypeOf(g, part)),
    record: ref => graphRecordShapeOf(g, reading, ref),
    named: (part, pos, read) => {
      const argument = argumentOf(part);
      if (argument) return argument;
      const name = graphMemberName(g, part.typeName);
      if (name) {
        const known = graphLibrary(g, name, what);
        if (known)
          return libraryTerm(known, libraryArguments(known, part.typeArguments ?? [], read, n => graphKeyTypeOf(g, n)), pos,
            message => { throw Error(`${message} in ${what}`); });
      }
      const alias = graphAliasOf(g, part);
      if (alias && graphIsComputedAlias(g, alias)) {
        if (namesParameter(part)) return evaluate(part, pos, read);
        return computedType(graphComputedContext(g, reading), part, pos, read);
      }
      const result = outer.named(part, pos, read);
      if (name) {
        const decls = graphTypeDeclarationsOf(g, name).filter(isTypeDeclaration);
        const [firstDecl] = decls;
        if (firstDecl && !graphIsLibraryDecl(g, firstDecl) && !graphIsComputedAlias(g, firstDecl)) {
          const targetNode = graphDeclarationOf(g, decls, name.text);
          if (graphParametersOf(g, targetNode).some(p => p.constraint) || graphComputedBounds(g, targetNode)) {
            const argTerms: TypeTerm[] = [];
            for (const a of part.typeArguments ?? []) argTerms.push(read(a));
            const completed = graphCompleteArguments(g, reading, targetNode, argTerms, use, targetNode.name?.text ?? name.text, captured);
            graphRecordInstantiatedApplication(g, reading, targetNode, completed, use, pos, what);
          }
        }
      }
      return result;
    },
    computed: evaluate,
    mappedTransform: (mappedNode, objectNode, keyName) =>
      scopeRef.current ? graphMakeMappedTransform(g, reading, scopeRef.current, mappedNode, objectNode, keyName) : null };
  scopeRef.current = scope;
  return scope;
}

function graphInstantiateAt(g: GraphState, reading: DeclarationReading, declaration: Node, args: readonly TypeTerm[], use: Node | null): (node: TypeNode, bound?: boolean) => TypeTerm {
  const source = declaration.getSourceFile();
  const scope = graphInstantiateAtScope(g, reading, declaration, args, use);
  return (node, bound = false) => typeTerm(bound && !graphProgramFile(g, source)
    ? { ...scope, wildcard: wildcardReadings(node, source) } : scope, node, declaration);
}

function graphCompleteArguments(g: GraphState, reading: DeclarationReading, declaration: Node, written: readonly TypeTerm[], use: Node | null,
    what: string, captured?: (parameter: ts.TypeParameterDeclaration) => TypeTerm): TypeTerm[] {
  const parameters = graphParametersOf(g, declaration);
  const closed: TypeTerm[] = [];
  for (const p of parameters) {
    if (!p.captured) continue;
    const at = p.name.parent;
    if (!captured || !at || !ts.isTypeParameterDeclaration(at))
      throw Error(`${what} is declared in a block and closes over the type parameter ${p.name.text}, which this reading does not state`);
    closed.push(captured(at));
  }
  if (closed.length + written.length > parameters.length) throw Error(`${what} applied to too many type arguments`);
  const completed = [...closed, ...written];
  for (const parameter of parameters.slice(completed.length)) {
    const def = parameter.default;
    if (!def) throw Error(`${what}'s ${parameter.name.text} has neither an argument nor a default`);
    completed.push(g.instantiateAt(reading, declaration, completed, use)(def));
  }
  return completed;
}

function graphLibraryInterface(g: GraphState, name: string): TypeDeclaration {
  return resolutionLibraryInterface(g.checker, g.client, g.libraryFile, (n, w) => graphClean(g, n, w), g.idOf, g.cache.partners, name);
}

function graphLibraryReference(g: GraphState, reading: DeclarationReading, name: string, args: TypeTerm[]): TypeTerm {
  const node = graphLibraryInterface(g, name);
  g.outputs.valueStarts.push(node);
  const target = graphIdentityOf(g, node);
  return { k: "reference", reference: { name, span: [0, 0], arguments: args.map((): Span => [0, 0]), target },
    args: graphCompleteArguments(g, reading, node, args, null, name), span: [0, 0] };
}

function graphSpecLibrary(g: GraphState): SpecLibrary {
  return {
    symbol: w => graphSymbolOf(g, w),
    wellKnownSymbol: name => compatibilityWellKnownSymbol(g.checker, g.client, g.libraryFile, w => graphSymbolOf(g, w), name),
    reference: (node, args, span) => {
      g.outputs.valueStarts.push(node);
      const target = graphIdentityOf(g, node);
      return { k: "reference", reference: { name: target.name, span, arguments: args.map(() => span),
        target }, args: graphCompleteArguments(g, emptyDeclarationReading, node, args, null, target.name), span };
    },
    libraryFile: g.libraryFile,
    reviewed: (body, read) => compatibilityReviewed(g.client, g.probeProgram, body, read),
    collectionIterator: element => graphCollectionIterator(g, emptyDeclarationReading, element),
    reviewedEntries: name => reviewedEntriesFor(name, g.contracts.array, g.contracts.primitives, g.contracts.interfaces),
  };
}

function graphMarkOf(g: GraphState, identity: DeclarationIdentity): number {
  return resolutionMarkOf(g.outputs.symbolIndex, g.outputs.symbols, identity);
}

function graphCollectionIterator(g: GraphState, reading: DeclarationReading, element: TypeTerm): TypeTerm {
  if (!g.outputs.collectionDefinitions.length) {
    g.outputs.collectionDefinitions.push(nativeCollectionIteratorDefinition(
      graphMarkOf(g, collectionIteratorMark), args => graphLibraryReference(g, reading, "IterableIterator", [...args])));
  }
  return nativeCollectionIterator(element);
}

function graphCollectionView(g: GraphState, reading: DeclarationReading, kind: CollectionKind, args: TypeTerm[]): TypeTerm {
  if (!g.outputs.viewsListed.has(kind)) {
    const ov = graphSpecLibrary(g);
    const iterator = ov.wellKnownSymbol("iterator");
    const toStringTag = ov.wellKnownSymbol("toStringTag");
    if (iterator === null || toStringTag === null)
      throw Error(`the standard library declares no Symbol.iterator or Symbol.toStringTag, which a ${kind} is read by`);
    g.outputs.collectionDefinitions.push(nativeCollectionViewDefinition(kind, { iterator, toStringTag }, element => graphCollectionIterator(g, reading, element)));
    g.outputs.viewsListed.add(kind);
  }
  return nativeCollectionView(kind, args);
}

function graphRegexpKeys(g: GraphState, reading: DeclarationReading): RegExpKeys {
  let keys = g.outputs.keysRead;
  if (!keys) {
    const ov = graphSpecLibrary(g);
    const known = (name: string): number => {
      const symbol = ov.wellKnownSymbol(name);
      if (symbol === null) throw Error(`the standard library declares no Symbol.${name}, which a regex's methods are keyed by`);
      return symbol;
    };
    keys = { match: known("match"), matchAll: known("matchAll"), replace: known("replace"),
      search: known("search"), split: known("split"), matcher: graphMarkOf(g, marks.matcher),
      stringIterator: graphMarkOf(g, marks.stringIterator) };
    g.outputs.keysRead = keys;
  }
  return { ...keys, iterator: element => graphLibraryReference(g, reading, "Iterator", [element]) };
}

function graphNativeMatches(g: GraphState): RegExpKeys {
  const keys = graphRegexpKeys(g, emptyDeclarationReading);
  if (!g.outputs.regexpDefinitions.length) g.outputs.regexpDefinitions.push(nativeIteratorDefinition(keys));
  return keys;
}
function graphNamespaceFunction(g: GraphState, binding: { name: string; at: Identifier; specifier: string; imported: string },
    nodes: readonly Node[]): Omit<ValueRoot, "binding"> | null {
  const { checker, client, services } = g;
  const member = binding.imported === "default" ? undefined : binding.imported.slice("default.".length);
  const entries = moduleEntries(binding.specifier, "default", g.contracts.modules);
  const what = `the default import of ${binding.specifier}`;
  const symbol = checker.getSymbolAtLocation(binding.at);
  if (!symbol) throw Error(`TypeScript binds no ${what}`);
  const calls: ts.CallExpression[] = [];
  const find = (n: Node): void => {
    if (graphLeft(g, n)) return;
    if (ts.isIdentifier(n) && n !== binding.at && n.text === binding.name &&
        checker.getSymbolAtLocation(n)?.id === symbol.id && ts.isCallExpression(n.parent) && n.parent.expression === n)
      calls.push(n.parent);
    n.forEachChild(find);
  };
  if (member === undefined) find(client);
  else
    for (const use of (services.rootsRequested.namespaceMembers ?? []).find(m => m.local === binding.name)?.uses ?? []) {
      const access = expressionAt(client, use.span);
      const call = access?.parent;
      if (!access || !call || !ts.isCallExpression(call) || call.expression !== access)
        throw Error(`${binding.name} is only called`);
      calls.push(call);
    }
  const spanOf = (node: Node): Span => [node.getStart(client), node.end];
  const entryAt = (call: ts.CallExpression, memberNameStr: string | undefined): ModuleEntry => {
    const declaration = checker.getResolvedSignature(call)?.declaration?.resolve();
    const written = declaration ? declaration.getText(declaration.getSourceFile()) : "";
    const text = reviewedText(written);
    const entry = declaration ? entries.find(e => e.member === memberNameStr && e.signature === written) : undefined;
    if (!entry)
      throw Error(`${memberNameStr === undefined ? binding.name : `${binding.name}.${memberNameStr}`}(…) is not declared as reviewed: ${text}`);
    if (declaration && entry.meta !== undefined) {
      const pkgPin: CheckedPackagePin | null = entry.meta.packagePin !== undefined
        ? verifyPackagePin(declaration.getSourceFile().fileName, entry.meta.packagePin, entry.meta)
        : null;
      const prov = provenanceForEntry(
        g.contracts, entry, "module",
        { specifier: binding.specifier, imported: binding.imported, local: binding.name },
        reviewedTexts(entry), entry.meta, pkgPin,
      );
      if (prov !== null) g.services.observations.contractUsed?.(prov);
    }
    return entry;
  };
  const lowered = (call: ts.CallExpression): boolean => {
    const [value, message, ...more] = call.arguments;
    return ts.isExpressionStatement(call.parent) && call.parent.expression === call && !!value && !more.length &&
      !call.typeArguments?.length && !call.arguments.some(ts.isSpreadElement) &&
      (!message || ts.isStringLiteral(message) || ts.isNoSubstitutionTemplateLiteral(message));
  };
  const chosen = new Map<ModuleEntry, Span>();
  for (const call of calls) {
    if (call.questionDotToken) throw Error(`${binding.name} is called without an optional chain`);
    const entry = entryAt(call, member);
    const span = spanOf(call);
    chosen.set(entry, span);
    if (entry.lowering === "test" && lowered(call)) {
      g.work.assertionSpans.push(span);
      services.operationAnswers.assertionCall?.(span);
    }
  }
  const forms = (entry: ModuleEntry, receiver: TypeTerm | null, at: Span): FunctionTerm[] => {
    const effect = entry.effect ?? ordinaryEffect;
    const plain: FunctionTerm = { k: "function", effect, receiver, params: entry.stated.params,
      rest: entry.stated.rest ?? null, result: entry.stated.result, span: at };
    return entry.promise
      ? [plain, { ...plain, effect: withPromise(effect, entry.promise.kind === "guards"
          ? { guards: { param: entry.promise.param } } : { asserts: { param: entry.promise.param } }),
          result: entry.promise.type }]
      : [plain];
  };
  const entriesChosen = [...chosen];
  const binders = entriesChosen.flatMap(([entry]) => entry.stated.binders);
  if (new Set(binders).size !== binders.length)
    throw Error(`${binding.name} selects generic overloads binding the same type parameter name`);
  const signaturesList = entriesChosen.flatMap(([entry, at]) => forms(entry, null, at));
  const [first] = nodes;
  if (!first) throw Error(`TypeScript declares no ${what}`);
  const source = first.getSourceFile();
  const at: Span = [first.getStart(source), first.end];
  if (!signaturesList.length) return null;
  return { declaration: { module: g.idOf(source), name: member === undefined ? "default" : `default.${member}`, span: at },
    construct: false, typeParams: binders.map(name => ({ name, bound: null, resolution: null })),
    type: oneTerm(signaturesList, at) };
}

function graphProgramModule(g: GraphState, path: string): SourceFile | undefined {
  for (const n of g.program.getSourceFileNames()) {
    if (orAbsent(realPath, n) === path) return g.program.getSourceFile(n);
  }
  return undefined;
}

function graphReexported(g: GraphState, from: SourceFile, specifier: string, imported: string, depth: number):
    { description: FamilyDescription; value: unknown } | null {
  if (depth > 16) return null;
  for (const s of from.statements) {
    if ((ts.isImportDeclaration(s) || ts.isExportDeclaration(s)) && s.moduleSpecifier !== undefined &&
        ts.isStringLiteral(s.moduleSpecifier) && s.moduleSpecifier.text === specifier && s.attributes)
      return null;
  }
  const bound = importedExport(from.fileName, specifier, imported);
  if (!bound) return null;
  if (bound.description !== undefined) return bound;
  const module = graphProgramModule(g, bound.program);
  if (!module || module.isDeclarationFile || isHostFile(module.fileName)) return null;
  for (const s of module.statements) {
    if (!ts.isExportDeclaration(s) || s.isTypeOnly || !s.exportClause || !ts.isNamedExports(s.exportClause) ||
        !s.moduleSpecifier || !ts.isStringLiteral(s.moduleSpecifier)) continue;
    const element = s.exportClause.elements.find(e => !e.isTypeOnly && e.name.text === imported);
    if (element) return graphReexported(g, module, s.moduleSpecifier.text, element.propertyName?.text ?? element.name.text, depth + 1);
  }
  return null;
}

function graphBindingGuard(g: GraphState, binding: { specifier: string; imported: string; typeOnly: boolean }): GuardEntry | null {
  const bound = binding.typeOnly ? null : graphReexported(g, g.client, binding.specifier, binding.imported, 0);
  return bound ? guardOfExport(bound.description, bound.value) : null;
}

function graphBoundHostEnum(g: GraphState, binding: { specifier: string; imported: string; typeOnly: boolean },
    enums: readonly ts.EnumDeclaration[]): boolean {
  const [first] = enums;
  const description = first ? familyOfFile(first.getSourceFile().fileName) : null;
  const bound = binding.typeOnly ? null : graphReexported(g, g.client, binding.specifier, binding.imported, 0);
  return !!description && !!bound && bound.description === description && bound.value !== undefined && bound.value === hostEnumObject(description, first?.name.text ?? "");
}

function collectImportsAndRoots(g: GraphState): void {
  const { checker, client, idOf, libraryFile } = g;
  const { rootsRequested, operationAnswers, typeAnswers, enumAnswers, observations } = g.services;
  const unread = new Set(rootsRequested.unread ?? []);
  for (const binding of importBindings(client, rootsRequested.namespaceMembers ?? [], g.contracts.modules).filter(b => !unread.has(b.name))) {
    try {
      const nodes = graphResolveDeclarations(g, binding.at, binding.name);
      const value = !binding.typeOnly && nodes.some(n => !isTypeAlias(n) && !ts.isInterfaceDeclaration(n));
      const origin = value ? nodeOrigin(nodes) : null;
      const direct = builtinModule(binding.specifier);
      const exported = origin === null || direct ? null : exportedName(nodes);
      if (origin !== null && !direct && exported === null)
        throw Error(`${binding.name}, which ${binding.specifier} re-exports from node:${origin}, is read through a direct import of node:${origin} alone`);
      const unreviewed = (): Error => Error(direct
        ? `${binding.name} of ${binding.specifier} is a value no entry of the library-modules spec reviews`
        : `${binding.name}, which ${binding.specifier} re-exports from node:${origin}, is a value no entry of the library-modules spec reviews`);
      const enums = graphEnumsOf(g, binding.at);
      if (enums && value && (direct || origin !== null)) throw unreviewed();
      if (enums) {
        enumAnswers.importedEnum?.(binding.name, graphEnumMembersOf(g, enums, binding.name), graphEnumReverse(g, enums, enums[0]?.name.text ?? binding.name));
        if (!binding.typeOnly)
          g.outputs.values.push(toValueRoot({ local: binding.name, imported: binding.imported,
            specifier: binding.specifier, span: binding.span }, graphValueOf(g, emptyDeclarationReading, nodes, binding.name, graphBindingGuard(g, binding), graphBoundHostEnum(g, binding, enums))));
        continue;
      }
      const reviewedNode = direct ? moduleEntries(binding.specifier, binding.imported, g.contracts.modules)
        : origin !== null && exported !== null ? moduleEntries(origin, exported, g.contracts.modules) : [];
      const reviewedExternal = !direct && origin === null && !binding.typeOnly
        ? moduleEntries(binding.specifier, binding.imported, g.contracts.modules)
        : [];
      const reviewed = reviewedNode.length > 0 ? reviewedNode : reviewedExternal;
      const isNodeModule = direct || origin !== null;
      const module = binding.specifier.startsWith("node:") ? binding.specifier.slice("node:".length) : binding.specifier;
      if (!binding.typeOnly && (module === "assert" || (module === "assert/strict" &&
          binding.imported !== "default" && !binding.imported.startsWith("default."))))
        throw Error(`${binding.name} of ${binding.specifier} is read through the default import of node:assert/strict alone`);
      if (!binding.typeOnly && (binding.imported === "default" || binding.imported.startsWith("default.")) &&
          moduleEntries(binding.specifier, "default", g.contracts.modules).some(e => e.member !== undefined)) {
        const val = graphNamespaceFunction(g, binding, nodes);
        if (val) g.outputs.values.push(toValueRoot({ local: binding.name, imported: binding.imported,
          specifier: binding.specifier, span: binding.span }, val));
        continue;
      }
      if (!binding.typeOnly && reviewed.length) {
        if (reviewed.some(e => e.serialized !== undefined)) {
          const symbol = checker.getSymbolAtLocation(binding.at);
          const find = (n: Node): void => {
            if (graphLeft(g, n)) return;
            const call = n.parent;
            if (symbol && ts.isIdentifier(n) && n !== binding.at && checker.getSymbolAtLocation(n)?.id === symbol.id &&
                call && ts.isCallExpression(call) && call.expression === n && !call.questionDotToken &&
                !call.arguments.some(ts.isSpreadElement)) {
              const declaration = checker.getResolvedSignature(call)?.declaration?.resolve();
              const written = declaration ? declaration.getText(declaration.getSourceFile()) : "";
              const entry = reviewed.find(e => reviewedTexts(e).includes(written));
              const read = entry?.serialized !== undefined && call.arguments.length <= entry.stated.params.length
                ? hrefRead(call) : null;
              if (read && entry?.serialized !== undefined) {
                const span: Span = [read.getStart(client), read.end];
                g.work.serializedReads.push({ span, name: entry.serialized });
                operationAnswers.globalIntrinsic?.(span, entry.serialized);
              }
            }
            n.forEachChild(find);
          };
          find(client);
        }
        g.outputs.values.push(toValueRoot({ local: binding.name, imported: binding.imported,
          specifier: binding.specifier, span: binding.span }, graphModuleValue(g, nodes, reviewed, binding.name, {
            specifier: binding.specifier, imported: binding.imported, local: binding.name, isNode: isNodeModule,
          })));
        continue;
      }
      if (value && (direct || origin !== null)) throw unreviewed();
      const [node] = nodes;
      const valueNodes = nodes.filter(n => !isTypeAlias(n) && !ts.isInterfaceDeclaration(n));
      const typeNodes = nodes.filter(isTypeDeclaration);
      const allowedMerged = nodes.every(n => isTypeDeclaration(n) || ts.isVariableDeclaration(n) ||
        ts.isFunctionDeclaration(n) || ts.isEnumDeclaration(n));
      const validValueSide = valueNodes.length <= 1 || valueNodes.every(ts.isFunctionDeclaration) ||
        valueNodes.every(ts.isEnumDeclaration);
      if (!node || (nodes.length > 1 && (!allowedMerged || !validValueSide || (!typeNodes.length && !valueNodes.length))))
        throw Error(`TypeScript found ${nodes.length} declarations for ${binding.name}`);
      if (!binding.typeOnly && valueNodes.length > 0) {
        const [valueNode] = valueNodes;
        const guard = valueNode && valueNodes.length === 1 && ts.isFunctionDeclaration(valueNode) && valueNode.name &&
          isHostFile(valueNode.getSourceFile().fileName) ? graphBindingGuard(g, binding) : null;
        const entry = guard && valueNode && ts.isFunctionDeclaration(valueNode) && valueNode.name?.text === guard.name &&
          familyOfGuard(guard) === familyOfFile(valueNode.getSourceFile().fileName) ? guard : null;
        const val = graphValueOf(g, emptyDeclarationReading, valueNodes, binding.name, entry);
        const valueIndex = g.outputs.values.length;
        g.outputs.values.push(toValueRoot({ local: binding.name, imported: binding.imported,
          specifier: binding.specifier, span: binding.span }, val));
        if (valueNodes.length === 1 && valueNode && ts.isFunctionDeclaration(valueNode) && g.work.computedFunctionDecls.has(valueNode)) {
          const external = !graphProgramFile(g, valueNode.getSourceFile()) || graphAmbient(valueNode);
          g.work.pendingComputedValues.push({ index: valueIndex, reading: emptyDeclarationReading, node: valueNode, what: binding.name, external, span: binding.span });
        }
        const forms = val.type.k === "intersection" ? val.type.parts : [val.type];
        const plainForm = forms.find(f => f.k === "function" && f.effect.promise === null);
        const domain = plainForm?.k === "function" ? plainForm.params[0] : undefined;
        if (entry && domain && valueNode && ts.isFunctionDeclaration(valueNode)) {
          const constants = graphGuardConstants(g, valueNode, entry);
          const tags = entry.tags.map(name => {
            const v = constants.find(c => c.name === name)?.value;
            if (v === undefined) throw Error(`the family's constants hold no ${name}, a tag of ${entry.name}`);
            return v;
          });
          observations.hostGuard?.(binding.name, entry, domain,
            entry.kind === "node" ? familyOfGuard(entry).tag.field : null, tags);
        }
      }
      if (!nodes.some(isTypeDeclaration)) continue;
      const known = graphLibrary(g, binding.at, binding.name);
      if (known?.k === "stated") {
        typeAnswers.library?.(binding.span, known, binding.name);
        continue;
      }
      const declaration = graphLookup(g, binding.at, binding.name);
      if (graphIsComputedAlias(g, declaration) || graphComputedMembers(g, declaration)) continue;
      g.outputs.roots.push({ node: declaration, root: { binding: { kind: "import", local: binding.name,
        imported: binding.imported, specifier: binding.specifier, span: binding.span },
      declaration: graphIdentityOf(g, declaration) } });
    } catch (error) {
      refuseGraphAt(binding.span, error);
    }
  }
  for (const member of rootsRequested.namespaceMembers ?? [])
    for (const use of member.uses.filter(u => u.callee)) {
      const name = identifierAt(client, use.name);
      const type = name ? checker.getTypeAtLocation(name) : undefined;
      if (!name || !type) throw declarationError(use.span, "TypeScript types no namespace member here");
      if (checker.getSignaturesOfType(type, SignatureKind.Call).some(s => s.thisParameter !== undefined))
        throw declarationError(use.span, `the call of ${member.local} passes the namespace object as \`this\`, which its declared \`this\` parameter constrains`);
    }
  for (const span of rootsRequested.ambient ?? []) {
    const identifier = identifierAt(client, span);
    if (!identifier) throw declarationError(span, "TypeScript ambient declaration missing");
    const statement = client.statements.find(s => s.pos <= identifier.pos && identifier.end <= s.end);
    const at: Span = statement ? [statement.getStart(client), statement.end] : span;
    try {
      const resolvedNodes = graphResolveDeclarations(g, identifier, identifier.text);
      const ambientContracts = resolvedNodes.length > 0 && resolvedNodes.every(isGenuineAmbientValueDecl)
        ? g.contracts.globals.filter(
            e => e.origin === "ambient" && e.global === identifier.text && e.member === undefined,
          )
        : [];
      if (ambientContracts.length > 0) {
        g.outputs.values.push(toValueRoot({ local: identifier.text, imported: identifier.text, specifier: ambientSpecifier,
          span: at }, graphAmbientContractValue(g, resolvedNodes, ambientContracts, identifier.text)));
        continue;
      }
      const valueIndex = g.outputs.values.length;
      g.outputs.values.push(toValueRoot({ local: identifier.text, imported: identifier.text, specifier: ambientSpecifier,
        span: at }, graphValueOf(g, emptyDeclarationReading, resolvedNodes, identifier.text)));
      const [firstAmb] = resolvedNodes;
      if (resolvedNodes.length === 1 && firstAmb && ts.isFunctionDeclaration(firstAmb) && g.work.computedFunctionDecls.has(firstAmb)) {
        g.work.pendingComputedValues.push({ index: valueIndex, reading: emptyDeclarationReading, node: firstAmb, what: identifier.text, external: true, span: at });
      }
    } catch (error) {
      refuseGraphAt(at, error);
    }
  }
  for (const span of rootsRequested.reexports ?? []) {
    const statement = client.statements.find(s => s.getStart(client) === span[0] && s.end === span[1]);
    if (!statement) throw declarationError(span, "TypeScript re-export missing");
    try {
      graphClean(g, statement, "a re-export");
    } catch (error) {
      refuseGraphAt(span, error);
    }
  }
  for (const span of rootsRequested.locals ?? []) {
    const declaration = client.statements.find(statement =>
      isTypeDeclaration(statement) &&
      statement.getStart(client) === span[0] && statement.end === span[1]) ?? localClassAt(client, span);
    if (!declaration || !isTypeDeclaration(declaration) || !declaration.name)
      throw declarationError(span, "TypeScript local declaration missing");
    try {
      const node = graphLookup(g, declaration.name, declaration.name.text);
      if (isTypeAlias(node) && graphAssociatedAlias(g, node)) {
        g.work.resolutionContextAt ??= span;
        typeAnswers.associatedAlias?.(declaration.name.text, graphIdentityOf(g, node));
        continue;
      }
      if (g.outputs.roots.some(r => r.node === node) || graphIsComputedAlias(g, node) || graphComputedMembers(g, node)) continue;
      g.outputs.roots.push({ node, root: { binding: { kind: "local", local: declaration.name.text, span },
        declaration: graphIdentityOf(g, node) } });
    } catch (error) {
      refuseGraphAt(span, error);
    }
  }
  for (const span of rootsRequested.globals ?? []) {
    const identifier = identifierAt(client, span);
    if (!identifier) throw declarationError(span, "TypeScript global reference missing");
    const qualified = identifier.parent && ts.isQualifiedName(identifier.parent) ? identifier.parent : null;
    if (qualified) {
      try {
        const known = graphMemberName(g, qualified) ? graphLibrary(g, identifier, `Intl.${identifier.text}`) : null;
        if (!known) throw Error(`a qualified type reference in ${idOf(client)}`);
        typeAnswers.library?.(span, known, identifier.text);
      } catch (error) {
        refuseGraphAt(span, error);
      }
      continue;
    }
    if (g.outputs.roots.some(r => r.root.binding.local === identifier.text)) continue;
    const declaration = targetOf(checker, identifier)?.declarations[0]?.resolve();
    if (!declaration || ts.isTypeParameterDeclaration(declaration) ||
        declaration.getSourceFile().fileName === client.fileName) continue;
    try {
      if (isTypeAlias(declaration) && declaration.name.text === "Awaited" &&
          libraryFile(declaration.getSourceFile())) {
        g.work.resolutionContextAt ??= span;
        typeAnswers.awaited?.(span);
        continue;
      }
      if (isTypeAlias(declaration) && graphVerifierFile(g, declaration.getSourceFile()) &&
          declaration.name.text === "Effects") {
        typeAnswers.effects?.(span);
        continue;
      }
      if (isTypeAlias(declaration) && graphVerifierFile(g, declaration.getSourceFile()) &&
          declaration.name.text === "Fresh") {
        typeAnswers.fresh?.(span);
        continue;
      }
      if (isTypeAlias(declaration) && graphVerifierFile(g, declaration.getSourceFile()) &&
          declaration.name.text === "SafeInt") {
        typeAnswers.safeInt?.(span);
        continue;
      }
      if (isTypeAlias(declaration) && graphVerifierFile(g, declaration.getSourceFile()) &&
          declaration.name.text === "Dense") {
        typeAnswers.dense?.(span);
        continue;
      }
      if (isTypeAlias(declaration) && graphVerifierFile(g, declaration.getSourceFile()) &&
          declaration.name.text === "Footprint") {
        typeAnswers.footprint?.(span);
        continue;
      }
      if (isTypeAlias(declaration) && graphVerifierFile(g, declaration.getSourceFile()) &&
          declaration.name.text === "AtMost") {
        typeAnswers.atMost?.(span);
        continue;
      }
      if (isTypeAlias(declaration) && graphVerifierFile(g, declaration.getSourceFile()) &&
          declaration.name.text === "Join") {
        typeAnswers.join?.(span);
        continue;
      }
      if (isTypeAlias(declaration) && graphVerifierFile(g, declaration.getSourceFile()) &&
          (declaration.name.text === "Resolvable" || declaration.name.text === "Awaitable")) {
        g.work.resolutionContextAt ??= span;
        if (declaration.name.text === "Resolvable") typeAnswers.resolvable?.(span);
        else typeAnswers.awaitable?.(span);
        continue;
      }
      const known = graphLibrary(g, identifier, identifier.text);
      if (known) {
        typeAnswers.library?.(span, known, identifier.text);
        continue;
      }
      const node = graphLookup(g, identifier, identifier.text);
      if (graphIsComputedAlias(g, node) || graphComputedMembers(g, node)) continue;
      g.outputs.roots.push({ node, root: { binding: { kind: "global", local: identifier.text, span },
        declaration: graphIdentityOf(g, node) } });
    } catch (error) {
      refuseGraphAt(span, error);
    }
  }
}

const PRIMITIVE_ONLY_FLAGS = TypeFlags.StringLike | TypeFlags.NumberLike | TypeFlags.BooleanLike |
  TypeFlags.BigIntLike | TypeFlags.ESSymbolLike | TypeFlags.Void | TypeFlags.Undefined | TypeFlags.Null | TypeFlags.Never;

/** Whether `type` may hold an array or tuple at runtime (excluding purely primitive/nullish types). */
function mayBeArray(type: Type): boolean {
  if (isUnionType(type)) return type.getTypes().some(mayBeArray);
  if (isIntersectionType(type)) return type.getTypes().every(mayBeArray);
  return (type.flags & PRIMITIVE_ONLY_FLAGS) === 0;
}

/** Collect property keys destructured by object binding patterns in `client`
 * (not covered by `operationsRequested.memberReceivers`), dispatching by the
 * pattern's type to primitive, function, and array prototype demands alike. */
function collectObjectBindingDemand(
  checker: Checker,
  client: SourceFile,
  onDemand: (type: Type | undefined, at: Span, demand: KeyDemand) => void,
): void {
  const visit = (node: Node): void => {
    if (ts.isObjectBindingPattern(node)) {
      const demand = emptyKeyDemand();
      for (const el of node.elements) {
        if (el.propertyName) {
          if (ts.isIdentifier(el.propertyName) || ts.isStringLiteral(el.propertyName) ||
              ts.isNumericLiteral(el.propertyName)) {
            demand.keys.add(el.propertyName.text);
          } else if (ts.isComputedPropertyName(el.propertyName)) {
            const sym = symbolPropertyName(el.propertyName.expression);
            if (sym !== null) demand.keys.add(sym);
            else demand.open = true;
          }
        } else if (el.name && ts.isIdentifier(el.name)) {
          demand.keys.add(el.name.text);
        }
      }
      if (demand.open || demand.keys.size > 0) {
        const span: Span = [node.getStart(client), node.end];
        onDemand(checker.getTypeAtLocation(node), span, demand);
      }
    }
    node.forEachChild(visit);
  };
  visit(client);
}

/** Collect property and well-known symbol keys named on object types across the
 * collected declarations so structural subtyping against `Array.prototype`
 * (e.g. `Iterable<T>`) demands the corresponding prototype members. */
function collectTermArrayDemand(terms: readonly (TypeTerm | null | undefined)[],
    knownSymbols: ReadonlyMap<number, string>, demand: KeyDemand): void {
  const visit = (term: TypeTerm | null | undefined): void => {
    if (!term) return;
    visitType(term, t => {
      if (t.k !== "object") return;
      for (const f of t.fields) {
        if (typeof f.name === "string") {
          demand.keys.add(f.name);
        } else {
          const name = knownSymbols.get(f.name.symbol);
          if (name !== undefined) demand.keys.add(name);
        }
      }
    });
  };
  for (const term of terms) visit(term);
}

function collectPrototypes(g: GraphState): void {
  const { checker, client, libraryFile } = g;
  const { rootsRequested, operationsRequested } = g.services;
  const ov = graphSpecLibrary(g);
  const primitiveDemands = new Map<PrimitiveKind, { at: Span; demand: KeyDemand }>();
  const addPrimitiveDemand = (kind: PrimitiveKind, at: Span, incoming: KeyDemand): void => {
    const existing = primitiveDemands.get(kind);
    if (!existing) {
      const demand = emptyKeyDemand();
      mergeKeyDemand(demand, incoming);
      primitiveDemands.set(kind, { at, demand });
    } else {
      mergeKeyDemand(existing.demand, incoming);
    }
  };
  let functionDemand: { at: Span; demand: KeyDemand } | undefined;
  const addFunctionDemand = (at: Span, incoming: KeyDemand): void => {
    if (!functionDemand) {
      const demand = emptyKeyDemand();
      mergeKeyDemand(demand, incoming);
      functionDemand = { at, demand };
    } else {
      mergeKeyDemand(functionDemand.demand, incoming);
    }
  };
  const arrayDemand = g.work.arrayDemand;
  collectObjectBindingDemand(checker, client, (type, span, demand) => {
    for (const kind of type ? primitivesOf(type) : []) addPrimitiveDemand(kind, span, demand);
    if (!type || mayBeArray(type)) mergeKeyDemand(arrayDemand, demand);
    if (type && functionLike(checker, type)) addFunctionDemand(span, demand);
  });
  for (const span of operationsRequested.memberReceivers ?? []) {
    const receiver = expressionAt(client, span);
    if (!receiver) throw declarationError(span, "TypeScript member receiver missing");
    const type = checker.getTypeAtLocation(receiver);
    const kinds = type ? primitivesOf(type) : [];
    const member = receiver.parent;
    const demand = member ? memberKeyDemand(checker, member) : emptyKeyDemand(true);
    if (demand === null) continue;
    for (const kind of kinds) addPrimitiveDemand(kind, span, demand);
    if (!type || mayBeArray(type)) mergeKeyDemand(arrayDemand, demand);
    if (type && functionLike(checker, type)) {
      if (member && writtenMember(member) && demandedSpecEntries(g.contracts.functionProto, demand).length > 0)
        refuseGraphAt([member.getStart(client), member.end], Error(
          "a write of `toString` on a function is outside the fragment: the program's functions own no `toString` (SOURCE-CONTRACTS.md, \"Function.prototype.toString\")"));
      addFunctionDemand(span, demand);
    }
  }
  for (const name of ["Object", "Function"]) {
    const parts = (checker.resolveName(name, SymbolFlags.Interface, client, false)?.declarations ?? [])
      .map(d => d.resolve()).filter((n): n is InterfaceDeclaration => !!n && ts.isInterfaceDeclaration(n));
    const { refusal } = mergeRefusal(checker, libraryFile, parts, ov.reviewed, ov.reviewedEntries);
    if (refusal) throw declarationError(rootsRequested.root ?? [0, 0], mergeMessage(name, refusal));
  }
  g.work.arraysAt = rootsRequested.arrays ?? null;
  for (const [kind, { at, demand }] of primitiveDemands) {
    const entries = demandedSpecEntries(g.contracts.primitives[kind], demand);
    if (entries.length === 0) continue;
    try {
      const separators = kind === "string" && entries.some(e => e.name === "split") ? splitSeparators(client) : [];
      const definition = primitivePrototype(checker, client, ov, kind, separators, entries);
      const name = primitivePrototypeName(kind);
      for (const entry of entries) {
        const prov = provenanceForEntry(
          g.contracts, entry, "prototype",
          { declModule: definition.declaration.module, declName: definition.declaration.name, memberKey: entry.name },
          [entry.signature], entry.meta, null,
        );
        if (prov !== null) g.services.observations.contractUsed?.(prov);
      }
      g.outputs.primitiveProtos.push(definition);
      g.outputs.values.push({ binding: { local: name, imported: name, specifier: prototypeSpecifier, span: at },
        declaration: definition.declaration, construct: false, typeParams: [],
        type: { k: "reference", reference: { name: definition.declaration.name, span: at, arguments: [],
          target: definition.declaration }, args: [], span: at } });
    } catch (error) {
      refuseGraphAt(at, error);
    }
  }
  if (functionDemand) {
    const entries = demandedSpecEntries(g.contracts.functionProto, functionDemand.demand);
    if (entries.length > 0) {
      const at = functionDemand.at;
      try {
        const definition = functionPrototype(checker, client, ov, entries);
        for (const entry of entries) {
          const prov = provenanceForEntry(
            g.contracts, entry, "prototype",
            { declModule: definition.declaration.module, declName: definition.declaration.name, memberKey: entry.name },
            [entry.signature], entry.meta, null,
          );
          if (prov !== null) g.services.observations.contractUsed?.(prov);
        }
        g.outputs.primitiveProtos.push(definition);
        g.outputs.values.push({ binding: { local: functionPrototypeName, imported: functionPrototypeName,
            specifier: prototypeSpecifier, span: at },
          declaration: definition.declaration, construct: false, typeParams: [],
          type: { k: "reference", reference: { name: definition.declaration.name, span: at,
            arguments: [], target: definition.declaration }, args: [], span: at } });
      } catch (error) {
        refuseGraphAt(at, error);
      }
    }
  }
}
function graphPromiseType(g: GraphState, argument: TypeTerm): TypeTerm {
  const promise = resolutionPromise(g.checker, g.client, (n, w) => graphClean(g, n, w), g.idOf, g.cache.partners);
  if (!g.outputs.valueStarts.includes(promise)) g.outputs.valueStarts.push(promise);
  return { k: "reference", reference: { name: "Promise", span: [0, 0],
    arguments: [[0, 0]], target: graphIdentityOf(g, promise) }, args: [argument], span: [0, 0] };
}

function graphListStable(g: GraphState, at: Span): void {
  if (g.work.stableListed) return;
  try { graphPromiseType(g, { k: "atom", name: "unknown", span: [0, 0] }); }
  catch (error) { throw declarationError(at, messageOf(error), error); }
  g.work.stableListed = true;
}

function graphListIntrinsics(g: GraphState, at: Span, names: string[]): void {
  const needed = new Set(names.filter(name => !g.work.intrinsicsListed.has(name)));
  if (!needed.size) return;
  if ([...needed].some(name => resolutionIntrinsics.includes(name))) graphListStable(g, at);
  try {
    for (const intrinsic of intrinsics(arg => graphPromiseType(g, arg), needed, (kind, args) => graphCollectionView(g, emptyDeclarationReading, kind, args)))
      g.outputs.values.push({ binding: { local: intrinsic.name, imported: intrinsic.name,
        specifier: intrinsicModule, span: at },
        declaration: { module: intrinsicModule, name: intrinsic.name, span: [0, 0] },
        construct: false, typeParams: intrinsic.typeParams, type: intrinsic.type });
    for (const name of needed) g.work.intrinsicsListed.add(name);
  } catch (error) {
    refuseGraphAt(at, error);
  }
}

function collectIterationsAndIntrinsics(g: GraphState): void {
  const { checker, client, libraryFile } = g;
  const { rootsRequested, operationsRequested, operationAnswers } = g.services;
  const ov = graphSpecLibrary(g);
  const collections = new Map<string, string>([
    ["Set", iterateSetName], ["Map", iterateMapName],
    ["SetIterator", iterateIteratorName], ["MapIterator", iterateIteratorName],
    ["ArrayIterator", iterateIteratorName],
    ["RegExpStringIterator", iterateRegExpStringName], ["Segments", iterateSegmentsName],
  ]);
  const iterationKind = (part: Type): string => {
    if (checker.isArrayType(part) || checker.isTupleType(part)) return "array";
    if (part.flags & TypeFlags.StringLike) return iterateStringName;
    const symbol = part.getSymbol();
    const named = symbol ? collections.get(symbol.name) : undefined;
    const isLib = !!symbol?.declarations.length &&
      symbol.declarations.every(d => libraryFile(d.resolve()?.getSourceFile() ?? client));
    if (named && isLib) return named;
    if (isLib && (symbol?.name === "RegExpExecArray" || symbol?.name === "RegExpMatchArray")) return "array";
    if (nodeListType(part)) return "array";
    if (part.flags & TypeFlags.Object) {
      const method = checker.getPropertiesOfType(part).find(p => p.name.startsWith("__@iterator@"));
      if (method) {
        const methodType = checker.getTypeOfSymbol(method);
        const iterators = methodType ? checker.getSignaturesOfType(methodType, SignatureKind.Call)
          .map(s => checker.getReturnTypeOfSignature(s)) : [];
        const returns = iterators.flatMap(t => !t ? [undefined]
          : (isUnionType(t) ? t.getTypes() : [t]).map(i => checker.getPropertyOfType(i, "return")));
        const closable = returns.length > 0 && returns.every(r => !!r);
        let bound = closable;
        if (bound) {
          for (const r of returns) {
            if (!r || r.declarations.length === 0) { bound = false; break; }
            for (const d of r.declarations) {
              const node = d.resolve();
              if (!node || !((ts.isMethodSignatureDeclaration(node) && !node.postfixToken) ||
                  (ts.isMethodDeclaration(node) && !node.postfixToken))) {
                bound = false;
                break;
              }
            }
            if (!bound) break;
          }
        }
        for (const declaration of method.declarations) {
          const node = declaration.resolve();
          const name = node && nameOf(node);
          if (name && ts.isComputedPropertyName(name) && (ts.isIdentifier(name.expression) ||
              ts.isPropertyAccessExpression(name.expression))) {
            g.work.iteratorSymbol = graphSymbolOf(g, name.expression);
            break;
          }
        }
        return !closable ? "client-unclosable" : bound ? "client-method" : "client";
      }
    }
    return "other";
  };
  const listedIterations = new Set<string>();
  const iterated = [...(operationsRequested.iterables ?? []).map(span => ({ span, spread: false })),
    ...(operationsRequested.spreads ?? []).map(span => ({ span, spread: true }))];
  for (const { span, spread } of iterated) {
    const iterable = expressionAt(client, span);
    if (!iterable) throw declarationError(span, "TypeScript iterable missing");
    const literalArray = (e: Node): boolean => ts.isArrayLiteralExpression(e) ||
      ((ts.isParenthesizedExpression(e) || ts.isAsExpression(e) || ts.isSatisfiesExpression(e)) && literalArray(e.expression));
    const kindsOf = (e: Node, excluded: number = 0): string[] => {
      if (ts.isParenthesizedExpression(e)) return kindsOf(e.expression, excluded);
      if (ts.isConditionalExpression(e)) return [...new Set([...kindsOf(e.whenTrue, excluded), ...kindsOf(e.whenFalse, excluded)])];
      if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken)
        return [...new Set([...kindsOf(e.left, excluded | TypeFlags.Null | TypeFlags.Undefined), ...kindsOf(e.right, excluded)])];
      if (literalArray(e)) return ["array"];
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression)) {
        const declaration = checker.getResolvedSignature(e)?.declaration?.resolve();
        const owner = declaration?.parent;
        const receiver = checker.getTypeAtLocation(e.expression.expression);
        const view = receiver && !isUnionType(receiver) ? receiver.getSymbol()?.name : undefined;
        if (owner && ts.isInterfaceDeclaration(owner) && libraryFile(owner.getSourceFile()) &&
            view === owner.name.text &&
            (owner.name.text === "ReadonlySet" || owner.name.text === "ReadonlyMap") && declaration &&
            ts.isMethodSignatureDeclaration(declaration) && ts.isIdentifier(declaration.name) &&
            ["keys", "values", "entries"].includes(declaration.name.text)) {
          g.work.iteratorSymbol ??= ov.wellKnownSymbol("iterator");
          return ["client"];
        }
      }
      const type = checker.getTypeAtLocation(e);
      const parts = type && isUnionType(type) ? type.getTypes() : type ? [type] : [];
      const found = new Set<string>();
      for (const t of parts) if (!(t.flags & excluded)) found.add(iterationKind(t));
      return [...found];
    };
    let kinds: string[];
    try {
      kinds = kindsOf(iterable);
    } catch (error) {
      refuseGraphAt(span, error);
    }
    const [kind] = kinds;
    const hostKinds = [...new Set(kinds.map(k => k === "array" ? iterateName : k))].sort();
    const union = !spread && hostKinds.length > 1 && hostKinds.every(k => unionIterationParts.includes(k))
      ? unionIterationName(hostKinds) : undefined;
    const picked = kinds.length === 1 && kind ? kind : kinds.includes("client-unclosable") ? "client-unclosable"
      : kinds.includes("client") ? "client" : kinds.includes("client-method") ? "client-method" : union ?? "other";
    if (picked === "array" || picked === "other") continue;
    const isProgram = picked.startsWith("client");
    if (isProgram) {
      g.work.arrayDemand.keys.add("[Symbol.iterator]");
      const patternRest = !spread && iterable.parent && ts.isVariableDeclaration(iterable.parent) &&
        iterable.parent.initializer === iterable && ts.isArrayBindingPattern(iterable.parent.name) &&
        iterable.parent.name.elements.some(e => ts.isBindingElement(e) && !!e.dotDotDotToken);
      if (spread || patternRest) g.work.arrayDemand.keys.add("push");
    }
    const listed = spread && !isProgram ? spreadName(picked) : picked;
    if (!isProgram && !listedIterations.has(listed)) {
      listedIterations.add(listed);
      try {
        if (listed.split("|").some(k => k === iterateSegmentsName || k === spreadName(iterateSegmentsName)))
          graphDefineSpec(g, typeDefinitions.segments);
        const intrinsic = iterationIntrinsic(listed, (k, args) => graphCollectionView(g, emptyDeclarationReading, k, args),
          element => { graphNativeMatches(g); return nativeIterator(element); }, element => graphCollectionIterator(g, emptyDeclarationReading, element));
        g.outputs.values.push({ binding: { local: intrinsic.name, imported: intrinsic.name,
          specifier: intrinsicModule, span },
          declaration: { module: intrinsicModule, name: intrinsic.name, span: [0, 0] },
          construct: false, typeParams: intrinsic.typeParams, type: intrinsic.type });
      } catch (error) {
        refuseGraphAt(span, error);
      }
    }
    operationAnswers.iterable?.(span, listed, isProgram ? g.work.iteratorSymbol : null);
  }
  const listedRests = new Set<number>();
  for (const { span, index } of operationsRequested.restTargets ?? []) {
    const target = expressionAt(client, span);
    if (!target) throw declarationError(span, "TypeScript rest source missing");
    const type = checker.getTypeAtLocation(target);
    const tuple = type && !isUnionType(type) && checker.isTupleType(type) && isTypeReference(type)
      ? type.getTarget() : undefined;
    let fixed = !!tuple && isTupleType(tuple);
    if (fixed && tuple && isTupleType(tuple)) {
      for (const f of tuple.elementFlags ?? []) {
        if (f !== ElementFlags.Required) { fixed = false; break; }
      }
    }
    if (fixed) continue;
    if (!listedRests.has(index)) {
      listedRests.add(index);
      const intrinsic = restFromIntrinsic(index);
      const typeParams: SourceTypeParameter<TypeTerm>[] = [];
      for (const p of intrinsic.typeParams) typeParams.push({ name: p.name, bound: p.bound, resolution: p.resolution });
      g.outputs.values.push({ binding: { local: intrinsic.name, imported: intrinsic.name, specifier: intrinsicModule, span },
        declaration: { module: intrinsicModule, name: intrinsic.name, span: [0, 0] },
        construct: false, typeParams, type: intrinsic.type });
    }
    operationAnswers.restSlice?.(span);
  }
  if (rootsRequested.intrinsics) graphListIntrinsics(g, rootsRequested.intrinsics.span, rootsRequested.intrinsics.names);
  for (const span of g.work.assertionSpans) graphListIntrinsics(g, span, [assertionFailureName]);
  for (const { span, name } of g.work.serializedReads) graphListIntrinsics(g, span, [name]);
  if (g.work.resolutionContextAt) graphListStable(g, g.work.resolutionContextAt);
  for (const span of operationsRequested.inKeys ?? []) {
    const key = expressionAt(client, span);
    if (!key) throw declarationError(span, "TypeScript `in` key missing");
    const type = checker.getTypeAtLocation(key);
    const parts = type && isUnionType(type) ? type.getTypes() : type ? [type] : [];
    if (parts.length && parts.every(t => !!(t.flags & TypeFlags.StringLiteral))) continue;
    graphListIntrinsics(g, span, [hasPropertyName]);
    operationAnswers.hostIn?.(span);
  }
}

function collectByteAndContextOps(g: GraphState): void {
  const { checker, client, libraryFile } = g;
  const { operationsRequested, operationAnswers } = g.services;
  const bytesOnly = (parts: readonly Type[]): boolean => parts.length > 0 && parts.every(t =>
    graphStatedType(g, (t.getSymbol()?.declarations ?? []).map(d => d.resolve()))?.view === "bytes");
  const viewRead = (span: Span, name: string): void => {
    graphListIntrinsics(g, span, [name]);
    for (const d of viewDefinitions) graphDefineSpec(g, d);
    operationAnswers.byteRead?.(span, name);
  };
  for (const span of operationsRequested.elementReads ?? []) {
    const read = expressionAt(client, span);
    if (!read || !ts.isElementAccessExpression(read)) throw declarationError(span, "TypeScript element read missing");
    const object = checker.getTypeAtLocation(read.expression);
    const key = checker.getTypeAtLocation(read.argumentExpression);
    const present = (t: Type): boolean =>
      !(read.flags & ts.NodeFlags.OptionalChain) || !(t.flags & (TypeFlags.Null | TypeFlags.Undefined));
    const objects = (object && isUnionType(object) ? object.getTypes() : object ? [object] : []).filter(present);
    const keys = key && isUnionType(key) ? key.getTypes() : key ? [key] : [];
    let argument: Node = read.argumentExpression;
    while (ts.isParenthesizedExpression(argument)) argument = argument.expression;
    if (ts.isCallExpression(argument) && !argument.arguments.length && !argument.typeArguments?.length &&
        !argument.questionDotToken && ts.isPropertyAccessExpression(argument.expression) &&
        !argument.expression.questionDotToken && ts.isIdentifier(argument.expression.name) &&
        argument.expression.name.text === "toString") {
      const declaration = checker.getResolvedSignature(argument)?.declaration?.resolve();
      const owner = declaration?.parent;
      const receiver = checker.getTypeAtLocation(argument.expression.expression);
      const receivers = receiver && isUnionType(receiver) ? receiver.getTypes() : receiver ? [receiver] : [];
      if (owner && ts.isInterfaceDeclaration(owner) && libraryFile(owner.getSourceFile()) &&
          owner.name.text === "Number" && receivers.length &&
          receivers.every(t => !!(t.flags & (TypeFlags.Number | TypeFlags.NumberLiteral))))
        operationAnswers.numberKey?.(span);
    }
    if (bytesOnly(objects) && keys.length && keys.every(t => !!(t.flags & (TypeFlags.Number | TypeFlags.NumberLiteral)))) {
      viewRead(span, byteAtName);
      continue;
    }
    let parent: Node = read.parent;
    while (ts.isParenthesizedExpression(parent)) parent = parent.parent;
    const computed = keys.length && keys.every(t => !!(t.flags & TypeFlags.Number)) &&
      objects.every(t => checker.isArrayType(t) || checker.isTupleType(t) || nodeListType(t));
    const lit = keys.length && keys.every(t => !!(t.flags & TypeFlags.NumberLiteral)) &&
      objects.every(t => checker.isArrayType(t)) && ts.isNonNullExpression(parent);
    if (objects.length && (computed || lit)) {
      graphListIntrinsics(g, span, [elementAtName]);
      operationAnswers.hostElement?.(span);
    }
  }
  for (const span of operationsRequested.elementWrites ?? []) {
    const write = expressionAt(client, span);
    if (!write || !ts.isElementAccessExpression(write)) throw declarationError(span, "TypeScript element write missing");
    const object = checker.getTypeAtLocation(write.expression);
    const key = checker.getTypeAtLocation(write.argumentExpression);
    const keys = key && isUnionType(key) ? key.getTypes() : key ? [key] : [];
    if (bytesOnly(object && isUnionType(object) ? object.getTypes() : object ? [object] : []) && keys.length &&
        keys.every(t => !!(t.flags & (TypeFlags.Number | TypeFlags.NumberLiteral))))
      viewRead(span, byteSetName);
  }
  const contextOnly = (access: ts.PropertyAccessExpression | ts.ElementAccessExpression, definitions: TypeDefinition[] = [typeDefinitions.canvasContext]): boolean => {
    const object = checker.getTypeAtLocation(access.expression);
    const parts = object && isUnionType(object) ? object.getTypes() : object ? [object] : [];
    const context = (t: Type): boolean =>
      definitions.some(d => graphStatedType(g, (t.getSymbol()?.declarations ?? []).map(decl => decl.resolve()))?.definition === d);
    return parts.length > 0 && parts.every(t => context(t) || (isIntersectionType(t) && t.getTypes().some(context)));
  };
  const hostMember = (span: Span, intrinsic: string, definition: TypeDefinition = typeDefinitions.canvasContext): void => {
    graphListIntrinsics(g, span, [intrinsic]);
    graphDefineSpec(g, definition);
    operationAnswers.hostMember?.(span, intrinsic);
  };
  for (const span of operationsRequested.memberWrites ?? []) {
    const write = expressionAt(client, span);
    const target = write ? namedAccess(write) : null;
    if (!write || !target ||
        !(ts.isPropertyAccessExpression(write) || ts.isElementAccessExpression(write)))
      throw declarationError(span, "TypeScript member write missing");
    const setter = canvasSetters.find(s => s.member === target.key);
    if (setter && contextOnly(write)) hostMember(span, setter.intrinsic);
    const dom = domSetters.find(s => s.member === target.key);
    const receivers = dom?.member === "cssText" ? [typeDefinitions.computedStyle] : [typeDefinitions.element, typeDefinitions.htmlElement];
    if (dom && contextOnly(write, receivers))
      hostMember(span, dom.intrinsic, dom.member === "cssText" ? typeDefinitions.inlineStyle : typeDefinitions.element);
  }
  for (const span of operationsRequested.memberReads ?? []) {
    const read = expressionAt(client, span);
    const target = read ? namedAccess(read) : null;
    if (!read || !target ||
        !(ts.isPropertyAccessExpression(read) || ts.isElementAccessExpression(read)))
      throw declarationError(span, "TypeScript member read missing");
    const getter = canvasGetters.find(gd => gd.member === target.key);
    if (getter && contextOnly(read)) hostMember(span, getter.intrinsic);
  }
  for (const span of operationsRequested.lengthReads ?? []) {
    const read = expressionAt(client, span);
    if (!read || !ts.isPropertyAccessExpression(read)) throw declarationError(span, "TypeScript length read missing");
    const object = checker.getTypeAtLocation(read.expression);
    if (bytesOnly(object && isUnionType(object) ? object.getTypes() : object ? [object] : [])) viewRead(span, byteLengthName);
  }
  for (const span of operationsRequested.subarrayCalls ?? []) {
    const call = expressionAt(client, span);
    if (!call || !ts.isCallExpression(call) || !ts.isPropertyAccessExpression(call.expression))
      throw declarationError(span, "TypeScript subarray call missing");
    const object = checker.getTypeAtLocation(call.expression.expression);
    if (bytesOnly(object && isUnionType(object) ? object.getTypes() : object ? [object] : [])) {
      graphDefineSpec(g, bufferDefinition);
      viewRead(span, byteSubarrayName);
    }
  }
  for (const span of operationsRequested.viewMethodCalls ?? []) {
    const raw = expressionAt(client, span);
    const call = raw && ts.isExpressionStatement(raw) ? raw.expression : raw;
    if (!call || !ts.isCallExpression(call) || !ts.isPropertyAccessExpression(call.expression) ||
        !ts.isIdentifier(call.expression.name))
      throw declarationError(span, "TypeScript view method call missing");
    const object = checker.getTypeAtLocation(call.expression.expression);
    if (bytesOnly(object && isUnionType(object) ? object.getTypes() : object ? [object] : [])) {
      graphDefineSpec(g, bufferDefinition);
      const name = call.expression.name.text;
      const intrinsic = name === "fill" ? byteFillName : name === "copyWithin" ? byteCopyWithinName : byteCopyName;
      viewRead(span, intrinsic);
    }
  }
}

function collectOpenReads(g: GraphState): void {
  const { checker, client, libraryFile } = g;
  const { operationsRequested, operationAnswers } = g.services;
  const recordOf = (t: Type): string | undefined => {
    const alias = t.getAliasSymbol();
    const args = t.getAliasTypeArguments();
    const [key, value] = args;
    if (!alias || alias.name !== "Record" || args.length !== 2 || !key || !value || !(value.flags & TypeFlags.Unknown) ||
        !isStringLiteralType(key) ||
        !alias.declarations.every(d => { const node = d.resolve(); return !!node && libraryFile(node.getSourceFile()); }))
      return undefined;
    return key.value;
  };
  const unparenthesizedNode = (e: Node): Node => ts.isParenthesizedExpression(e) ? unparenthesizedNode(e.expression) : e;
  const exits = (s: Node): boolean => {
    if (ts.isReturnStatement(s) || ts.isThrowStatement(s) || ts.isContinueStatement(s) || ts.isBreakStatement(s)) return true;
    const last = ts.isBlock(s) ? s.statements[s.statements.length - 1] : undefined;
    return !!last && exits(last);
  };
  const functionBody = (n: Node): boolean => ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n) ||
    ts.isArrowFunction(n) || ts.isMethodDeclaration(n) || ts.isConstructorDeclaration(n) ||
    ts.isGetAccessorDeclaration(n) || ts.isSetAccessorDeclaration(n);
  const guardedBy = (receiver: Node, key: string): Type | undefined => {
    if (!ts.isIdentifier(receiver)) return undefined;
    const symbol = checker.getSymbolAtLocation(receiver);
    if (!symbol) return undefined;
    let found: Type | undefined;
    const tested = (operand: Node): boolean => {
      const o = unparenthesizedNode(operand);
      if (!ts.isIdentifier(o) || checker.getSymbolAtLocation(o)?.id !== symbol.id) return false;
      const type = checker.getTypeAtLocation(o);
      const states = (arm: Type): boolean => !!checker.getPropertyOfType(arm, key) ||
        checker.getIndexInfosOfType(arm).some(info => !!(info.keyType.flags & TypeFlags.String));
      if (!type || !(isUnionType(type) ? type.getTypes() : [type]).some(arm => !states(arm)))
        return false;
      found = type;
      return true;
    };
    const finds = (test: Node, truth: boolean): boolean => {
      const e = unparenthesizedNode(test);
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return finds(e.operand, !truth);
      if (!ts.isBinaryExpression(e)) return false;
      const op = e.operatorToken.kind;
      if (op === ts.SyntaxKind.InKeyword) {
        const k = unparenthesizedNode(e.left);
        return truth && ts.isStringLiteral(k) && k.text === key && tested(e.right);
      }
      if (op === ts.SyntaxKind.AmpersandAmpersandToken) return truth && (finds(e.left, true) || finds(e.right, true));
      if (op === ts.SyntaxKind.BarBarToken) return !truth && (finds(e.left, false) || finds(e.right, false));
      return false;
    };
    let at: Node = receiver;
    for (let up: Node | undefined = at.parent; up && !functionBody(up); at = up, up = up.parent) {
      if (ts.isBinaryExpression(up) && up.right === at &&
          (up.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken && finds(up.left, true) ||
           up.operatorToken.kind === ts.SyntaxKind.BarBarToken && finds(up.left, false))) return found;
      if (ts.isConditionalExpression(up) &&
          (up.whenTrue === at && finds(up.condition, true) || up.whenFalse === at && finds(up.condition, false))) return found;
      if (ts.isIfStatement(up) &&
          (up.thenStatement === at && finds(up.expression, true) || up.elseStatement === at && finds(up.expression, false))) return found;
      if (ts.isBlock(up) || ts.isSourceFile(up)) {
        const statements: readonly Node[] = up.statements;
        const before = statements.slice(0, Math.max(statements.indexOf(at), 0));
        if (before.some(s => ts.isIfStatement(s) && !s.elseStatement && exits(s.thenStatement) && finds(s.expression, false)))
          return found;
      }
    }
    return undefined;
  };
  const hostDeclared = (type: Type, seen: Set<Node>): boolean => {
    const declarations = (type.getSymbol()?.declarations ?? []).map(d => d.resolve());
    return !!(type.flags & TypeFlags.Object) && declarations.length > 0 && declarations.every(node => {
      if (!node || !isHostFile(node.getSourceFile().fileName)) return false;
      if (seen.has(node)) return true;
      seen.add(node);
      const clauses = ts.isInterfaceDeclaration(node) || ts.isClassDeclaration(node) ? node.heritageClauses ?? [] : [];
      return clauses.every(clause => clause.types.every(base => {
        const t = checker.getTypeAtLocation(base);
        return !!t && hostDeclared(t, seen);
      }));
    });
  };
  const auditedReceiver = (type: Type, key: string): boolean =>
    (isUnionType(type) ? type.getTypes() : [type]).every(arm => {
      const parts = (isIntersectionType(arm) ? arm.getTypes() : [arm]).filter(part => recordOf(part) === undefined);
      return parts.length > 0 && (parts.some(part => !!(part.flags & TypeFlags.Object) && !!checker.getPropertyOfType(part, key)) ||
        parts.every(part => hostDeclared(part, new Set())));
    });
  for (const span of operationsRequested.openReads ?? []) {
    const read = expressionAt(client, span);
    if (!read || !ts.isPropertyAccessExpression(read) || !ts.isIdentifier(read.name))
      throw declarationError(span, "TypeScript member read missing");
    const object = checker.getTypeAtLocation(read.expression);
    const arms = !object ? [] : isUnionType(object) ? object.getTypes() : [object];
    const partsOf = (arm: Type): readonly Type[] => isIntersectionType(arm) ? arm.getTypes() : [arm];
    const objectType = (t: Type): boolean => !!(t.flags & (TypeFlags.NonPrimitive | TypeFlags.Object));
    const recordRead = arms.length > 0 &&
      arms.every(arm => partsOf(arm).some(objectType) && partsOf(arm).every(t => objectType(t) || recordOf(t) !== undefined)) &&
      arms.some(arm => partsOf(arm).some(t => recordOf(t) === read.name.text));
    const key = read.name.text;
    const guard = recordRead ? undefined : guardedBy(read.expression, key);
    if (!auditedOpenReadKeys.has(key) && !receiverOpenReadKeys.has(key) || !recordRead && !guard) continue;
    if (receiverOpenReadKeys.has(key) && !(object && auditedReceiver(object, key) && (!guard || auditedReceiver(guard, key)))) continue;
    const intrinsic = openReadIntrinsic(read.name.text);
    if (!g.work.intrinsicsListed.has(intrinsic.name)) {
      g.outputs.values.push({ binding: { local: intrinsic.name, imported: intrinsic.name, specifier: intrinsicModule, span },
        declaration: { module: intrinsicModule, name: intrinsic.name, span: [0, 0] },
        construct: false, typeParams: intrinsic.typeParams, type: intrinsic.type });
      g.work.intrinsicsListed.add(intrinsic.name);
    }
    operationAnswers.openRead?.(span, intrinsic.name);
  }
}

function collectRegexpAndLibraryOps(g: GraphState): void {
  const { checker, client, libraryFile } = g;
  const { operationsRequested, operationAnswers } = g.services;
  for (const span of operationsRequested.regexps ?? []) {
    const lit = expressionAt(client, span);
    if (!lit || lit.kind !== ts.SyntaxKind.RegularExpressionLiteral)
      throw declarationError(span, "TypeScript regular expression literal missing");
    const { pattern, flags } = literalParts(lit.getText(client));
    const shape = regexpShape(pattern, flags);
    let at: Node = lit;
    while (at.parent && ts.isParenthesizedExpression(at.parent)) at = at.parent;
    const call = at.parent;
    let callback = false;
    if (call && ts.isCallExpression(call) && call.arguments[0] === at &&
        ts.isPropertyAccessExpression(call.expression) && !call.questionDotToken && !call.expression.questionDotToken &&
        (call.expression.name.text === "replace" || call.expression.name.text === "replaceAll")) {
      const receiver = checker.getTypeAtLocation(call.expression.expression);
      const parts = !receiver ? [] : isUnionType(receiver) ? receiver.getTypes() : [receiver];
      callback = parts.length > 0 && parts.every(t => !!(t.flags & TypeFlags.StringLike));
    }
    const name = regexpIntrinsicName(shape, callback);
    if (!g.work.intrinsicsListed.has(name)) {
      try {
        g.outputs.values.push({ binding: { local: name, imported: name, specifier: intrinsicModule, span },
          declaration: { module: intrinsicModule, name, span: [0, 0] }, construct: false, typeParams: [],
          type: { k: "function", effect: footprintEffect(emptyFootprint, { freshObject: true, preservesPublic: true, preservesPublicHeap: true }), receiver: null, params: [], rest: null,
            result: nativeRegExp(shape, graphNativeMatches(g), callback), span: [0, 0] } });
      } catch (error) {
        refuseGraphAt(span, error);
      }
      g.work.intrinsicsListed.add(name);
    }
    operationAnswers.regexp?.(span, name);
  }
  for (const span of operationsRequested.dispatchCalls ?? []) {
    const call = expressionAt(client, span);
    if (!call || !ts.isCallExpression(call) || !ts.isPropertyAccessExpression(call.expression))
      throw declarationError(span, "TypeScript string method call missing");
    const method = call.expression.name.text;
    const [argument] = call.arguments;
    if (!isDispatchMethod(method) || !argument) continue;
    const partsOf = (type: Type | undefined): readonly Type[] => type && isUnionType(type) ? type.getTypes() : type ? [type] : [];
    const receivers = partsOf(checker.getTypeAtLocation(call.expression.expression));
    const objects = partsOf(checker.getTypeAtLocation(argument));
    if (!receivers.length || !receivers.every(t => !!(t.flags & TypeFlags.StringLike)) ||
        !objects.length || !objects.every(t => !!(t.flags & (TypeFlags.Object | TypeFlags.NonPrimitive | TypeFlags.Intersection))))
      continue;
    const name = dispatchName(method);
    if (!g.work.intrinsicsListed.has(name)) {
      try {
        const intrinsic = dispatchIntrinsic(method, graphRegexpKeys(g, emptyDeclarationReading));
        const typeParams: SourceTypeParameter<TypeTerm>[] = [];
        for (const p of intrinsic.typeParams) typeParams.push({ name: p.name, bound: p.bound, resolution: p.resolution });
        g.outputs.values.push({ binding: { local: name, imported: name, specifier: intrinsicModule, span },
          declaration: { module: intrinsicModule, name, span: [0, 0] }, construct: false,
          typeParams, type: intrinsic.type });
      } catch (error) {
        refuseGraphAt(span, error);
      }
      g.work.intrinsicsListed.add(name);
    }
    operationAnswers.dispatch?.(span, name);
  }
  for (const span of operationsRequested.libraryNames ?? []) {
    const name = identifierAt(client, span);
    if (!name) continue;
    const access = name.parent;
    const object = access && ts.isPropertyAccessExpression(access) && access.name === name
      ? checker.getTypeAtLocation(access.expression) : undefined;
    const symbol = access && ts.isPropertyAccessExpression(access) && access.name === name
      ? object && checker.getPropertyOfType(object, name.text) : checker.getSymbolAtLocation(name);
    if (!symbol || symbol.flags & SymbolFlags.Alias || !symbol.declarations.length) continue;
    if (symbol.declarations.every(d => {
      const node = d.resolve();
      return !!node && libraryFile(node.getSourceFile());
    })) operationAnswers.libraryName?.(span);
  }
  for (const span of operationsRequested.libraryValues ?? []) {
    const name = identifierAt(client, span);
    const symbol = name && checker.getSymbolAtLocation(name);
    if (!symbol || symbol.flags & SymbolFlags.Alias || !symbol.declarations.length) continue;
    const declValues = symbol.declarations.map(d => d.resolve())
      .filter(node => !node || !(ts.isInterfaceDeclaration(node) || isTypeAlias(node)));
    if (declValues.length && declValues.every(node => {
      if (!node || !libraryFile(node.getSourceFile())) return false;
      if (ts.isFunctionDeclaration(node)) return true;
      const list = node.parent;
      return ts.isVariableDeclaration(node) && !!list && ts.isVariableDeclarationList(list) &&
        !(list.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const));
    })) operationAnswers.libraryValue?.(span);
  }
  for (const span of operationsRequested.receiverTargets ?? []) {
    const name = identifierAt(client, span);
    const symbol = name && checker.getSymbolAtLocation(name);
    if (symbol && symbol.flags & SymbolFlags.Method) operationAnswers.methodTarget?.(span);
  }
}
function collectGlobalValues(g: GraphState): void {
  const { checker, client, idOf, libraryFile } = g;
  const { rootsRequested, operationAnswers } = g.services;
  const groups = new Map<number, Identifier[]>();
  for (const span of rootsRequested.globalValues ?? []) {
    const identifier = identifierAt(client, span);
    if (!identifier) throw declarationError(span, "TypeScript global value reference missing");
    const symbol = checker.getSymbolAtLocation(identifier);
    if (!symbol || symbol.flags & SymbolFlags.Alias || checker.isUnknownSymbol(symbol) ||
        checker.isUndefinedSymbol(symbol) || !symbol.declarations.length) continue;
    const nodes = symbol.declarations.map(d => d.resolve());
    if (nodes.some(n => !n || n.getSourceFile().fileName === client.fileName)) continue;
    const group = groups.get(symbol.id);
    if (group) group.push(identifier);
    else groups.set(symbol.id, [identifier]);
  }
  for (const uses of groups.values()) {
    const [first] = uses;
    if (!first) continue;
    const at: Span = [first.getStart(client), first.end];
    try {
      const usedEntries: { entry: GlobalEntry; declFile: string }[] = [];
      const selection = selectGlobal(checker, uses, {
        lookup: (id, w) => graphLookup(g, id, w),
        identityOf: idOf,
        libraryFile,
        clean: (n, w) => graphClean(g, n, w),
        valueScope: (node, what) => graphValueScope(g, emptyDeclarationReading, node, what),
        partners: g.cache.partners,
        spec: g.contracts.globals,
        onEntry: (entry, declFile) => {
          if (!g.contracts.userEntries.has(entry) || entry.meta === undefined) return;
          usedEntries.push({ entry, declFile });
        },
        test: (span, test) => operationAnswers.globalTest?.(span, test),
        intrinsic: (span, name) => {
          graphListIntrinsics(g, span, [name]);
          operationAnswers.globalIntrinsic?.(span, name);
        },
        construct: span => operationAnswers.globalConstruct?.(span),
        receiverApply: span => operationAnswers.globalReceiverApply?.(span),
        rawTemplate: span => operationAnswers.globalRawTemplate?.(span),
        library: (name, args) => graphLibraryReference(g, emptyDeclarationReading, name, args),
        view: (kind, args) => graphCollectionView(g, emptyDeclarationReading, kind, args),
        iterator: element => graphCollectionIterator(g, emptyDeclarationReading, element),
        define: def => graphDefineSpec(g, def),
      });
      const declId: DeclarationIdentity | null =
        selection?.construct !== undefined ? selection.construct.declaration
        : selection?.constant !== undefined ? selection.constant.declaration
        : selection?.definition !== undefined ? selection.definition.declaration
        : null;
      for (const { entry, declFile } of usedEntries) {
        if (entry.meta === undefined) continue;
        const pkgPin: CheckedPackagePin | null = entry.meta.packagePin !== undefined
          ? verifyPackagePin(declFile, entry.meta.packagePin, entry.meta)
          : null;
        const target = entry.member !== undefined && declId !== null
          ? { declModule: declId.module, declName: declId.name, memberKey: entry.member }
          : {
              specifier: globalSpecifier,
              imported: first.text,
              local: first.text,
              ...(declId !== null ? { declModule: declId.module, declName: declId.name } : {}),
            };
        const prov = provenanceForEntry(
          g.contracts, entry, "global", target, [entry.signature], entry.meta, pkgPin,
        );
        if (prov !== null) g.services.observations.contractUsed?.(prov);
      }
      if (!selection) continue;
      const binding: ValueRoot["binding"] = { local: first.text, imported: first.text, specifier: globalSpecifier, span: at };
      if (selection.construct !== undefined) {
        const typeParams: SourceTypeParameter<TypeTerm>[] = [];
        for (const p of selection.construct.typeParams) typeParams.push({ name: p.name, bound: p.bound, resolution: p.resolution });
        g.outputs.values.push({ binding, construct: true, declaration: selection.construct.declaration,
          typeParams, type: selection.construct.type });
        continue;
      }
      if (selection.constant !== undefined) {
        const emptyTypeParams: SourceTypeParameter<TypeTerm>[] = [];
        const constantValue: ValueRoot = { binding, construct: false, typeParams: emptyTypeParams,
          declaration: selection.constant.declaration, type: selection.constant.type };
        g.outputs.values.push(constantValue);
        continue;
      }
      const definition = selection.definition;
      g.outputs.selections.push(definition);
      const selTypeParams: SourceTypeParameter<TypeTerm>[] = [];
      const selectedValue: ValueRoot = { binding, declaration: definition.declaration, construct: false, typeParams: selTypeParams,
        type: { k: "reference", reference: { name: first.text, span: at, arguments: [],
          target: definition.declaration }, args: [], span: at } };
      g.outputs.values.push(selectedValue);
    } catch (error) {
      refuseGraphAt(at, error);
    }
  }
  const metaUses = (rootsRequested.importMeta ?? []).map(span => {
    const node = expressionAt(client, span);
    if (!node || !ts.isMetaProperty(node)) throw declarationError(span, "TypeScript import.meta missing");
    return node;
  });
  const [firstMeta] = metaUses;
  if (firstMeta) {
    const at: Span = [firstMeta.getStart(client), firstMeta.end];
    try {
      selectImportMeta(checker, metaUses, { identityOf: idOf, libraryFile, clean: (n, w) => graphClean(g, n, w), spec: g.contracts.globals,
        intrinsic: (span, name) => {
          graphListIntrinsics(g, span, [name]);
          operationAnswers.globalIntrinsic?.(span, name);
        } });
    } catch (error) {
      refuseGraphAt(at, error);
    }
  }
}

function collectBindingAnswers(g: GraphState): void {
  const { checker, client, idOf, libraryFile, program } = g;
  const { bindingsRequested, bindingAnswers } = g.services;
  for (const span of bindingsRequested.privateNames ?? []) {
    const name = expressionAt(client, span);
    if (!name || !ts.isPrivateIdentifier(name)) throw declarationError(span, "TypeScript private name missing");
    try {
      bindingAnswers.privateName?.(span, graphPrivateNameOf(g, name));
    } catch (error) {
      refuseGraphAt(span, error);
    }
  }
  for (const span of bindingsRequested.symbolKeys ?? []) {
    const access = expressionAt(client, span);
    if (access && ts.isPropertyAccessExpression(access) && ts.isIdentifier(access.name)) {
      const membersList = targetOf(checker, access.name)?.declarations.map(d => d.resolve()) ?? [];
      const [member] = membersList;
      if (membersList.length !== 1 || !member || !ts.isPropertySignatureDeclaration(member) || !member.type ||
          !ts.isTypeOperatorNode(member.type) || member.type.operator !== ts.SyntaxKind.UniqueKeyword)
        continue;
      try {
        bindingAnswers.symbolKey?.(span, graphSymbolOf(g, access));
      } catch (error) {
        refuseGraphAt(span, error);
      }
      continue;
    }
    const identifier = identifierAt(client, span);
    if (!identifier) throw declarationError(span, "TypeScript element key missing");
    const nodes = targetOf(checker, identifier)?.declarations.map(d => d.resolve()) ?? [];
    const [node] = nodes;
    if (nodes.length !== 1 || !node || !ts.isVariableDeclaration(node) || !node.type ||
        !ts.isTypeOperatorNode(node.type) || node.type.operator !== ts.SyntaxKind.UniqueKeyword)
      continue;
    try {
      bindingAnswers.symbolKey?.(span, graphSymbolOf(g, identifier));
    } catch (error) {
      refuseGraphAt(span, error);
    }
  }
  for (const span of bindingsRequested.staticReads ?? []) {
    const name = identifierAt(client, span);
    const access = name?.parent;
    if (!name || !access || !ts.isPropertyAccessExpression(access) || !ts.isIdentifier(access.expression))
      throw declarationError(span, "TypeScript member read missing");
    const membersList = targetOf(checker, name)?.declarations.map(d => d.resolve()) ?? [];
    const owners = targetOf(checker, access.expression)?.declarations.map(d => d.resolve()) ?? [];
    const [member] = membersList, [owner] = owners;
    if (membersList.length === 1 && owners.length === 1 && member && owner &&
        ts.isClassDeclaration(owner) && owner.name && owner.parent === client && member.parent === owner &&
        (ts.isPropertyDeclaration(member) || ts.isMethodDeclaration(member)) &&
        member.modifiers?.some(m => m.kind === ts.SyntaxKind.StaticKeyword))
      bindingAnswers.staticMember?.(span, owner.name.text);
    else if (membersList.length === 1 && owners.length === 1 && member && owner &&
        ts.isClassDeclaration(owner) && member.parent !== owner && ts.isClassDeclaration(member.parent) &&
        (ts.isPropertyDeclaration(member) || ts.isMethodDeclaration(member)) &&
        member.modifiers?.some(m => m.kind === ts.SyntaxKind.StaticKeyword))
      bindingAnswers.inheritedStatic?.(span);
  }
  for (const span of bindingsRequested.classTests ?? []) {
    const name = identifierAt(client, span);
    if (!name) throw declarationError(span, "TypeScript `instanceof` operand missing");
    const owners = targetOf(checker, name)?.declarations.map(d => d.resolve()) ?? [];
    const [owner] = owners;
    if (owners.length === 1 && owner && ts.isClassDeclaration(owner) && owner.name &&
        owner.getSourceFile() === client && owner.name.text === name.text)
      bindingAnswers.classTest?.(span, owner.name.text);
  }
  const escapes = (file: SourceFile, owner: Node): boolean => {
    const named = (node: Node): boolean => ts.isIdentifier(node) &&
      (targetOf(checker, node)?.declarations.some(d => d.resolve() === owner) ?? false);
    const outer = (node: Node): Node => {
      let at = node;
      while (at.parent && ts.isParenthesizedExpression(at.parent)) at = at.parent;
      return at;
    };
    const written = (access: Node): boolean => {
      const at = outer(access);
      const up = at.parent;
      return !!up && ((ts.isBinaryExpression(up) && up.left === at &&
          up.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
          up.operatorToken.kind <= ts.SyntaxKind.LastAssignment) ||
        ((ts.isPrefixUnaryExpression(up) || ts.isPostfixUnaryExpression(up)) &&
          (up.operator === ts.SyntaxKind.PlusPlusToken || up.operator === ts.SyntaxKind.MinusMinusToken)) ||
        ts.isDeleteExpression(up) || ts.isArrayLiteralExpression(up) || ts.isSpreadElement(up) ||
        ts.isSpreadAssignment(up) || ts.isShorthandPropertyAssignment(up) ||
        (ts.isPropertyAssignment(up) && up.initializer === at) ||
        ((ts.isForOfStatement(up) || ts.isForInStatement(up)) && up.initializer === at));
    };
    const visit = (node: Node): boolean => {
      if (ts.isImportDeclaration(node) || ts.isExportSpecifier(node)) return false;
      if (ts.isHeritageClause(node))
        return node.token === ts.SyntaxKind.ExtendsKeyword && node.types.some(t => visit(t.expression));
      if (ts.isTypeNode(node)) return false;
      if (node === owner && ts.isClassDeclaration(owner))
        return node.forEachChild(c => c === owner.name ? false : visit(c)) ?? false;
      if (!named(node)) return node.forEachChild(visit) ?? false;
      const at = outer(node);
      const parent = at.parent;
      if (!parent || !(
        (ts.isNewExpression(parent) && parent.expression === at) ||
        (ts.isBinaryExpression(parent) && parent.operatorToken.kind === ts.SyntaxKind.InstanceOfKeyword &&
          parent.right === at) ||
        (ts.isExpressionWithTypeArguments(parent) && parent.expression === at) ||
        (ts.isExportAssignment(parent) && parent.expression === at) ||
        (ts.isPropertyAccessExpression(parent) && parent.expression === at &&
          parent.name.text !== "__proto__" && !written(parent))))
        return true;
      return false;
    };
    return visit(file);
  };
  const checkedClass = (owner: Node | undefined, seen: Set<Node>): boolean => {
    if (!owner || !ts.isClassDeclaration(owner) || seen.has(owner)) return false;
    seen.add(owner);
    const file = owner.getSourceFile();
    if (!file || file.isDeclarationFile || libraryFile(file) || file.fileName === client.fileName ||
        owner.parent !== file || owner.modifiers?.some(m => m.kind === ts.SyntaxKind.DeclareKeyword) ||
        /@ts-(?:ignore|expect-error|nocheck)\b/.test(file.text) || escapes(file, owner) ||
        [...program.getSyntacticDiagnostics(file.fileName), ...program.getSemanticDiagnostics(file.fileName)]
          .some(d => d.category === DiagnosticCategory.Error))
      return false;
    const base = owner.heritageClauses?.find(h => h.token === ts.SyntaxKind.ExtendsKeyword)?.types[0]?.expression;
    if (!base) return true;
    if (!ts.isIdentifier(base)) return false;
    const bases = targetOf(checker, base)?.declarations.map(d => d.resolve()) ?? [];
    if (base.text === "Error" && bases.length > 0 &&
        bases.every(d => !!d && libraryFile(d.getSourceFile() ?? client)))
      return true;
    return bases.length === 1 && checkedClass(bases[0], seen);
  };
  const importedClass = (name: Identifier): boolean => {
    const symbol = checker.getSymbolAtLocation(name);
    const binding = symbol?.declarations.length === 1 ? symbol.declarations[0]?.resolve() : undefined;
    if (!symbol || !(symbol.flags & SymbolFlags.Alias) || !binding ||
        !(ts.isImportSpecifier(binding) || ts.isImportClause(binding)))
      return false;
    const owners = targetOf(checker, name)?.declarations.map(d => d.resolve()) ?? [];
    return owners.length === 1 && checkedClass(owners[0], new Set());
  };
  for (const span of bindingsRequested.hookTests ?? []) {
    const name = identifierAt(client, span);
    if (!name) throw declarationError(span, "TypeScript `instanceof` operand missing");
    const type = checker.getTypeAtLocation(name);
    const hook = type ? checker.getPropertiesOfType(type).find(p => p.name.startsWith("__@hasInstance@")) : undefined;
    if (!hook && importedClass(name)) bindingAnswers.importedClassTest?.(span);
    const declaration = hook?.declarations[0]?.resolve();
    if (!declaration || libraryFile(declaration.getSourceFile() ?? client)) continue;
    const key = declaration ? nameOf(declaration) : undefined;
    const target = key && ts.isComputedPropertyName(key) && ts.isPropertyAccessExpression(key.expression) &&
      ts.isIdentifier(key.expression.name) ? targetOf(checker, key.expression.name) : undefined;
    if (target?.declarations.some(d => libraryFile(d.resolve()?.getSourceFile() ?? client)))
      bindingAnswers.hookTest?.(span);
  }
  for (const span of bindingsRequested.bindingReads ?? []) {
    const name = identifierAt(client, span);
    if (!name) throw declarationError(span, "TypeScript binding reference missing");
    const parent = name.parent;
    const symbol = parent && ts.isShorthandPropertyAssignment(parent) && parent.name === name
      ? checker.getShorthandAssignmentValueSymbol(parent) : checker.getSymbolAtLocation(name);
    const declarations = symbol?.declarations.map(d => d.resolve()) ?? [];
    const [declaration] = declarations;
    const declared = declaration && nameOf(declaration);
    if (declarations.length === 1 && declaration && declared && ts.isIdentifier(declared) &&
        declaration.getSourceFile().fileName === client.fileName)
      bindingAnswers.bindingRead?.(span, [declared.getStart(client), declared.end]);
  }
}

function graphContextualTerm(g: GraphState, closureBinders: ClosureBinders, typesRead: Set<number>, type: Type, span: Span): TypeTerm {
  const term = graphReadContextualTerm(g, closureBinders, typesRead, type, span,
    (nestedType, nestedSpan) => graphContextualTerm(g, closureBinders, typesRead, nestedType, nestedSpan));
  validateAnnotation(term, (_span, message) => { throw Error(message); });
  return term;
}

function graphContextualEnumMember(g: GraphState, type: Type, span: Span): TypeTerm | null {
  if (!(type.flags & TypeFlags.EnumLiteral) || isUnionType(type)) return null;
  const member = type.getSymbol()?.declarations[0]?.resolve();
  const owner = member?.parent;
  if (!member || !ts.isEnumMember(member) || !owner || !ts.isEnumDeclaration(owner))
    throw Error(`the contextual enum literal ${g.checker.typeToString(type)} names no enum member`);
  const name = owner.name.text;
  if (isHostFile(owner.getSourceFile().fileName) && !graphReadableHostEnum(g, [owner], name, null))
    throw Error(`the host enum ${name} is not one the compiler-API contract reads (compiler-api.mts), nor a family's tag enum its runtime object matches`);
  const value = graphEnumMembersOf(g, [owner], name)[owner.members.indexOf(member)]?.value;
  if (value === undefined)
    throw Error(`the enum member ${name}.${member.name.getText(owner.getSourceFile())} has no value TypeScript computes, so no literal type`);
  return literalTerm(value, span);
}

function graphContextualRecord(
  g: GraphState,
  readTerm: (type: Type, span: Span) => TypeTerm,
  type: Type,
  span: Span,
): TypeTerm | null {
  const { checker, libraryFile, exactOptional } = g;
  if (!(type.flags & TypeFlags.Object)) return null;
  const declarations = (type.getSymbol()?.declarations ?? []).map(d => d.resolve());
  if (!declarations.length || !declarations.every(d => !!d &&
      (ts.isTypeLiteralNode(d) || ts.isObjectLiteralExpression(d) || ts.isMappedTypeNode(d)))) return null;
  const text = checker.typeToString(type);
  const [only] = declarations;
  if (declarations.length === 1 && only && (ts.isTypeLiteralNode(only) || ts.isMappedTypeNode(only)) &&
      !libraryFile(only.getSourceFile())) {
    const binders = enclosingBinders(only);
    if (!binders.length || checker.getTypeFromTypeNode(only)?.id === type.id)
      return graphComputedContext(g, emptyDeclarationReading).annotation(only, only, binders);
  }
  if (checker.getSignaturesOfType(type, SignatureKind.Call).length ||
      checker.getSignaturesOfType(type, SignatureKind.Construct).length)
    throw Error(`the contextual record ${text} is callable, which an annotation states`);
  const fields: Extract<TypeTerm, { k: "object" }>["fields"] = [];
  for (const p of checker.getPropertiesOfType(type)) {
    const declaration = p.declarations[0]?.resolve();
    if (p.name.startsWith("__@") || (declaration && (ts.isMethodSignatureDeclaration(declaration) ||
        ts.isMethodDeclaration(declaration) || ts.isGetAccessorDeclaration(declaration) ||
        ts.isSetAccessorDeclaration(declaration))))
      throw Error(`the contextual record ${text} has a member ${p.name} no object contract states (a method, an accessor or a symbol key), which an annotation states`);
    const member = checker.getTypeOfSymbol(p);
    if (!member) throw Error(`TypeScript gives the member ${p.name} of ${text} no type`);
    const optional = (p.flags & SymbolFlags.Optional) !== 0;
    const own = !!declaration && !!only && ts.isTypeLiteralNode(only) && declaration.parent === only &&
      (ts.isPropertySignatureDeclaration(declaration) || ts.isPropertyDeclaration(declaration));
    const node = own && declaration && (ts.isPropertySignatureDeclaration(declaration) ||
      ts.isPropertyDeclaration(declaration)) ? declaration.type : undefined;
    const binders = declaration ? enclosingBinders(declaration) : [];
    const mentions = (n: Node): boolean => (ts.isTypeReferenceNode(n) && ts.isIdentifier(n.typeName) &&
      binders.includes(n.typeName.text)) || (n.forEachChild(c => mentions(c) || undefined) ?? false);
    const writtenType = !!node && !!declaration && !libraryFile(declaration.getSourceFile()) && !mentions(node);
    const literalMember = !!declaration && (ts.isPropertyAssignment(declaration) ||
      ts.isShorthandPropertyAssignment(declaration));
    if (optional && !writtenType &&
        !(literalMember && member.flags & TypeFlags.Undefined && !isUnionType(member)))
      throw Error(`the contextual record ${text} is an instance of an anonymous record, whose instantiation the compiler's API does not give, and its optional member ${p.name} is at a type with the \`undefined\` optionality adds, from which its written contract is not recovered; an annotation states it`);
    const memberType = writtenType && node && declaration
      ? graphComputedContext(g, emptyDeclarationReading).annotation(node, declaration, binders) : readTerm(member, span);
    const fieldType = writtenType && optional && exactOptional.exactOptional === false ? optionalTerm(memberType, span) : memberType;
    const readonly = own
      ? !!declaration && childrenOf(declaration, "modifiers").some(m => m.kind === ts.SyntaxKind.ReadonlyKeyword)
      : compatibilityMappedReadonly(p);
    fields.push({ name: p.name, optional, readonly, type: fieldType, span });
  }
  let stringIndex: Extract<TypeTerm, { k: "object" }>["stringIndex"] = null;
  let numberIndex: Extract<TypeTerm, { k: "object" }>["numberIndex"];
  let symbolIndex: Extract<TypeTerm, { k: "object" }>["symbolIndex"];
  for (const info of checker.getIndexInfosOfType(type)) {
    const index = { readonly: info.isReadonly, value: readTerm(info.valueType, span), span };
    const key = info.keyType.flags;
    if (key & TypeFlags.String) stringIndex = index;
    else if (key & TypeFlags.Number) numberIndex = index;
    else if (key & TypeFlags.ESSymbol) symbolIndex = index;
    else throw Error(`the contextual record ${text} has an index of key ${checker.typeToString(info.keyType)}, which an annotation states`);
  }
  if (!fields.length && !stringIndex && !numberIndex && !symbolIndex) return emptyObject(span);
  return { k: "object", fields, stringIndex, ...(numberIndex ? { numberIndex } : {}),
    ...(symbolIndex ? { symbolIndex } : {}), calls: [], span };
}

function graphContextualCallable(
  g: GraphState,
  readTerm: (type: Type, span: Span) => TypeTerm,
  type: Type,
  span: Span,
): TypeTerm | null {
  const { checker, libraryFile } = g;
  if (!(type.flags & TypeFlags.Object)) return null;
  const calls = checker.getSignaturesOfType(type, SignatureKind.Call);
  if (!calls.length) return null;
  const declarations = (type.getSymbol()?.declarations ?? []).map(d => d.resolve());
  const [only, ...others] = declarations;
  const text = checker.typeToString(type);
  if (only && !others.length && (ts.isFunctionTypeNode(only) || ts.isTypeLiteralNode(only)) &&
      !libraryFile(only.getSourceFile())) {
    const binders = enclosingBinders(only);
    if (!binders.length || checker.getTypeFromTypeNode(only)?.id === type.id)
      return graphComputedContext(g, emptyDeclarationReading).annotation(only, only, binders);
  }
  const refuse = (what: string): never => {
    throw Error(`TypeScript types this unannotated closure parameter from its context as ${text}, ${what}, which an annotation states`);
  };
  const [sig, ...more] = calls;
  if (!sig || more.length || checker.getSignaturesOfType(type, SignatureKind.Construct).length)
    return refuse("not one call signature");
  if (checker.getPropertiesOfType(type).length || checker.getIndexInfosOfType(type).length)
    return refuse("a callable with members");
  if (sig.getTypeParameters().length) return refuse("a generic signature");
  const self = sig.getThisParameter();
  const selfType = self && checker.getTypeOfSymbol(self);
  if (self && !selfType) return refuse("a signature whose receiver has no type");
  const receiver = selfType ? readTerm(selfType, span) : null;
  const parameters = sig.getParameters();
  const params: TypeTerm[] = [];
  let rest: TypeTerm | null = null;
  for (const [index, p] of parameters.entries()) {
    const declaration = p.declarations[0]?.resolve();
    const parameter = declaration && ts.isParameterDeclaration(declaration) && declaration.dotDotDotToken
      ? checker.getTypeOfSymbol(p) : checker.getParameterType(sig, index);
    if (p.declarations.length !== 1 || !declaration || !ts.isParameterDeclaration(declaration) || !parameter)
      return refuse("a signature with a parameter no declaration states");
    const term = readTerm(parameter, span);
    if (!declaration.dotDotDotToken) {
      params.push(term);
      continue;
    }
    const positions = index === parameters.length - 1
      ? restPositions(restTerm(graphValueScope(g, emptyDeclarationReading, declaration, text), term)) : null;
    if (!positions) return refuse("a signature with a rest that is not an array or a tuple of required positions");
    if (positions.k === "positions") params.push(...positions.positions);
    else rest = positions.element;
  }
  const returned = checker.getReturnTypeOfSignature(sig);
  if (!returned) return refuse("a signature of no result type");
  const plain: FunctionTerm = { k: "function", effect: ordinaryEffect, receiver, params, rest,
    result: readTerm(returned, span), span };
  const predicate = checker.getTypePredicateOfSignature(sig);
  if (!predicate) return plain;
  if (predicate.kind !== TypePredicateKind.Identifier && predicate.kind !== TypePredicateKind.AssertsIdentifier)
    return refuse("a promise about the receiver, a rest or no type");
  const asserts = predicate.kind === TypePredicateKind.AssertsIdentifier;
  const about = predicate.parameterIndex;
  const promised = predicate.type;
  const declared = parameters[about]?.declarations[0]?.resolve();
  if (!promised || !declared || !ts.isParameterDeclaration(declared) || declared.dotDotDotToken)
    return refuse("a promise about the receiver, a rest or no type");
  return oneTerm([plain, { ...plain, effect: promiseEffect(asserts, about),
    result: readTerm(promised, span) }], span);
}

function graphRenameFree(term: TypeTerm, names: Map<string, string>): Effects<{ values: "any"; spines: "grow" }, TypeTerm> {
  if (!names.size) return term;
  if (term.k === "binder") {
    const fresh = names.get(term.name);
    return fresh === undefined ? term : { ...term, name: fresh };
  }
  if (term.k === "scheme") {
    const inner = new Map(names);
    for (const binder of term.binders) inner.delete(binder.name);
    return mapTypeParts(term, (part: TypeTerm): Effects<{ values: "any"; spines: "grow" }, TypeTerm> => graphRenameFree(part, inner));
  }
  return mapTypeParts(term, (part: TypeTerm): Effects<{ values: "any"; spines: "grow" }, TypeTerm> => graphRenameFree(part, names));
}

function graphReadContextualTerm(
  g: GraphState,
  closureBinders: ClosureBinders,
  typesRead: Set<number>,
  type: Type,
  span: Span,
  readTerm: (type: Type, span: Span) => TypeTerm,
): TypeTerm {
  const { checker, client, idOf, libraryFile } = g;
  if (type.flags & TypeFlags.Any)
    throw Error("TypeScript types this unannotated closure parameter from its context as `any`, which states no contract");
  const member = graphContextualEnumMember(g, type, span);
  if (member) return member;
  const literals = literalUnion(type, span);
  if (literals) return literals;
  const text = () => checker.typeToString(type);
  if (typesRead.has(type.id))
    throw Error(`the contextual type ${text()} contains itself through a structure no declaration names, which an annotation states`);
  typesRead.add(type.id);
  try {
    const symbol = type.getAliasSymbol() ?? type.getSymbol();
    const nodes = (symbol?.declarations ?? []).map(d => d.resolve());
    const stated = graphStatedType(g, nodes);
    if (stated) {
      const actuals = isTypeReference(type) ? checker.getTypeArguments(type) : [];
      const expectedArgs = stated.arguments;
      if (expectedArgs && actuals.length) {
        let mismatch = actuals.length !== expectedArgs.length;
        if (!mismatch) {
          for (let i = 0; i < actuals.length; i++) {
            const a = actuals[i];
            if (!a) continue;
            if (termText(readTerm(a, span)) !== termText(expectedArgs[i] ?? { k: "atom", name: "never", span })) {
              mismatch = true;
              break;
            }
          }
        }
        if (mismatch)
          throw Error(`the contextual type ${text()} is read at the type the library-types spec states, which holds at ${stated.name}'s default arguments alone`);
      }
      graphDefineSpec(g, stated.definition);
      const id = stated.definition.declaration;
      return { k: "reference", reference: { name: id.name, span, arguments: [], target: id }, args: [], span };
    }
    const libraryInterfaces = nodes.filter((n): n is InterfaceDeclaration => !!n && ts.isInterfaceDeclaration(n));
    if (symbol && libraryInterfaces.length && !type.getAliasSymbol() &&
        nodes.every(n => !!n && (ts.isInterfaceDeclaration(n) || ts.isVariableDeclaration(n)) &&
          libraryFile(n.getSourceFile())) &&
        !libraryRegExpNames.includes(symbol.name) && symbol.name !== "Array" && symbol.name !== "ReadonlyArray") {
      const declared = graphDeclarationOf(g, libraryInterfaces, text());
      const actuals = isTypeReference(type) ? checker.getTypeArguments(type) : [];
      const args: TypeTerm[] = [];
      for (const argument of actuals) args.push(readTerm(argument, span));
      if (args.length !== graphParametersOf(g, declared).length)
        throw Error(`the contextual type ${text()} does not state every declaration argument`);
      g.work.contextualStarts.push({ node: declared, span });
      return { k: "reference", reference: { name: symbol.name, span, arguments: args.map(() => span),
        target: graphIdentityOf(g, declared) }, args, span };
    }
    const nonLibTypeNodes = nodes.filter((n): n is TypeDeclaration => !!n && isTypeDeclaration(n));
    const [typeNode] = nonLibTypeNodes;
    if (nonLibTypeNodes.length === 1 && typeNode && typeNode.name &&
        nodes.every(n => !!n && (isTypeDeclaration(n) || ts.isVariableDeclaration(n) || ts.isFunctionDeclaration(n))) &&
        !libraryFile(typeNode.getSourceFile())) {
      if (ts.isClassDeclaration(typeNode) && !isInstanceReference(type))
        throw Error(`the contextual type ${text()} is a class constructor, not an instance type`);
      const actuals = type.getAliasSymbol() ? type.getAliasTypeArguments()
        : isTypeReference(type) ? checker.getTypeArguments(type) : [];
      const positions: readonly ParameterKind[] = [...graphCapturedOf(g, typeNode).map((): ParameterKind => "meaning"), ...graphKindsOf(g, [typeNode])];
      const args: TypeTerm[] = [];
      for (let index = 0; index < actuals.length; index++) {
        const argument = actuals[index];
        if (!argument) continue;
        const kind = positions[index] ?? "meaning";
        if (kind === "meaning") args.push(readTerm(argument, span));
        else if (kind === "frame" && !isTypeParameter(argument)) throw Error(FRAME_ARGUMENT);
        else args.push({ k: "atom", name: "never", span });
      }
      if (args.length !== graphParametersOf(g, typeNode).length)
        throw Error(`the contextual type ${text()} does not state every declaration argument`);
      if (isTypeAlias(typeNode) && graphIsComputedAlias(g, typeNode)) {
        if (args.some(graphHasOpenTypeParam)) throw Error(`the contextual computed alias ${text()} needs closed type arguments`);
        graphRecordInstantiatedApplication(g, emptyDeclarationReading, typeNode, args, null, span, `${idOf(client)}#${typeNode.name.text}`);
        return graphInstantiateAt(g, emptyDeclarationReading, typeNode, args, null)(typeNode.type);
      }
      if (graphComputedMembers(g, typeNode)) {
        if (args.some(graphHasOpenTypeParam)) throw Error(`the contextual type ${text()} needs closed type arguments to read its computed members`);
        graphRecordInstantiatedApplication(g, emptyDeclarationReading, typeNode, args, null, span, `${idOf(client)}#${typeNode.name.text}`);
        return graphInstanceOf(g, typeNode, args, null, span);
      }
      const declared = graphDeclarationOf(g, nonLibTypeNodes, text());
      g.work.contextualStarts.push({ node: declared, span });
      return { k: "reference", reference: { name: typeNode.name.text, span, arguments: args.map(() => span), target: graphIdentityOf(g, typeNode) },
        args, span };
    }
    if (isUnionType(type) || isIntersectionType(type)) {
      const parts: TypeTerm[] = [];
      for (const part of type.getTypes() ?? []) parts.push(readTerm(part, span));
      const [only] = parts;
      return parts.length === 1 && only ? only : { k: isUnionType(type) ? "union" : "intersection", parts, span };
    }
    if (isTypeParameter(type)) {
      const sym = type.getSymbol();
      const name = sym?.name;
      if (sym && name && !closureBinders.has(sym.id) && [...closureBinders.values()].some(b => b.spelled === name))
        throw Error(`the contextual type ${text()} names two type parameters spelled ${name}, the closure's and another`);
      if (name) return { k: "binder", name, span };
    }
    if (checker.isArrayType(type) && isTypeReference(type)) {
      const [element] = checker.getTypeArguments(type);
      if (element) return { k: "array", presence: "readable", readonly: type.getSymbol()?.name === "ReadonlyArray",
        element: readTerm(element, span), span };
    }
    const tuple = checker.isTupleType(type) && isTypeReference(type) ? type.getTarget() : undefined;
    if (tuple && isTupleType(tuple) && isTypeReference(type)) {
      const elements = checker.getTypeArguments(type);
      const required: TypeTerm[] = [];
      let rest: TypeTerm | null = null;
      for (const [i, flag] of (tuple.elementFlags ?? []).entries()) {
        const element = elements[i];
        if (!element) throw Error(`the contextual tuple ${text()} states no type at position ${i}`);
        if (flag === ElementFlags.Required && rest === null) required.push(readTerm(element, span));
        else if (flag === ElementFlags.Rest && rest === null) rest = readTerm(element, span);
        else throw Error(`TypeScript types this unannotated closure parameter from its context as ${text()}, ` +
          "a tuple with an optional or variadic position, which an annotation states");
      }
      return { k: "tuple", presence: "dense", readonly: tuple.readonly, required, optional: [], rest, span };
    }
    const callable = graphContextualCallable(g, readTerm, type, span);
    if (callable) return callable;
    const record = graphContextualRecord(g, readTerm, type, span);
    if (record) return record;
    const libIfaces = nodes.filter((n): n is InterfaceDeclaration => !!n && ts.isInterfaceDeclaration(n));
    if (symbol && libIfaces.length && libIfaces.length === nodes.length &&
        libIfaces.every(n => libraryFile(n.getSourceFile()))) {
      const statedReg = graphLibraryRegExp(g, emptyDeclarationReading, symbol.name, libIfaces);
      if (statedReg) return statedReg;
    }
    throw Error(`TypeScript types this unannotated closure parameter from its context as ${text()}, which is ` +
      "not stated by primitives, literals, unions, intersections, arrays, tuples, type parameters and declarations by name");
  } finally {
    typesRead.delete(type.id);
  }
}
function graphExtractTypeParamProposal(
  g: GraphState,
  fnNode: ts.FunctionDeclaration | ts.MethodSignatureDeclaration,
  resolvedSig: Signature | undefined,
): Map<string, Type> {
  const { checker } = g;
  const found = new Map<string, Type>();
  if (!resolvedSig) return found;
  const paramNames = new Set((fnNode.typeParameters ?? []).map(p => p.name.text));
  const match = (pattern: TypeNode | undefined, actual: Type | undefined, depth: number): void => {
    if (!pattern || !actual || actual.isErrorType() || depth > 12) return;
    let node = pattern;
    while (ts.isParenthesizedTypeNode(node)) node = node.type;
    if (ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName) && !node.typeArguments?.length &&
        paramNames.has(node.typeName.text)) {
      if (!found.has(node.typeName.text)) found.set(node.typeName.text, actual);
      return;
    }
    if (ts.isTypeReferenceNode(node) && node.typeArguments?.length) {
      const typeArgs = actual.getAliasSymbol() ? actual.getAliasTypeArguments()
        : isTypeReference(actual) ? checker.getTypeArguments(actual) : [];
      if (typeArgs.length === node.typeArguments.length) {
        for (let i = 0; i < node.typeArguments.length; i++)
          match(node.typeArguments[i], typeArgs[i], depth + 1);
        return;
      }
    }
    if (ts.isArrayTypeNode(node) && checker.isArrayType(actual) && isTypeReference(actual)) {
      const [el] = checker.getTypeArguments(actual);
      match(node.elementType, el, depth + 1);
      return;
    }
    if (ts.isTypeOperatorNode(node) && node.operator === ts.SyntaxKind.ReadonlyKeyword) {
      match(node.type, actual, depth + 1);
      return;
    }
    if (ts.isIntersectionTypeNode(node)) {
      for (const part of node.types) match(part, actual, depth + 1);
      return;
    }
    if (ts.isTypeLiteralNode(node) && ((actual.flags & TypeFlags.Object) || isIntersectionType(actual))) {
      for (const m of node.members) {
        if (ts.isPropertySignatureDeclaration(m) && m.type && (ts.isIdentifier(m.name) || ts.isStringLiteral(m.name))) {
          const prop = checker.getPropertyOfType(actual, m.name.text);
          const propType = prop ? checker.getTypeOfSymbol(prop) : undefined;
          if (propType) {
            const stripped = m.postfixToken ? checker.getNonNullableType(propType) ?? propType : propType;
            match(m.type, stripped, depth + 1);
          }
        }
      }
      return;
    }
    if (ts.isFunctionTypeNode(node)) {
      const sigs = checker.getSignaturesOfType(actual, SignatureKind.Call);
      const [sig] = sigs;
      if (sig) {
        const declaredParams = node.parameters.filter(p => !(ts.isIdentifier(p.name) && p.name.text === "this"));
        for (let i = 0; i < declaredParams.length; i++)
          match(declaredParams[i]?.type, checker.getParameterType(sig, i), depth + 1);
        match(node.type, checker.getReturnTypeOfSignature(sig), depth + 1);
      }
      return;
    }
    if (ts.isUnionTypeNode(node) && isUnionType(actual)) {
      const nonUndefNodes = node.types.filter(t => t.kind !== ts.SyntaxKind.UndefinedKeyword && t.kind !== ts.SyntaxKind.NullKeyword);
      const nonUndefActual = checker.getNonNullableType(actual);
      if (nonUndefNodes.length === 1 && nonUndefActual) match(nonUndefNodes[0], nonUndefActual, depth + 1);
    }
  };
  const ordinary = fnNode.parameters.filter(p => !(ts.isIdentifier(p.name) && p.name.text === "this"));
  for (let i = 0; i < ordinary.length; i++) {
    const p = ordinary[i];
    if (!p?.type) continue;
    const pType = checker.getParameterType(resolvedSig, i);
    const target = pType && (p.questionToken || p.initializer) ? (checker.getNonNullableType(pType) ?? pType) : pType;
    match(p.type, target, 0);
  }
  if (fnNode.type) match(fnNode.type, checker.getReturnTypeOfSignature(resolvedSig), 0);
  return found;
}

function graphInstantiateCallSite(
  g: GraphState,
  reading: DeclarationReading,
  fnNode: ts.FunctionDeclaration | ts.MethodSignatureDeclaration,
  call: ts.CallExpression,
  what: string,
  span: Span,
): FunctionTerm[] {
  const { checker, client, idOf } = g;
  const source = fnNode.getSourceFile();
  const fnName = fnNode.name && ts.isIdentifier(fnNode.name) ? fnNode.name.text : what;
  const callSpan: Span = [call.getStart(client), call.end];
  const tps = fnNode.typeParameters ?? [];
  let args: TypeTerm[];
  const callTypeArgs = call.typeArguments;
  if (callTypeArgs?.length) {
    const callScope = graphValueScope(g, reading, call, what, enclosingBinders(call));
    const written: TypeTerm[] = [];
    for (const a of callTypeArgs) written.push(typeTerm(callScope, a, call));
    args = graphCompleteArguments(g, reading, fnNode, written, call, what);
  } else {
    const resolvedSig = checker.getResolvedSignature(call);
    if (!resolvedSig) throw Error(`TypeScript resolves no call signature for ${what}`);
    const proposed = graphExtractTypeParamProposal(g, fnNode, resolvedSig);
    args = [];
    for (const tp of tps) {
      const propType = proposed.get(tp.name.text);
      if (propType) {
        args.push(graphContextualTerm(g, new Map(), new Set(), propType, callSpan));
      } else if (tp.defaultType) {
        args.push(graphInstantiateAt(g, reading, fnNode, args, call)(tp.defaultType));
      } else {
        throw Error(`cannot extract concrete type argument for ${tp.name.text} at call to ${what}`);
      }
    }
  }
  if (args.some(graphHasOpenTypeParam))
    throw Error(`call to ${what} with computed types needs closed ground type arguments`);
  const boundInst = graphInstantiateAt(g, reading, fnNode, args, call);
  const bounds: (TypeTerm | null)[] = [];
  for (const p of tps) bounds.push(p.constraint ? boundInst(p.constraint, true) : null);
  if (bounds.some(b => b !== null)) {
    const argSpans: Span[] = [];
    for (const a of call.typeArguments ?? []) argSpans.push([a.getStart(client), a.end]);
    const paramSpans: { name: string; span: Span }[] = [];
    for (const p of tps) paramSpans.push({ name: p.name.text, span: [p.getStart(source), p.end] });
    g.work.instantiatedApplications.push({
      scope: [],
      reference: { name: fnName, span: callSpan, arguments: argSpans,
        target: { module: idOf(source), name: fnName, span } },
      parameters: paramSpans,
      args,
      bounds,
      span: callSpan,
      site: `${idOf(client)}#${fnName}`,
    });
  }
  const sigScope = graphInstantiateAtScope(g, reading, fnNode, args, call);
  return signatures(sigScope, fnNode.parameters, fnNode.type, fnNode, span, true);
}

function graphIsInTypePosition(n: Node): boolean {
  for (let at: Node | undefined = n.parent; at; at = at.parent) {
    if (ts.isTypeNode(at) || ts.isTypeAliasDeclaration(at) || ts.isInterfaceDeclaration(at)) return true;
    if (ts.isStatement(at) || ts.isExpression(at)) return false;
  }
  return false;
}

function graphIsDeclarationSite(n: Node): boolean {
  const parent = n.parent;
  if (!parent) return false;
  if (ts.isImportSpecifier(parent) || ts.isImportClause(parent) || ts.isNamespaceImport(parent) ||
      ts.isExportSpecifier(parent)) return true;
  if ("name" in parent && parent.name === n && !ts.isPropertyAccessExpression(parent)) return true;
  return false;
}

function graphFindFunctionCalls(g: GraphState, targetFn: ts.FunctionDeclaration, what: string): ts.CallExpression[] {
  const { checker, client } = g;
  const targetKey = graphNodeKey(targetFn);
  const calls: ts.CallExpression[] = [];
  const seenCalls = new Set<string>();
  const visit = (n: Node): void => {
    if (ts.isIdentifier(n) && !graphIsDeclarationSite(n) && !graphIsInTypePosition(n)) {
      const sym = checker.getSymbolAtLocation(n);
      const resolved = sym && (sym.flags & SymbolFlags.Alias) ? checker.getAliasedSymbol(sym) : sym;
      const hits = (resolved?.declarations ?? []).some(d => { const r = d.resolve(); return !!r && graphNodeKey(r) === targetKey; });
      if (hits) {
        let expr: Node = n;
        if (expr.parent && ts.isPropertyAccessExpression(expr.parent) && expr.parent.name === expr)
          expr = expr.parent;
        while (expr.parent && ts.isParenthesizedExpression(expr.parent)) expr = expr.parent;
        if (expr.parent && ts.isCallExpression(expr.parent) && expr.parent.expression === expr) {
          const cKey = graphNodeKey(expr.parent);
          if (!seenCalls.has(cKey)) {
            seenCalls.add(cKey);
            calls.push(expr.parent);
          }
        } else {
          throw Error(`${what} has computed types in its signature or bounds and can only be called directly, not used as a value`);
        }
      }
    }
    n.forEachChild(visit);
  };
  visit(client);
  return calls;
}

function graphInstantiateComputedMethod(g: GraphState, ownerId: DeclarationIdentity, member: ts.MethodSignatureDeclaration, memberSpan: Span): TypeTerm | null {
  if (!graphIsComputedGenericFunction(g, member)) return null;
  g.work.computedMethodOwners.add(definitionKey(ownerId));
  const targetKey = graphNodeKey(member);
  const calls: ts.CallExpression[] = [];
  const visit = (n: Node): void => {
    if (ts.isCallExpression(n)) {
      const decl = g.checker.getResolvedSignature(n)?.declaration?.resolve();
      if (decl && graphNodeKey(decl) === targetKey) calls.push(n);
    }
    n.forEachChild(visit);
  };
  visit(g.client);
  if (!calls.length) return { k: "callable", span: memberSpan };
  const allForms: FunctionTerm[] = [];
  const seen = new Set<string>();
  const what = `${ownerId.name}.${member.name.getText(member.getSourceFile())}`;
  for (const call of calls) {
    const forms = graphInstantiateCallSite(g, emptyDeclarationReading, member, call, what, memberSpan);
    for (const f of forms) {
      const bound: FunctionTerm = { ...f, receiver: { k: "self", span: memberSpan } };
      const key = termText(bound);
      if (!seen.has(key)) { seen.add(key); allForms.push(bound); }
    }
  }
  return oneTerm(allForms, memberSpan);
}

function graphQueueTermAnswer(g: GraphState, span: Span, terms: TypeTerm[], deliver: (settled: TypeTerm[]) => void, refuse: (msg: string) => void): void {
  g.work.pendingTermAnswers.push({ span, terms, failed: false, deliver, refuse });
}

function collectPendingComputedAndContextual(g: GraphState): void {
  const { checker, client } = g;
  const { typesRequested, typeAnswers } = g.services;
  for (const pending of g.work.pendingComputedValues) {
    try {
      const calls = graphFindFunctionCalls(g, pending.node, pending.what);
      let type: TypeTerm;
      if (!calls.length) {
        type = { k: "callable", span: pending.span };
      } else {
        const allForms: FunctionTerm[] = [];
        const seen = new Set<string>();
        for (const call of calls) {
          const forms = graphInstantiateCallSite(g, pending.reading, pending.node, call, pending.what, pending.span);
          for (const f of forms) {
            const key = termText(f);
            if (!seen.has(key)) { seen.add(key); allForms.push(f); }
          }
        }
        type = oneTerm(allForms, pending.span);
      }
      const idx = pending.index;
      for (let i = 0; i < g.outputs.values.length; i++) {
        if (i === idx) {
          const existing = g.outputs.values[i];
          if (existing) g.outputs.values[i] = { binding: existing.binding, declaration: existing.declaration, construct: existing.construct, typeParams: [], type };
          break;
        }
      }
      if (pending.external) g.outputs.externalTypes.push({ what: pending.what, type });
    } catch (error) {
      refuseGraphAt(pending.span, error);
    }
  }
  const parameterAt = (span: Span): ts.ParameterDeclaration | null => {
    const visit = (node: Node): ts.ParameterDeclaration | null => {
      if (ts.isParameterDeclaration(node) && node.name.getStart(client) === span[0] && node.name.end === span[1]) return node;
      return node.getStart(client) <= span[0] && span[1] <= node.end ? node.forEachChild(visit) ?? null : null;
    };
    return visit(client);
  };
  for (const span of typesRequested.staticTypes ?? []) {
    const name = identifierAt(client, span);
    if (!name) throw declarationError(span, "TypeScript static field missing");
    const symbol = checker.getSymbolAtLocation(name);
    const type = symbol ? checker.getTypeOfSymbol(symbol) : undefined;
    try {
      if (!type || type.isErrorType()) throw Error("TypeScript gives this static field no type");
      graphQueueTermAnswer(g, span, [graphContextualTerm(g, new Map(), new Set(), type, span)],
        ([v]) => { if (v) typeAnswers.staticType?.(span, { ok: true, value: v }); },
        refused => typeAnswers.staticType?.(span, { ok: false, refused }));
    } catch (error) {
      typeAnswers.staticType?.(span, { ok: false, refused: refusalAt(span, error) });
    }
  }
  const closureBinderNames = new Map<string, Map<number, { spelled: string; fresh: string }>>();
  const closureAt = (span: Span): Node | null => {
    const visit = (node: Node): Node | null => {
      if ((ts.isArrowFunction(node) || ts.isFunctionExpression(node)) &&
          node.getStart(client) === span[0] && node.end === span[1]) return node;
      return node.getStart(client) <= span[0] && span[1] <= node.end ? node.forEachChild(visit) ?? null : null;
    };
    return visit(client);
  };
  for (const span of typesRequested.contextualClosures ?? []) {
    const closure = closureAt(span);
    if (!closure) throw declarationError(span, "TypeScript closure missing");
    try {
      const type = checker.getTypeAtLocation(closure);
      if (!type || type.isErrorType()) throw Error("TypeScript gives this closure no type");
      const [sig, ...others] = checker.getSignaturesOfType(type, SignatureKind.Call);
      if (!sig || others.length) throw Error("TypeScript gives this closure no one call signature");
      const names = sig.getTypeParameters().map(parameter => {
        const symbol = parameter.getSymbol();
        const declaration = symbol?.declarations[0]?.resolve();
        if (!symbol || !declaration || !ts.isTypeParameterDeclaration(declaration))
          throw Error("TypeScript gives this closure a type parameter no declaration states");
        if (declaration.constraint || declaration.defaultType)
          throw Error(`TypeScript gives this closure its context's type parameter ${symbol.name}, whose bound or default the closure's scheme does not state`);
        return { id: symbol.id, spelled: symbol.name, fresh: `${symbol.name}#closure${span[0]}` };
      });
      if (new Set(names.map(n => n.spelled)).size !== names.length)
        throw Error("TypeScript gives this closure two type parameters of one spelling");
      closureBinderNames.set(span.join(":"), new Map(names.map(n => [n.id, { spelled: n.spelled, fresh: n.fresh }])));
      typeAnswers.contextualBinders?.(span, { ok: true, value: names.map(n => n.fresh) });
    } catch (error) {
      typeAnswers.contextualBinders?.(span, { ok: false, refused: refusalAt(span, error) });
    }
  }
  for (const span of typesRequested.contextualParams ?? []) {
    const parameter = parameterAt(span);
    if (!parameter) throw declarationError(span, "TypeScript parameter missing");
    const type = checker.getTypeAtLocation(parameter.name);
    const closureBinders: ClosureBinders = closureBinderNames.get(`${parameter.parent.getStart(client)}:${parameter.parent.end}`) ?? new Map();
    try {
      if (!type || type.isErrorType()) throw Error("TypeScript gives this unannotated closure parameter no type");
      const renames = new Map([...closureBinders.values()].map(b => [b.spelled, b.fresh]));
      graphQueueTermAnswer(g, span, [graphRenameFree(graphContextualTerm(g, closureBinders, new Set(), type, span), renames)],
        ([v]) => { if (v) typeAnswers.contextualParam?.(span, { ok: true, value: v }); },
        refused => typeAnswers.contextualParam?.(span, { ok: false, refused }));
    } catch (error) {
      typeAnswers.contextualParam?.(span, { ok: false, refused: refusalAt(span, error) });
    }
  }
  for (const span of typesRequested.assignCalls ?? []) {
    const call = expressionAt(client, span);
    if (!call || !ts.isCallExpression(call)) throw declarationError(span, "TypeScript Object.assign call missing");
    try {
      const resolved = checker.getResolvedSignature(call);
      const target = resolved && checker.getParameterType(resolved, 0);
      const source = resolved && checker.getParameterType(resolved, 1);
      if (!target || !source) throw Error("TypeScript resolves no signature of this Object.assign call");
      const [sig, ...others] = checker.getSignaturesOfType(target, SignatureKind.Call);
      const arrow = call.arguments[0];
      if (!sig || others.length || sig.getTypeParameters().length || !arrow ||
          !ts.isArrowFunction(arrow) || arrow.parameters.some(p => p.dotDotDotToken || p.questionToken || p.initializer))
        throw Error(`TypeScript infers Object.assign's target as ${checker.typeToString(target)}, not one ` +
          "call signature of required parameters");
      const params: TypeTerm[] = [];
      for (const p of sig.getParameters()) {
        const type = checker.getTypeOfSymbol(p);
        if (!type) throw Error("TypeScript gives an Object.assign target's parameter no type");
        params.push(graphContextualTerm(g, new Map(), new Set(), type, span));
      }
      const returned = checker.getReturnTypeOfSignature(sig);
      if (!returned) throw Error("TypeScript gives an Object.assign target no result type");
      const bagType = inferredTerm(checker, source, span);
      if (!bagType || bagType.k !== "object")
        throw Error(`TypeScript infers Object.assign's source as ${checker.typeToString(source)}, not an object ` +
          "literal's record of literals and primitives");
      const assignTerms: TypeTerm[] = [];
      assignTerms.push(bagType);
      const assignFn: TypeTerm = { k: "function", effect: ordinaryEffect, receiver: null, params, rest: null,
        result: graphContextualTerm(g, new Map(), new Set(), returned, span), span };
      assignTerms.push(assignFn);
      graphQueueTermAnswer(g, span, assignTerms,
        ([b, f]) => { if (b && f) typeAnswers.assignTypes?.(span, { ok: true, value: { bagType: b, functionType: f } }); },
        refused => typeAnswers.assignTypes?.(span, { ok: false, refused }));
    } catch (error) {
      if (error instanceof DeclarationError) throw error;
      typeAnswers.assignTypes?.(span, { ok: false, refused: "the type arguments TypeScript infers for this Object.assign: " +
        refusalAt(span, error) });
    }
  }
}

function collectEnumsAndTypeAnswers(g: GraphState): void {
  const { checker, client, idOf } = g;
  const { enumsRequested, typesRequested, enumAnswers, typeAnswers } = g.services;
  for (const span of enumsRequested.enums ?? []) {
    const statement = client.statements.find(s => s.getStart(client) === span[0] && s.end === span[1]);
    if (!statement || !ts.isEnumDeclaration(statement))
      throw declarationError(span, "TypeScript enum declaration missing");
    try {
      graphClean(g, statement, `enum ${statement.name.text}`);
    } catch (error) {
      refuseGraphAt(span, error);
    }
    const membersList: { node: ts.EnumMember; name: string; value: string | number | undefined }[] = [];
    for (const member of statement.members) {
      const value = checker.getConstantValue(member);
      enumAnswers.enumMember?.([member.getStart(client), member.end], value);
      membersList.push({ node: member, name: ts.isIdentifier(member.name) || ts.isStringLiteral(member.name) ? member.name.text : "", value });
    }
    const modifier = (kind: ts.SyntaxKind) => !!statement.modifiers?.some(m => m.kind === kind);
    if (modifier(ts.SyntaxKind.ConstKeyword)) continue;
    const at: Span = [statement.getStart(client), statement.end];
    if (modifier(ts.SyntaxKind.DeclareKeyword)) {
      g.outputs.values.push({ binding: { local: statement.name.text, imported: statement.name.text, specifier: ambientSpecifier, span: at },
        declaration: { module: idOf(client), name: statement.name.text, span: at }, construct: false, typeParams: [],
        type: enumMembersTerm(membersList, at, "none") });
      continue;
    }
    if (membersList.every(m => m.value !== undefined)) continue;
    const intrinsic = enumIntrinsic(statement.name.text, membersList);
    g.outputs.values.push({ binding: { local: intrinsic.name, imported: intrinsic.name, specifier: intrinsicModule, span: at },
      declaration: { module: intrinsicModule, name: intrinsic.name, span: [0, 0] },
      construct: false, typeParams: intrinsic.typeParams, type: intrinsic.type });
    const same = (a: Node | undefined, b: Node): boolean => !!a && a.getSourceFile() === client && a.pos === b.pos && a.end === b.end;
    const ownMember = (node: Node | undefined): Node | undefined =>
      node && ts.isEnumMember(node) ? membersList.find(m => same(node, m.node))?.node : undefined;
    const ownEnum = (node: Node): boolean => ts.isIdentifier(node) &&
      !!targetOf(checker, node)?.declarations.some(d => same(d.resolve(), statement));
    const memberNamedStr = (name: string): Node | undefined => membersList.find(m => m.name === name)?.node;
    const report = (read: Node, member: Node): void => {
      enumAnswers.enumMemberRead?.([read.getStart(client), read.end], [member.getStart(client), member.end]);
    };
    const visit = (node: Node): void => {
      if (ts.isPropertyAccessExpression(node) && ownEnum(node.expression)) {
        const member = memberNamedStr(node.name.text);
        if (member) return report(node, member);
      }
      if (ts.isElementAccessExpression(node) && ownEnum(node.expression) &&
          ts.isStringLiteral(node.argumentExpression)) {
        const member = memberNamedStr(node.argumentExpression.text);
        if (member) return report(node, member);
      }
      if (ts.isPropertyAccessExpression(node)) return visit(node.expression);
      if (ts.isIdentifier(node)) {
        const member = ownMember(targetOf(checker, node)?.declarations[0]?.resolve());
        if (member) report(node, member);
        return;
      }
      node.forEachChild(visit);
    };
    for (const m of membersList) if (m.value === undefined && m.node.initializer) visit(m.node.initializer);
  }
  for (const span of enumsRequested.constEnumReads ?? []) {
    const access = expressionAt(client, span);
    if (!access || !(ts.isPropertyAccessExpression(access) || ts.isElementAccessExpression(access)) ||
        !ts.isIdentifier(access.expression))
      throw declarationError(span, "TypeScript enum member read missing");
    const owners = targetOf(checker, access.expression)?.declarations.map(d => d.resolve()) ?? [];
    const [owner] = owners;
    const value = checker.getConstantValue(access);
    if (owners.length === 1 && owner && ts.isEnumDeclaration(owner) && owner.parent === client &&
        owner.modifiers?.some(m => m.kind === ts.SyntaxKind.ConstKeyword) && value !== undefined)
      enumAnswers.constEnumRead?.(span, value);
  }
  for (const span of typesRequested.keyTypes ?? []) {
    const node = typeNodeAt(client, span);
    try {
      typeAnswers.keyType?.(span, { ok: true, value: node ? graphKeyTypeOf(g, node) : null });
    } catch (error) {
      if (error instanceof DeclarationError) throw error;
      typeAnswers.keyType?.(span, { ok: false, refused: refusalAt(span, error) });
    }
  }
  for (const span of typesRequested.mappedTypes ?? []) {
    const node = typeNodeAt(client, span);
    try {
      typeAnswers.mappedType?.(span, node && ts.isMappedTypeNode(node) ? graphMappedModifiersOf(g, node) : null);
    } catch (error) {
      refuseGraphAt(span, error);
    }
  }
  for (const span of typesRequested.symbolNames ?? []) {
    const node = expressionAt(client, span);
    if (!node || !(ts.isIdentifier(node) || ts.isPropertyAccessExpression(node))) {
      typeAnswers.symbolName?.(span, { ok: false, refused: "a computed key names a symbol constant" });
      continue;
    }
    try {
      const lit = graphLiteralKeyOf(g, node);
      const type = checker.getTypeAtLocation(node);
      const value = type && (isStringLiteralType(type) || isNumberLiteralType(type)) ? type.value : null;
      typeAnswers.symbolName?.(span, { ok: true, value: lit !== null && value !== null ? { literal: lit, value } : graphSymbolOf(g, node) });
    } catch (error) {
      if (error instanceof DeclarationError) throw error;
      typeAnswers.symbolName?.(span, { ok: false, refused: refusalAt(span, error) });
    }
  }
  for (const span of typesRequested.computed ?? []) {
    const node = computedAt(client, span);
    if (!node) throw declarationError(span, "TypeScript computed type missing");
    const isAmb = ts.isTypeReferenceNode(node) && ts.isQualifiedName(node.typeName) &&
      graphAmbientQualifiedType(g, node.typeName) !== null;
    if (ts.isTypeReferenceNode(node) && !isAmb && ts.isIdentifier(node.typeName) &&
        graphLibrary(g, node.typeName, node.typeName.text) !== null) continue;
    const alias = ts.isTypeReferenceNode(node) && !isAmb ? graphAliasOf(g, node) : null;
    const aggregate = ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName)
      && graphTypeDeclarationsOf(g, node.typeName).some(d => ts.isClassDeclaration(d) || ts.isInterfaceDeclaration(d))
      ? graphLookup(g, node.typeName, node.typeName.text) : null;
    const computedMemberTarget = aggregate ?? alias;
    const hasComputedMembers = !!computedMemberTarget && graphComputedMembers(g, computedMemberTarget);
    if (ts.isTypeReferenceNode(node) && !isAmb &&
        !(alias && graphIsComputedAlias(g, alias)) && !hasComputedMembers) continue;
    const what = `${idOf(client)}#${node.getText(client)}`;
    const scope = graphValueScope(g, emptyDeclarationReading, node, what, enclosingBinders(node));
    try {
      if (isAmb) graphClean(g, node, what);
      const value = isAmb || ts.isMappedTypeNode(node) || hasComputedMembers
        ? typeTerm(scope, node)
        : computedType(graphComputedContext(g, emptyDeclarationReading), node, span, part => typeTerm(scope, part));
      g.work.pendingComputedAnswers.push({ span, result: { ok: true, value } });
    } catch (error) {
      if (error instanceof DeclarationError) throw error;
      g.work.pendingComputedAnswers.push({ span, result: { ok: false, refused: refusalAt(span, error) } });
    }
  }
  for (const span of typesRequested.blockTypes ?? []) {
    const node = typeNodeAt(client, span);
    if (!node || !ts.isTypeReferenceNode(node) || !ts.isIdentifier(node.typeName))
      throw declarationError(span, "TypeScript type reference missing");
    const name = node.typeName;
    const declared = graphTypeDeclarationsOf(g, name);
    if (!declared.some(d => (isTypeAlias(d) || ts.isInterfaceDeclaration(d)) &&
        !!d.parent && !ts.isSourceFile(d.parent) && !ts.isModuleBlock(d.parent)))
      continue;
    try {
      const target = graphLookup(g, name, name.text);
      const what = `${idOf(client)}#${name.text}`;
      if (isTypeAlias(target) && graphAssociatedAlias(g, target))
        throw Error(`an associated-result alias declared in a block is outside the fragment: ${what}`);
      const computed = graphIsComputedAlias(g, target);
      const captured = graphCapturedOf(g, target);
      for (const parameter of captured) graphCapturedAt(g, node, what)(parameter);
      const own = graphParametersOf(g, target).filter(p => !p.captured);
      if (!computed) g.work.blockStarts.push({ node: target, span });
      typeAnswers.blockType?.(span, { ok: true, value: { computed, declaration: graphIdentityOf(g, target),
        captured: captured.map(p => p.name.text), required: own.filter(p => !p.default).length, total: own.length } });
    } catch (error) {
      if (error instanceof DeclarationError) throw error;
      typeAnswers.blockType?.(span, { ok: false, refused: refusalAt(span, error) });
    }
  }
  const completing = (node: Node): void => {
    if (ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName)) {
      const name = node.typeName;
      const written = node.typeArguments ?? [];
      const targets = graphTypeDeclarationsOf(g, name).filter(isTypeDeclaration);
      if (targets.some(t => (t.typeParameters?.length ?? 0) > written.length) && !graphLibrary(g, name, name.text)) {
        const span: Span = [node.getStart(client), node.end];
        try {
          const target = graphLookup(g, name, name.text);
          if (!graphIsComputedAlias(g, target)) {
            const scope = graphValueScope(g, emptyDeclarationReading, node, `${idOf(client)}#${node.getText(client)}`, enclosingBinders(node));
            const closed = graphCapturedOf(g, target).length;
            const completed = graphCompleteArguments(g, emptyDeclarationReading, target,
              withoutMeaning(written, graphMeaningless(g, name), arg => typeTerm(scope, arg),
                (_arg, message) => { throw Error(message); }), node, name.text,
              graphCapturedAt(g, node, name.text));
            graphQueueTermAnswer(g, span, completed.slice(closed + written.length),
              settled => typeAnswers.completion?.(span, { ok: true, value: settled }),
              refused => typeAnswers.completion?.(span, { ok: false, refused }));
          }
        } catch (error) {
          if (error instanceof DeclarationError) throw error;
          typeAnswers.completion?.(span, { ok: false, refused: refusalAt(span, error) });
        }
      }
    }
    node.forEachChild(completing);
  };
  if (typeAnswers.completion) completing(client);
  const instancing = (node: Node): void => {
    const report = (positions: readonly ParameterKind[]): void => {
      if (positions.some(p => p !== "meaning")) typeAnswers.meaningless?.([node.getStart(client), node.end], positions);
    };
    if (ts.isTypeReferenceNode(node) && node.typeArguments?.length) {
      const name = graphMemberName(g, node.typeName);
      if (name) report(graphMeaningless(g, name));
    }
    if ((ts.isCallExpression(node) || ts.isNewExpression(node)) && node.typeArguments?.length) {
      const callee = checker.getTypeAtLocation(node.expression);
      const sigs = callee ? checker.getSignaturesOfType(callee,
        ts.isNewExpression(node) ? SignatureKind.Construct : SignatureKind.Call) : [];
      const [only, ...others] = sigs;
      const declaration = only && !others.length ? only.declaration?.resolve() : undefined;
      if (declaration) {
        report(graphKindsOf(g, [declaration]));
        const onEffectArgPositions = typeAnswers.effectArgPositions;
        if (ts.isCallExpression(node) && onEffectArgPositions) {
          const tps = childrenOf(declaration, "typeParameters").filter(ts.isTypeParameterDeclaration);
          const positions: number[] = [];
          for (let i = 0; i < tps.length; i++) {
            const tp = tps[i];
            if (tp && graphAtMostConstraint(g, tp) !== null) positions.push(i);
          }
          if (positions.length > 0)
            onEffectArgPositions([node.getStart(client), node.end], positions);
        }
      }
    }
    const onEffectCallback = typeAnswers.effectCallback;
    if ((ts.isFunctionDeclaration(node) || ts.isArrowFunction(node) || ts.isFunctionExpression(node)) && onEffectCallback) {
      const tps = node.typeParameters;
      if (tps && tps.length > 0) {
        const varMap = new Map<string, number>();
        let effectIdx = 0;
        for (const tp of tps) {
          if (graphAtMostConstraint(g, tp) !== null) {
            varMap.set(tp.name.text, effectIdx);
            effectIdx++;
          }
        }
        if (varMap.size > 0) {
          const params = node.parameters;
          for (const p of params) {
            const pType = p.type;
            if (pType) {
              onEffectCallback([p.getStart(client), p.end], graphScanCallbackEffectVar(g, pType, varMap));
            }
          }
        }
      }
    }
    node.forEachChild(instancing);
  };
  if (typeAnswers.meaningless || typeAnswers.effectArgPositions || typeAnswers.effectCallback) instancing(client);
}
function graphSweepScope(g: GraphState, at: Node, binder: (declaration: ts.TypeParameterDeclaration) => string | undefined): TermScope {
  const what = `${g.idOf(at.getSourceFile())}#${at.getText(at.getSourceFile())}`;
  const base = graphValueScope(g, emptyDeclarationReading, at, what, [], parameter => {
    const name = binder(parameter);
    if (name === undefined)
      throw Error(`a type declared in a block closes over ${parameter.name.text}, which the written application's scope in ${what} does not bind`);
    return { k: "binder", name, span: [at.getStart(at.getSourceFile()), at.end] };
  });
  return { ...base, named: (part, pos, read) => {
    const parameters = (ts.isIdentifier(part.typeName) ? graphTypeDeclarationsOf(g, part.typeName) : [])
      .filter(ts.isTypeParameterDeclaration);
    const [first] = parameters;
    if (first) {
      let name: string | undefined;
      for (const p of parameters) {
        const bound = binder(p);
        if (bound !== undefined) { name = bound; break; }
      }
      if (!name || part.typeArguments?.length)
        throw Error(`the type parameter ${first.name.text} in ${what} is not one the written application's scope binds`);
      return { k: "binder", name, span: pos };
    }
    return base.named(part, pos, read);
  } };
}

function graphExportsOf(checker: Checker, symbol: CompilerSymbol): CompilerSymbol[] {
  const found = new Map<number, CompilerSymbol>();
  if (symbol.flags & (SymbolFlags.ValueModule | SymbolFlags.NamespaceModule)) {
    for (const e of checker.getExportsOfModule(symbol)) found.set(e.id, e);
    for (const [key, e] of symbol.getExports()) if (key === "export=" || key === "default") found.set(e.id, e);
  }
  if (symbol.flags & SymbolFlags.Class) {
    for (const [, e] of symbol.getMembers()) found.set(e.id, e);
    for (const [key, e] of symbol.getExports()) if (key !== "prototype") found.set(e.id, e);
  }
  return [...found.values()];
}

function sweepGraphApplications(g: GraphState): WrittenApplication[] {
  const { checker, client, idOf, libraryFile } = g;
  const follow = (symbol: CompilerSymbol | undefined): CompilerSymbol | undefined =>
    symbol && symbol.flags & SymbolFlags.Alias ? checker.getAliasedSymbol(symbol) : symbol;
  const exportsOf = (symbol: CompilerSymbol): CompilerSymbol[] => graphExportsOf(checker, symbol);
  const emptyEntity = (): Entity => {
    const declarations: Node[] = [];
    const members = (): Entity[] => [];
    return { declarations, members };
  };
  const entityOf = (symbol: CompilerSymbol | undefined): Entity | null => {
    const target = follow(symbol);
    if (!target || checker.isUnknownSymbol(target)) return null;
    const declarations = target.declarations.map(d => d.resolve()).filter((d): d is Node => !!d);
    if (!declarations.length) return null;
    return { declarations,
      members: () => {
        const out: Entity[] = [];
        for (const e of exportsOf(target)) out.push(entityOf(e) ?? emptyEntity());
        return out;
      } };
  };
  const sweepRoots: Node[] = [client];
  for (const d of g.outputs.valueDeclarations) sweepRoots.push(d);
  const sweepContext: SweepContext = {
      declarationsOf: name => graphTypeDeclarationsOf(g, name),
      declaration: name => {
        const nodes = graphTypeDeclarationsOf(g, name);
        if (!nodes.some(isTypeDeclaration)) return null;
        const verifierAlias = graphVerifierAlias(g, name);
        if (verifierAlias === "Effects" || verifierAlias === "Fresh" ||
            verifierAlias === "Footprint" || verifierAlias === "AtMost" || verifierAlias === "Join") return null;
        if (!nodes.some(n => isTypeDeclaration(n) && n.typeParameters?.some(p => p.constraint))) return null;
        if (graphIsStatedType(g, name)) return null;
        const node = graphLookup(g, name, name.text);
        const parts = g.cache.partners.get(node);
        const out: Node[] = [];
        if (parts) { for (const p of parts) out.push(p); }
        else out.push(node);
        return out;
      },
      library: node => libraryFile(node.getSourceFile()),
      admits: member => member.declarations.length === 0 || member.declarations.some(d => {
        const owner = d.parent;
        if (!owner || !ts.isClassDeclaration(owner) || !compilerApiFile(d.getSourceFile().fileName)) return true;
        const view = hostViews.find(v => v.owner === owner.name?.text)?.members ?? [];
        return view.some(entry => d.getText(d.getSourceFile()).trim() === entry.text);
      }),
      read: (node, binder) => typeTerm(graphSweepScope(g, node, binder), node),
      meaningless: name => graphMeaningless(g, name),
      reference: (name, args) => {
        const node = graphLookup(g, name, name.text);
        const source = name.getSourceFile();
        const refSpan: Span = [name.getStart(source), name.end];
        const argSpans: Span[] = [];
        for (const arg of args) argSpans.push([arg.getStart(source), arg.end]);
        return { name: name.text, span: refSpan,
          arguments: argSpans, target: graphIdentityOf(g, node) };
      },
      instantiate: (node, args, use) => graphInstantiateAt(g, emptyDeclarationReading, node, args, use),
      parameters: decl => graphParametersOf(g, decl),
      complete: (node, args, use, what, captured) => graphCompleteArguments(g, emptyDeclarationReading, node, args, use, what, captured),
      resolve: name => {
        const resolved = (at: Identifier): { symbol: CompilerSymbol | null; entity: Entity } | null => {
          const direct = follow(checker.getSymbolAtLocation(at));
          const entity = entityOf(direct);
          if (direct && entity) return { symbol: direct, entity };
          if (direct && !direct.declarations.length && (direct.name === "undefined" || direct.name === "globalThis")) {
            const decls: Node[] = [];
            return { symbol: direct, entity: { declarations: decls, members: (): Entity[] => [], intrinsic: true } };
          }
          const path = at.parent;
          if (!path || !ts.isQualifiedName(path) || path.right !== at) return null;
          const left = ts.isIdentifier(path.left) ? path.left : path.left.right;
          const owner = ts.isIdentifier(left) ? resolved(left) : null;
          if (!owner) return null;
          const exported = owner.symbol ? follow(exportsOf(owner.symbol).find(e => e.name === at.text)) : undefined;
          const selected = entityOf(exported);
          if (exported && selected) return { symbol: exported, entity: selected };
          return null;
        };
        const reference = name.parent;
        if (reference && ts.isTypeReferenceNode(reference) && reference.typeName === name && graphIsStatedType(g, name)) {
          const decls: Node[] = [];
          return { declarations: decls, members: (): Entity[] => [], stated: true };
        }
        const entity = resolved(name)?.entity ?? null;
        if (!entity || entity.declarations.length <= 1) return entity;
        let top: Node = name;
        while (top.parent && (ts.isQualifiedName(top.parent) || ts.isPropertyAccessExpression(top.parent)))
          top = top.parent;
        const parent = top.parent;
        const inTypeQuery = !!parent && ts.isTypeQueryNode(parent) && parent.exprName === top;
        const inTypeRef = !!parent && (
          (ts.isTypeReferenceNode(parent) && parent.typeName === top) ||
          (ts.isExpressionWithTypeArguments(parent) && parent.expression === top) ||
          (ts.isImportTypeNode(parent) && parent.qualifier === top)
        );
        if (inTypeRef) {
          const typeDecls = entity.declarations.filter(d => !ts.isVariableDeclaration(d) && !ts.isFunctionDeclaration(d));
          if (typeDecls.length && typeDecls.length < entity.declarations.length && typeDecls.some(isTypeDeclaration))
            return { ...entity, declarations: typeDecls };
        } else if (inTypeQuery) {
          const valDecls = entity.declarations.filter(d => !ts.isInterfaceDeclaration(d) && !isTypeAlias(d));
          if (valDecls.length && valDecls.length < entity.declarations.length)
            return { ...entity, declarations: valDecls };
        }
        return entity;
      },
      moduleOf: specifier => entityOf(checker.getSymbolAtLocation(specifier)),
      members: (object, key) => {
        const type = checker.getTypeFromTypeNode(object);
        if (!type) return [];
        const keyType = key ? checker.getTypeFromTypeNode(key) : null;
        const parts = keyType ? (isUnionType(keyType) ? keyType.getTypes() : [keyType]) : [];
        let literals: string[] | null = null;
        if (parts.length) {
          const found: string[] = [];
          let allLit = true;
          for (const p of parts) {
            if (isStringLiteralType(p)) found.push(p.value);
            else if (isNumberLiteralType(p)) found.push(String(p.value));
            else { allLit = false; break; }
          }
          if (allLit) literals = found;
        }
        const properties: (CompilerSymbol | undefined)[] = [];
        if (literals) {
          for (const k of literals) properties.push(checker.getPropertyOfType(type, k));
        } else {
          for (const p of checker.getPropertiesOfType(type)) properties.push(p);
        }
        const out: Entity[] = [];
        for (const p of properties) out.push(entityOf(p) ?? emptyEntity());
        return out;
      },
      module: file => idOf(file),
      client,
      isComputedParam: param => {
        const owner = param.parent;
        if (!owner) return false;
        if (g.work.computedFunctionDecls.has(owner)) return true;
        if ((ts.isFunctionDeclaration(owner) || ts.isMethodSignatureDeclaration(owner)) &&
            graphIsComputedGenericFunction(g, owner)) return true;
        if (isTypeDeclaration(owner) && graphComputedBounds(g, owner)) return true;
        return false;
      },
      hasComputedBounds: node => isTypeDeclaration(node) && graphComputedBounds(g, node),
  };
  try {
    return writtenApplications(sweepContext, sweepRoots);
  } catch (error) {
    refuseGraphAt(sweepErrorSpanOf(error) ?? [0, 0], error);
  }
}

function buildCollectionContext(g: GraphState, records: Set<string>): DeclarationCollectionContext {
  const { checker, libraryFile, exactOptional } = g;
  const { observations } = g.services;
  return {
    complete: (owner, declaration, written, use, what, captured) =>
      graphCompleteArguments(g, { owner, externalReads: 0 }, declaration, written, use, what, captured),
    parameters: decl => graphParametersOf(g, decl),
    lookup: (id, w) => graphLookup(g, id, w),
    meaningless: name => graphMeaningless(g, name),
    computedMembers: node => graphComputedMembers(g, node),
    instanceOf: (node, args, use, span) => graphInstanceOf(g, node, args, use, span),
    instantiate: (owner, node, args, use) => {
      const inst = graphInstantiateAt(g, { owner, externalReads: 0 }, node, args, use);
      return part => inst(part);
    },
    isLibrary: node => graphIsLibraryDecl(g, node),
    computedMethod: (ownerId, member, memberSpan) => graphInstantiateComputedMethod(g, ownerId, member, memberSpan),
    recordApplication: (owner, targetNode, completed, use, span) =>
      graphRecordInstantiatedApplication(g, { owner, externalReads: 0 }, targetNode, completed, use, span, owner),
    enumType: (id, at, span) => graphEnumTypeAt(g, id, at, span),
    enumerated: (n, sp) => graphEnumerated(g, n, sp),
    memberName: n => graphMemberName(g, n),
    identityOf: n => graphIdentityOf(g, n),
    isBrand: (id: DeclarationIdentity): Effects<{ values: "any"; spines: "grow" }, boolean> => graphIsBrand(g, id),
    libraryFile,
    hostType: n => graphHostType(g, n),
    symbol: w => graphSymbolOf(g, w),
    literalKey: w => graphLiteralKeyOf(g, w),
    privateName: n => graphPrivateNameOf(g, n),
    partners: g.cache.partners,
    library: (id, w) => graphLibrary(g, id, w),
    equation: (owner, node) => graphEquation(g, { owner, externalReads: 0 }, node),
    libraryInterface: name => graphLibraryInterface(g, name),
    collectionIterator: (owner, element) => graphCollectionIterator(g, { owner, externalReads: 0 }, element),
    computed: (owner, node, span, read) => computedType(graphComputedContext(g, { owner, externalReads: 0 }), node, span, read),
    family: n => graphFamilyOf(g, n),
    guardPromises: g.cache.guardPromises,
    exactOptional,
    keys: n => graphKeyTypeOf(g, n),
    modifiers: n => graphMappedModifiersOf(g, n),
    alias: ref => graphAliasOf(g, ref),
    isComputedAlias: node => computedAlias(node, ref => graphAliasOf(g, ref), new Set(), n => graphIsLibraryDecl(g, n)),
    awaited: ref => graphAwaited(g, ref),
    stated: (part, owner) => graphStatement(g, { owner, externalReads: 0 }, part, owner),
    fresh: (part, owner) => graphStatement(g, { owner, externalReads: 0 }, part, owner, "Fresh"),
    safeInt: ref => graphSafeIntRef(g, ref),
    dense: ref => graphDenseRef(g, ref),
    functionRequires: (source, what) => graphRegisterFunctionRequires(g, source, what),
    checkAliasRequires: (alias, aliasBody, what) => {
      const file = alias.getSourceFile();
      if (!graphProjectFile(g, file)) return;
      const trivia = file.text.slice(alias.pos, alias.getStart(file));
      if (!ts.isFunctionTypeNode(aliasBody) && requiresTags(trivia).length > 0)
        throw Error(`a precondition (\`@requires\`) on a type alias requires a function type in ${what}`);
      if (ensuresTags(trivia).length > 0)
        throw Error(`a postcondition (\`@ensures\`) on a type alias is outside the fragment in ${what}`);
      if (callbackRequiresTags(trivia).length > 0)
        throw Error(`\`@callbackRequires\` on a type alias is outside the fragment in ${what}`);
    },
    record: identity => {
      records.add(definitionKey(identity));
      observations.record?.(identity);
    },
    invariant: (node, identity) => {
      const file = node.getSourceFile();
      if (!graphProjectFile(g, file) || !(isTypeAlias(node) || ts.isInterfaceDeclaration(node)) ||
          node.typeParameters?.length || (g.cache.partners.get(node)?.length ?? 1) !== 1) return null;
      const trivia = file.text.slice(node.pos, node.getStart(file));
      const clauses = invariantTags(trivia);
      const named = representationTags(trivia).map(t => t.trim());
      if (!graphProgramFile(g, file) && named.length > 0)
        throw Error(`\`@representation\` outside the program's sources is outside the fragment: ${identity.module}#${identity.name}`);
      const [name] = named;
      if (name === undefined) {
        if (clauses.length > 0) observations.invariant?.(identity, clauses, null);
        return null;
      }
      const what = `the representation of ${identity.module}#${identity.name}`;
      if (named.length !== 1 || !/^[A-Za-z_$][\w$]*$/.test(name)) {
        observations.invariant?.(identity, clauses, { refused: `${what} is not one type name: ${named.join(", ")}` });
        return null;
      }
      const symbol = checker.resolveName(name, SymbolFlags.Type, node, false);
      const target = symbol && symbol.flags & SymbolFlags.Alias ? checker.getAliasedSymbol(symbol) : symbol;
      if (!target || checker.isUnknownSymbol(target) || target.declarations.length === 0) {
        observations.invariant?.(identity, clauses, { refused: `${what}, ${name}, names no type` });
        return null;
      }
      try {
        const nodes = target.declarations.map((d): Node => {
          const resolved = d.resolve();
          if (!resolved) throw Error(`${what}, ${name}, names no type`);
          return resolved;
        });
        const represented = graphDeclarationOf(g, nodes, `${what}, ${name}`);
        const repId = graphIdentityOf(g, represented);
        observations.invariant?.(identity, clauses, { module: repId.module, name: repId.name, span: repId.span });
        return represented;
      } catch (error) {
        passToolFailure(error);
        observations.invariant?.(identity, clauses, { refused: messageOf(error) });
        return null;
      }
    },
    ownClass: (node) => graphProgramFile(g, node.getSourceFile()) && !graphAmbient(node) && node.parent === node.getSourceFile(),
    interfaceSpecs: g.contracts.interfaces,
    onInterfaceEntry: (identity, entry) => {
      const prov = provenanceForEntry(
        g.contracts, entry, "interface",
        { declModule: identity.module, declName: identity.name, memberKey: entry.name },
        [entry.signature], entry.meta, null,
      );
      if (prov !== null) g.services.observations.contractUsed?.(prov);
    },
    collecting: (node, key) => {
      if (node && key !== null && ts.isClassDeclaration(node) && graphProgramFile(g, node.getSourceFile()) && !graphAmbient(node))
        g.work.programClasses.add(key);
    },
  };
}

function closeAndFinalizeGraph(g: GraphState, initialApplications: WrittenApplication[]): DeclarationDocument {
  const { checker, client, idOf } = g;
  const { policy, typeAnswers, observations } = g.services;
  const { roots, values, valueStarts, selections, specDefinitions, primitiveProtos, regexpDefinitions, collectionDefinitions, symbols } = g.outputs;
  const ov = graphSpecLibrary(g);
  const records = new Set<string>();
  const starts: DeclarationStart[] = [];
  for (const { root, node } of roots) starts.push({ node, span: root.binding.span });
  for (let index = 0; index < valueStarts.length; index++) {
    const node = valueStarts[index];
    if (!node) continue;
    const span = values[Math.min(index, values.length - 1)]?.binding.span ?? [0, 0];
    starts.push({ node, span });
  }
  for (const s of g.work.contextualStarts) starts.push({ node: s.node, span: s.span });
  for (const s of g.work.blockStarts) starts.push({ node: s.node, span: s.span });
  const collectionContext = buildCollectionContext(g, records);
  let applications = initialApplications;
  const collected = closeDeclarations(starts, valueStarts, g.work.instances, collectionContext, {
    values, applications, selections, specDefinitions, primitiveProtos, regexpDefinitions, collectionDefinitions,
    arrayProto: g.outputs.arrayProto,
    needsArrayProto: g.work.arraysAt !== null,
    arrayAt: () => g.work.arraysAt ?? values[0]?.binding.span ?? roots[0]?.root.binding.span ?? [0, 0],
    arrayPrototype: allDefs => {
      if (policy.arraySpec) return arrayPrototype(checker, client, ov, policy.arraySpec, policy.arraySpec);
      const activeArray = g.contracts.array;
      const demand = emptyKeyDemand();
      mergeKeyDemand(demand, g.work.arrayDemand);
      const knownSymbols = new Map<number, string>();
      for (const entry of activeArray) {
        const m = /^\[Symbol\.(\w+)\]$/.exec(entry.name);
        if (!m?.[1]) continue;
        const id = ov.wellKnownSymbol(m[1]);
        if (id !== null) knownSymbols.set(id, entry.name);
      }
      collectTermArrayDemand([
        ...allDefs.flatMap(d => [d.expression, ...d.bases]),
        ...values.map(v => v.type),
        ...applications.flatMap(a => [...a.args, ...a.bounds]),
      ], knownSymbols, demand);
      const demanded = demandedSpecEntries(activeArray, demand);
      const defs = arrayPrototype(checker, client, ov, demanded, activeArray);
      const arrayProtoDef = defs[0];
      if (arrayProtoDef !== undefined) {
        for (const entry of demanded) {
          const prov = provenanceForEntry(
            g.contracts, entry, "prototype",
            { declModule: arrayProtoDef.declaration.module, declName: arrayProtoDef.declaration.name, memberKey: entry.name },
            [entry.signature], entry.meta, null,
          );
          if (prov !== null) g.services.observations.contractUsed?.(prov);
        }
      }
      return defs;
    },
  });
  const { definitions } = collected;
  g.outputs.arrayProto = collected.arrayProto;
  appendDocumentDefinitions(definitions, selections, specDefinitions, primitiveProtos, regexpDefinitions,
    collectionDefinitions, g.work.stableListed, g.outputs.arrayProto);
  applications = [...applications, ...g.work.instantiatedApplications];
  let mergedInstantiatedCount = g.work.instantiatedApplications.length;
  const settledAt = starts[0]?.span ?? [0, 0];
  const transformLookup = (id: string): MappedTransform | undefined => g.work.deferredTransforms.get(id);
  const seenExtra = new Set(definitions.map(d => `${d.declaration.module}#${d.declaration.span[0]}:${d.declaration.span[1]}`));
  let collectedInstCount = g.work.instances.size;
  for (let pass = 0; pass < 16; pass++) {
    const prevValues = g.outputs.valueStarts.length;
    const prevInstances = g.work.instances.size;
    applications = settleDeclarations({ definitions, values, applications }, records,
      (_where, error) => refuseGraphAt(settledAt, error), transformLookup);
    const byKey = new Map<string, TypeDefinition>();
    for (const d of definitions) byKey.set(definitionKey(d.declaration), d);
    const answerRecords: SettleRecords = {
      record: (id: DeclarationIdentity): boolean => records.has(definitionKey(id)),
      definition: (id: DeclarationIdentity, _fail: (message: string) => never): TypeDefinition | undefined => byKey.get(definitionKey(id)),
      transform: transformLookup,
    };
    for (const entry of g.work.pendingComputedAnswers) {
      const current = entry.result;
      if (!current.ok) continue;
      try {
        entry.result = { ok: true, value: settleTerm(current.value, answerRecords, "the source", (_w, error) => { throw error; }) };
      } catch (error) {
        if (error instanceof DeclarationError) throw error;
        entry.result = { ok: false, refused: refusalAt(entry.span, error) };
      }
    }
    for (const entry of g.work.pendingTermAnswers) {
      if (entry.failed) continue;
      try {
        const nextTerms: TypeTerm[] = [];
        for (const t of entry.terms) nextTerms.push(settleTerm(t, answerRecords, "the source", (_w, error) => { throw error; }));
        entry.terms = nextTerms;
      } catch (error) {
        if (error instanceof DeclarationError) throw error;
        entry.failed = true;
        entry.refuse(refusalAt(entry.span, error));
      }
    }
    if (mergedInstantiatedCount < g.work.instantiatedApplications.length) {
      applications = [...applications, ...g.work.instantiatedApplications.slice(mergedInstantiatedCount)];
      mergedInstantiatedCount = g.work.instantiatedApplications.length;
    }
    if (g.outputs.valueStarts.length === prevValues && g.work.instances.size === prevInstances) break;
    const extraDefs: TypeDefinition[] = [];
    collectFrom(g.outputs.valueStarts.slice(prevValues).map(node => ({ node, span: settledAt })), seenExtra, extraDefs, collectionContext);
    collectedInstCount = collectInstances(g.work.instances, collectedInstCount, seenExtra, extraDefs, collectionContext);
    definitions.push(...extraDefs);
  }
  if (g.work.pendingFunctionRequires.size > 0) {
    const byKey = new Map<string, TypeDefinition>();
    for (const d of definitions) byKey.set(definitionKey(d.declaration), d);
    const finalRecords: NamedRecords = {
      record: (id: DeclarationIdentity): Effects<{}, boolean> => records.has(definitionKey(id)),
      definition: (id: DeclarationIdentity, _fail: (message: string) => never): Effects<{ values: "any"; spines: "grow" }, TypeDefinition | undefined> => byKey.get(definitionKey(id)),
      transform: transformLookup,
    };
    const resolvedEffects = new Map<CallEffect, CallEffect>();
    const attachRequires = (term: TypeTerm): Effects<{ values: "any"; spines: "grow" }, TypeTerm> => {
      const mapped = mapTypeParts(term, attachRequires);
      if (mapped.k !== "function") return mapped;
      const cached = resolvedEffects.get(mapped.effect);
      if (cached !== undefined) return { ...mapped, effect: cached };
      const pending = g.work.pendingFunctionRequires.get(mapped.effect);
      if (pending === undefined) return mapped;
      const paramTypes = pending.hasReceiver ? [mapped.receiver ?? undefined, ...mapped.params] : mapped.params;
      const namedParams: { name: string; type: TypeTerm | undefined }[] = [];
      for (let i = 0; i < pending.paramNames.length; i++) {
        const pname = pending.paramNames[i];
        if (pname !== undefined) namedParams.push({ name: pname, type: paramTypes[i] });
      }
      const pre = elaboratePreconditionWithRecords(finalRecords, pending.clauses, namedParams, pending.hasReceiver);
      if (typeof pre === "string") return refuseGraphAt(pending.span, Error(`${pre} in ${pending.what}`));
      const updated = withConditions(mapped.effect, pre, []);
      resolvedEffects.set(mapped.effect, updated);
      return { ...mapped, effect: updated };
    };
    for (let i = 0; i < definitions.length; i++) {
      const d = definitions[i];
      if (!d) continue;
      definitions[i] = { ...d, bases: d.bases.map(attachRequires), expression: d.expression && attachRequires(d.expression) };
    }
    for (let i = 0; i < values.length; i++) {
      const v = values[i];
      if (!v) continue;
      values[i] = { ...v, typeParams: v.typeParams.map(tp => ({ ...tp, bound: tp.bound && attachRequires(tp.bound) })),
        type: attachRequires(v.type) };
    }
    applications = applications.map(a => ({ ...a, args: a.args.map(attachRequires),
      bounds: a.bounds.map(b => b && attachRequires(b)) }));
    for (let i = 0; i < g.outputs.externalTypes.length; i++) {
      const ext = g.outputs.externalTypes[i];
      if (ext) g.outputs.externalTypes[i] = { ...ext, type: attachRequires(ext.type) };
    }
    for (const entry of g.work.pendingComputedAnswers) {
      if (entry.result.ok) entry.result = { ok: true, value: attachRequires(entry.result.value) };
    }
    for (const entry of g.work.pendingTermAnswers) {
      if (!entry.failed) entry.terms = entry.terms.map(attachRequires);
    }
  }
  for (const entry of g.work.pendingComputedAnswers) typeAnswers.computedType?.(entry.span, entry.result);
  for (const entry of g.work.pendingTermAnswers) {
    if (!entry.failed) entry.deliver(entry.terms);
  }
  if (g.work.computedMethodOwners.size) {
    const checkPolarity = (term: TypeTerm, positive: boolean, where: string, seen: Set<string>): void => {
      if (term.k === "reference") {
        const k = definitionKey(term.reference.target);
        if (!positive && g.work.computedMethodOwners.has(k))
          throw Error(`${where} accepts ${term.reference.name} (which has a call-site-instantiated generic method) in a contravariant position`);
        if (!seen.has(`${k}:${positive}`)) {
          seen.add(`${k}:${positive}`);
          const def = definitions.find(d => definitionKey(d.declaration) === k);
          if (def?.expression) checkPolarity(substitute(def.expression, term.args), positive, where, seen);
        }
        return;
      }
      if (term.k === "function" || term.k === "constructor") {
        for (const p of term.params) checkPolarity(p, !positive, where, seen);
        if (term.rest) checkPolarity(term.rest, !positive, where, seen);
        checkPolarity(term.result, positive, where, seen);
        return;
      }
      for (const part of typeParts(term)) checkPolarity(part, positive, where, seen);
    };
    for (const ext of g.outputs.externalTypes) checkPolarity(ext.type, true, ext.what, new Set());
    const checkClientClasses = (n: Node): void => {
      if (ts.isClassDeclaration(n)) {
        for (const clause of n.heritageClauses ?? []) {
          for (const expr of clause.types) {
            if (ts.isIdentifier(expr.expression)) {
              const decls = graphTypeDeclarationsOf(g, expr.expression).filter(isTypeDeclaration);
              if (decls.length) {
                const id = graphIdentityOf(g, graphDeclarationOf(g, decls, expr.expression.text));
                if (g.work.computedMethodOwners.has(definitionKey(id)))
                  refuseGraphAt([expr.getStart(client), expr.end], Error(`a class cannot extend or implement ${id.name}, which has a call-site-instantiated generic method`));
              }
            }
          }
        }
      }
      n.forEachChild(checkClientClasses);
    };
    checkClientClasses(client);
  }
  externalStatements(g.outputs.externalTypes, definitions, g.work.statedDefinitions, g.work.programClasses);
  externalPreconditions(g.outputs.externalTypes, definitions);
  const clientModule = idOf(client);
  const trustedValues = promisedValues(values);
  const localInstances = new Set([...g.work.instances.values()].filter(i => idOf(i.node.getSourceFile()) === clientModule).map(i => i.identity.module));
  const trustedDefinitions = promisedDefinitions(definitions, clientModule, localInstances);
  if (observations.familySelected) observations.familySelected(graphScan(g));
  return finalizeDeclarations(roots.map(r => r.root), trustedDefinitions, trustedValues, symbols, applications, settledAt);
}

/** The specifier of a primitive wrapper's prototype: the built-ins', which no
 * import names. */
const prototypeSpecifier = "prototype";
/** The specifier of a global value's binding: no import names it. */
const globalSpecifier = "global";
/** The specifier of an ambient declaration's binding, `declare function f`:
 * the client states the value's type and nothing defines it. */
const ambientSpecifier = "ambient";

/** The combined host-family tag selection across `files` in one configured
 * project (HOST-FAMILIES.md, "The run's selection"), including each file's
 * transitive value-imported program files so every run sharing this selection
 * sees every tag its closure names. */
export function scanFamilySelection(files: readonly string[], tsconfigPath?: string): Map<string, readonly TagValue[]> {
  const first = files[0];
  if (first === undefined) return new Map<string, readonly TagValue[]>();
  const clientFile = resolve(first);
  return withProject(clientFile, tsconfigPath, (checker, client, root, program, probeProgram, exactOptional) => {
    const g = createGraphState(checker, client, root, program, probeProgram, exactOptional, declarationServices({}), clientFile);
    const seen = new Set<SourceFile>();
    const all: SourceFile[] = [];
    for (const file of files) {
      const sf = program.getSourceFile(resolve(file));
      if (!sf) continue;
      for (const reachable of graphProgramClosureFrom(g, sf)) {
        if (!seen.has(reachable)) {
          seen.add(reachable);
          all.push(reachable);
        }
      }
    }
    return graphScanSelection(g, all);
  });
}

/** The errors TypeScript reports in `file` itself, in its configured project:
 * what attributes a failed search to code TypeScript refuses too. Display
 * only; never a premise of acceptance. */
export function clientErrors(file: string, tsconfigPath?: string): SeenDiagnostic[] {
  const clientFile = resolve(file);
  return withProject(clientFile, tsconfigPath, (_checker, client, _root, program) =>
    [...program.getSyntacticDiagnostics(client.fileName), ...program.getSemanticDiagnostics(client.fileName)]
      .filter(d => d.category === DiagnosticCategory.Error)
      .map(d => ({ file: client.fileName, client: true, pos: [d.pos, d.end],
        start: client.getLineAndCharacterOfPosition(d.pos),
        end: client.getLineAndCharacterOfPosition(d.end), text: d.text })));
}

