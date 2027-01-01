/** Global value and `import.meta` selection against the reviewed standard
 * library and host global specs. */
import { SymbolFlags, TypeFlags, type Checker, type Signature, type Symbol as CompilerSymbol, type Type } from "typescript/unstable/sync";
import * as ts from "typescript/unstable/ast";
import type { Identifier, Node, SourceFile, TypeNode } from "typescript/unstable/ast";
import type { Span } from "./span.mts";
import { isTypeAlias, nameOf, namedAccess } from "./syntax.mts";
import { oneTerm, optionalTerm, overloadTerm, signature, signatures, typeTerm, type TermScope } from "./type-term.mts";
import { type CollectionKind } from "./array-prototype.mts";
import { freezeName } from "./intrinsics.mts";
import { globalEntry, globalOrigins, importMetaName, type GlobalEntry, type Stated } from "./library-globals.mts";
import { dataViewMethodNames, dataViewPropertyNames, definitions as typeDefinitions } from "./library-types.mts";
import type { DeclarationIdentity, TypeDefinition, TypeTerm, ValueRoot } from "./declaration-types.mts";
import { footprintEffect, emptyFootprint, ordinaryEffect, type CallEffect } from "./type-graph.mts";
import { termText } from "./named-record.mts";
import { assertNoBypassedAnnotations } from "./bound-annotations.mts";
import { declarationError, declarationOrigin, reviewedText, type FunctionTerm, type TypeDeclaration } from "./declaration-core.mts";
import { attachClassification, discouraged, discouragedMessage, type DiscouragedCode } from "./refusal-classification.mts";

export type SelectionContext = {
  lookup: (identifier: Identifier, what: string) => TypeDeclaration;
  identityOf: (file: SourceFile) => string;
  /** Whether a file is the standard library's (`moduleIds`). */
  libraryFile: (file: SourceFile) => boolean;
  clean: (node: Node, what: string) => void;
  valueScope: (node: Node, what: string) => TermScope;
  partners: Map<TypeDeclaration, readonly TypeDeclaration[]>;
  /** The audited library spec a standard library global is read through. */
  spec: readonly GlobalEntry[];
  /** Told each call the library spec reads as a test of the calculus. */
  test: (span: Span, test: NonNullable<GlobalEntry["test"]>) => void;
  /** Told each call the library spec reads as a call of an intrinsic. */
  intrinsic: (span: Span, name: string) => void;
  /** Told each call the library spec reads as the global's construct. */
  construct: (span: Span) => void;
  receiverApply: (span: Span) => void;
  /** Told each tagged template whose tag the library spec reads as `String.raw`
   * (`GlobalEntry.templateTag`), by the tagged template's span. */
  rawTemplate: (span: Span) => void;
  /** Given each declaration a read entry's statement names that no library
   * declares (`GlobalEntry.definitions`). */
  define: (definition: TypeDefinition) => void;
  /** A standard library interface applied to `args`, for a statement that
   * names one (`new Set<T>()` gives a `Set<T>`). */
  library: (name: string, args: TypeTerm[]) => TypeTerm;
  /** A host collection's reading view at `args`, for a statement that
   * takes one (`new Set<T>(s)` of a `Set`). */
  view: (kind: CollectionKind, args: TypeTerm[]) => TypeTerm;
  /** A host collection's native iterator at `element`, for a statement that
   * takes one (`Array.from(map.values())`). */
  iterator: (element: TypeTerm) => TypeTerm;
  /** Told each matched global contract entry and its declaring file path. */
  onEntry?: (entry: GlobalEntry, declFile: string) => void;
};

/** Whether a reference is written: an assignment's target or an update's
 * operand. */
function isWritten(use: ts.Expression): boolean {
  const parent = use.parent;
  if (!parent) return false;
  if (ts.isBinaryExpression(parent) && parent.left === use)
    return parent.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
      parent.operatorToken.kind <= ts.SyntaxKind.LastAssignment;
  return (ts.isPrefixUnaryExpression(parent) || ts.isPostfixUnaryExpression(parent)) &&
    (parent.operator === ts.SyntaxKind.PlusPlusToken || parent.operator === ts.SyntaxKind.MinusMinusToken);
}

/** Whether a call's arguments fit a single stated signature's arity and rest
 * parameter. */
function argumentsFitStated(call: ts.CallExpression, stated: Stated): boolean {
  if (stated.rest)
    return !call.arguments.slice(0, stated.params.length).some(ts.isSpreadElement);
  return call.arguments.length <= stated.params.length && !call.arguments.some(ts.isSpreadElement);
}

/** A call at a stated signature passes no argument past its parameters but
 * to its rest, the only one a spread may reach. */
function boundedArguments(call: ts.CallExpression, stated: Stated, what: string): void {
  if (stated.rest) {
    if (call.arguments.slice(0, stated.params.length).some(ts.isSpreadElement))
      throw Error(`${what} is read with spreads past its ${stated.params.length} parameter(s) only`);
    return;
  }
  if (call.arguments.length > stated.params.length || call.arguments.some(ts.isSpreadElement))
    throw Error(`${what} is read with at most ${stated.params.length} argument(s)`);
}

/**
 * A global variable, such as Node's `process` or the standard library's
 * `BigInt`, read at the members and call signatures the client's references
 * `uses` select (SOURCE-CONTRACTS.md, "Imported, ambient and global values"
 * and "Library globals"). Every
 * reference must read a member by name, `process.m`, or be called,
 * `BigInt(v)`. TypeScript resolves the member on the interface the variable
 * is annotated with, through its heritage and merged declarations, and a
 * call to one of that interface's call signatures. An interface of the same
 * name, `interface BigInt` beside `declare var BigInt`, is the name's type
 * meaning, which a value reference does not denote. The definition, keyed by
 * the variable's first declaration, is an object with one member per name
 * read, and the call signatures the client's calls resolve to:
 *
 * - a method is the overloads TypeScript resolves the client's calls to,
 *   each a host-relative member (so its reference must be called), and a
 *   `this` result is the definition itself, the host;
 * - a property is its signature as declared, read like any declaration's;
 * - a call signature is read as a method's is, with no receiver;
 * - a reference read as a value, `xs.filter(Boolean)`, selects every call
 *   signature, since whoever receives the value may call it at any; a
 *   standard library global only where the library spec states each for a value.
 *
 * Leaving the other members and signatures out gives a supertype of the
 * declared type, since methods are host-relative; nothing else about the
 * members read changes. A member inherited from a generic interface, and a
 * generic, optional or `this`-typed method or call signature, are refused.
 * A global the standard library declares is read only through the reviewed
 * library spec (`library-globals.mts`): each signature read must be listed, and a
 * parameter at which the host would run the client's code is stated at what
 * it accepts without running any.
 *
 * A global the client only constructs, `new Array<T>()`, is instead its
 * construct signatures, as a class value is: each the library spec's statement of
 * it, or, outside the standard library, as declared. A global read only
 * through tests, `Array.isArray(e)`, is no value at all (null).
 */

/** A namespace declaring only types, directly or in namespaces of its own:
 * TypeScript makes no value of it, so in a value position the name means
 * only its other declarations (`console`, a variable and a namespace of
 * interfaces). */
function typesOnly(node: Node): boolean {
  if (!ts.isModuleDeclaration(node) || !node.body) return false;
  const body = node.body;
  return ts.isModuleBlock(body)
    ? body.statements.every(s => ts.isInterfaceDeclaration(s) || isTypeAlias(s) || typesOnly(s))
    : typesOnly(body);
}

/** A global declared as a namespace alone (`declare namespace Reflect`),
 * whose functions are no annotated variable's members: each use calls one,
 * `Reflect.ownKeys(o)`, and each call's overload, matched by its exact text
 * to an entry of the audited library spec, is a call of the intrinsic the entry
 * names, which states its step; any other use or overload is refused. The
 * namespace is read as no value. */
function globalNamespace(checker: Checker, name: string, uses: readonly Identifier[],
    namespaces: readonly ts.ModuleDeclaration[], context: SelectionContext): { definition: TypeDefinition } {
  const spanOf = (node: Node): Span => [node.getStart(node.getSourceFile()), node.end];
  for (const use of uses) {
    const access = use.parent;
    const call = access.parent;
    // `new N.C(…)` of a constant of the namespace whose type's construct
    // signature an entry lists by its exact text (`new Intl.Segmenter(…)`):
    // a call of the intrinsic the entry names, which states the same steps.
    if (ts.isPropertyAccessExpression(access) && access.expression === use && !access.questionDotToken &&
        ts.isIdentifier(access.name) && call && ts.isNewExpression(call) && call.expression === access &&
        !(call.arguments ?? []).some(ts.isSpreadElement)) {
      const what = `new ${name}.${access.name.text}(…)`;
      const resolved = checker.getResolvedSignature(call)?.declaration?.resolve();
      const literal = resolved && ts.isConstructSignatureDeclaration(resolved) ? resolved.parent : undefined;
      const variable = literal && ts.isTypeLiteralNode(literal) ? literal.parent : undefined;
      const statement = variable && ts.isVariableDeclaration(variable) ? variable.parent?.parent : undefined;
      const declared = (statement && ts.isVariableStatement(statement) &&
        namespaces.some(n => n.body && ts.isModuleBlock(n.body) && n.body.statements.includes(statement))) ||
        (literal && ts.isInterfaceDeclaration(literal) && namespaces.some(n =>
          n.body && ts.isModuleBlock(n.body) && n.body.statements.includes(literal)));
      if (!resolved || !declared)
        throw declarationError(spanOf(call), `TypeScript resolves ${what} to no construct signature of a constant ${name} declares`);
      const text = resolved.getText(resolved.getSourceFile()).trim();
      const entry = globalEntry(context.spec, name, access.name.text, signature => signature === text,
        declarationOrigin(resolved.getSourceFile(), context.libraryFile));
      if (!entry || !entry.intrinsic)
        throw declarationError(spanOf(call), `${what} is not in the audited library-globals spec: ${reviewedText(text)}`);
      assertNoBypassedAnnotations([resolved, variable, statement], what, entry.meta ? `${entry.meta.file}:${entry.meta.line}` : undefined);
      const intrinsic = entry.intrinsic;
      for (const definition of entry.definitions ?? []) context.define(definition);
      context.intrinsic(spanOf(call), intrinsic);
      continue;
    }
    if (!ts.isPropertyAccessExpression(access) || access.expression !== use || access.questionDotToken ||
        !ts.isIdentifier(access.name) || !call || !ts.isCallExpression(call) || call.expression !== access ||
        call.questionDotToken || call.arguments.some(ts.isSpreadElement))
      throw Error(`the global namespace ${name} is read only by calling its functions, without spreads`);
    const what = `${name}.${access.name.text}(…)`;
    const resolved = checker.getResolvedSignature(call)?.declaration?.resolve();
    const overload = resolved && ts.isFunctionDeclaration(resolved) && !resolved.body &&
      namespaces.some(n => n.body && ts.isModuleBlock(n.body) && n.body.statements.includes(resolved)) ? resolved : null;
    if (!overload) throw Error(`TypeScript resolves the call of ${what} to no function ${name} declares`);
    const text = overload.getText(overload.getSourceFile()).trim();
    const entry = globalEntry(context.spec, name, access.name.text, signature => signature === text,
      declarationOrigin(overload.getSourceFile(), context.libraryFile));
    if (entry?.receiverApply) {
      assertNoBypassedAnnotations([overload], what, entry.meta ? `${entry.meta.file}:${entry.meta.line}` : undefined);
      if (call.arguments.length !== 3)
        throw Error(`${what} requires a target, receiver and argument list`);
      context.receiverApply(spanOf(call));
      continue;
    }
    if (!entry?.intrinsic) throw Error(`${what} is not in the audited library-globals spec: ${reviewedText(text)}`);
    assertNoBypassedAnnotations([overload], what, entry.meta ? `${entry.meta.file}:${entry.meta.line}` : undefined);
    context.intrinsic(spanOf(call), entry.intrinsic);
  }
  const [declaration] = namespaces;
  if (!declaration) throw Error(`the global namespace ${name} has no declaration`);
  const source = declaration.getSourceFile();
  return { definition: { declaration: { module: context.identityOf(source), name,
    span: [declaration.getStart(source), declaration.end] }, parameters: [], bases: [],
    expression: { k: "object", fields: [], stringIndex: null, calls: [], span: spanOf(declaration) } } };
}

/** A global function, its overloads declared without bodies: its value's
 * call signatures, each overload a call resolves to. Its implementation is
 * outside what is verified, wherever the declaration lies (the standard
 * library, an installed package, a declaration file of the project): each
 * overload a call resolves to is read through the audited library spec, an
 * entry listing it with exactly the text reviewed, an augmentation's
 * included; any other is refused. The function is only called. */
function globalFunction(checker: Checker, name: string, uses: readonly Identifier[],
    overloads: readonly ts.FunctionDeclaration[], context: SelectionContext): { definition: TypeDefinition } {
  const spanOf = (node: Node): Span => [node.getStart(node.getSourceFile()), node.end];
  const where = (node: Node) => `${context.identityOf(node.getSourceFile())}#${name}`;
  const what = `${name}(…)`;
  const chosen = new Map<ts.FunctionDeclaration, ts.CallExpression[]>();
  for (const use of uses) {
    const call = use.parent;
    if (!ts.isCallExpression(call) || call.expression !== use || call.questionDotToken)
      throw Error(`the global function ${name} is only called`);
    const resolved = checker.getResolvedSignature(call)?.declaration?.resolve();
    const overload = overloads.find(o => resolved && o.pos === resolved.pos && o.end === resolved.end &&
      o.getSourceFile().fileName === resolved.getSourceFile().fileName);
    if (!overload) throw Error(`TypeScript resolves the call of ${name} to no overload it declares`);
    chosen.set(overload, [...chosen.get(overload) ?? [], call]);
  }
  const calls = [...chosen].flatMap(([overload, calls]): FunctionTerm[] => {
    const at = spanOf(overload);
    // The declaration matched to an entry by its exact text.
    const declared = overload.getText(overload.getSourceFile());
    const text = reviewedText(declared);
    const declOrigin = declarationOrigin(overload.getSourceFile(), context.libraryFile);
    const entry = globalEntry(context.spec, name, undefined, signature => signature === declared, declOrigin);
    if (!entry) {
      const candidate = context.spec.find(e => e.global === name && e.member === undefined && (e.origin ?? "library") === declOrigin && e.meta !== undefined);
      if (candidate?.meta !== undefined) {
        throw Error(`${candidate.meta.file}:${candidate.meta.line}: ${what} declaration no longer matches @reviewed pin: expected ${JSON.stringify(candidate.signature)}, found ${JSON.stringify(text)}; re-audit and update the contract`);
      }
      throw Error(`${what} is not in the audited library-globals spec: ${text}`);
    }
    assertNoBypassedAnnotations([overload], what, entry.meta ? `${entry.meta.file}:${entry.meta.line}` : undefined);
    context.onEntry?.(entry, overload.getSourceFile().fileName);
    for (const definition of entry.definitions ?? []) context.define(definition);
    if (overload.typeParameters?.length && !entry.stated) throw Error(`${what} is generic`);
    if (entry && (entry.test || entry.intrinsic || entry.construct || entry.value || entry.admit))
      throw Error(`${what} is reviewed in a form a global function does not take`);
    if (entry.forms) throw Error(`${what} states several forms`);
    const written = entry.stated;
    const stated = typeof written === "function" ? written(context.library, context.view, context.iterator) : written;
    if (stated) {
      if (stated.binders.length) throw Error(`${what} is stated with binders`);
      for (const call of calls) boundedArguments(call, stated, what);
      return [{ k: "function", effect: entry?.effect ?? ordinaryEffect, receiver: null, params: stated.params,
        rest: stated.rest ?? null, result: stated.result, span: at }];
    }
    context.clean(overload, where(overload));
    return signatures(context.valueScope(overload, what), overload.parameters, overload.type, overload, at)
      .map(form => {
        if (form.receiver) throw Error(`${what} states its receiver`);
        return { ...form, effect: entry?.effect ?? form.effect };
      });
  });
  const [declaration] = overloads;
  if (!declaration) throw Error(`the global function ${name} has no declaration`);
  const source = declaration.getSourceFile();
  return { definition: { declaration: { module: context.identityOf(source), name,
    span: [declaration.getStart(source), declaration.end] }, parameters: [], bases: [],
    expression: { k: "object", fields: [], stringIndex: null, calls, span: spanOf(uses[0] ?? declaration) } } };
}



/** The read of `href` written directly on `made`, a construct or a call
 * (`new URL(…).href`, `pathToFileURL(p).href`), where that read is a plain
 * read: no optional chain, no assignment, update or `delete` of it, no
 * call of it. Null otherwise. */
export function hrefRead(made: Node): ts.PropertyAccessExpression | null {
  const access = made.parent;
  if (!access || !ts.isPropertyAccessExpression(access) || access.expression !== made || access.questionDotToken ||
      !ts.isIdentifier(access.name) || access.name.text !== "href")
    return null;
  const user = access.parent;
  if (!user) return access;
  if (ts.isBinaryExpression(user) && user.left === access &&
      user.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && user.operatorToken.kind <= ts.SyntaxKind.LastAssignment)
    return null;
  if ((ts.isPrefixUnaryExpression(user) || ts.isPostfixUnaryExpression(user)) &&
      (user.operator === ts.SyntaxKind.PlusPlusToken || user.operator === ts.SyntaxKind.MinusMinusToken))
    return null;
  if (ts.isDeleteExpression(user) || (ts.isCallExpression(user) && user.expression === access)) return null;
  return access;
}

/** The call of `fill` written directly on `made`, `new Array<T>(n).fill(v)`:
 * a plain read of `fill` on the construct itself, through any parentheses
 * (no optional chain at the read or the call), called with one argument,
 * no spread and no type argument, which TypeScript resolves to the standard
 * library's `fill` of `Array<T>`, exactly as reviewed. Null otherwise. */
function fillCall(checker: Checker, made: ts.NewExpression, libraryFile: (file: SourceFile) => boolean):
    ts.CallExpression | null {
  let read: Node = made;
  while (read.parent && ts.isParenthesizedExpression(read.parent)) read = read.parent;
  const access = read.parent;
  if (!access || !ts.isPropertyAccessExpression(access) || access.expression !== read || access.questionDotToken ||
      !ts.isIdentifier(access.name) || access.name.text !== "fill")
    return null;
  let called: Node = access;
  while (called.parent && ts.isParenthesizedExpression(called.parent)) called = called.parent;
  const call = called.parent;
  if (!call || !ts.isCallExpression(call) || call.expression !== called || call.questionDotToken ||
      call.typeArguments?.length || call.arguments.length !== 1 || call.arguments.some(ts.isSpreadElement))
    return null;
  const resolved = checker.getResolvedSignature(call)?.declaration?.resolve();
  if (!resolved || !ts.isMethodSignatureDeclaration(resolved)) return null;
  const owner = resolved.parent;
  const source = resolved.getSourceFile();
  if (!ts.isInterfaceDeclaration(owner) || owner.name.text !== "Array" || !libraryFile(source) ||
      resolved.getText(source).trim() !== "fill(value: T, start?: number, end?: number): this;")
    return null;
  return call;
}

/** The read `?.value` written directly on `call`, where it initializes a
 * `const`, unannotated (TypeScript's `any`) or annotated `unknown`, that no
 * export names and whose every reference in the file is the operand of
 * `typeof … === "string"` or `!==`, either side, or a read TypeScript types
 * `string` (`GlobalEntry.ownString`), which at such a declared type only a
 * narrowing by those tests gives. Null otherwise: a shorthand property or
 * an export specifier naming the constant, or any other reference. A
 * reference of a parenthesized operand counts as another reference. */
function ownStringRead(checker: Checker, call: ts.CallExpression): ts.PropertyAccessExpression | null {
  const access = call.parent;
  if (!access || !ts.isPropertyAccessExpression(access) || access.expression !== call || !access.questionDotToken ||
      !ts.isIdentifier(access.name) || access.name.text !== "value")
    return null;
  const declaration = access.parent;
  const list = declaration?.parent;
  const statement = list?.parent;
  if (!declaration || !ts.isVariableDeclaration(declaration) || declaration.initializer !== access ||
      !ts.isIdentifier(declaration.name) || (declaration.type && declaration.type.kind !== ts.SyntaxKind.UnknownKeyword) ||
      !list || !ts.isVariableDeclarationList(list) ||
      !(list.flags & ts.NodeFlags.Const) || !statement || !ts.isVariableStatement(statement) ||
      statement.modifiers?.some(m => m.kind === ts.SyntaxKind.ExportKeyword))
    return null;
  const name = declaration.name;
  const symbol = checker.getSymbolAtLocation(name);
  if (!symbol) return null;
  const stringTest = (reference: Node): boolean => {
    const test = reference.parent;
    const comparison = test?.parent;
    if (!test || !ts.isTypeOfExpression(test) || test.expression !== reference || !comparison ||
        !ts.isBinaryExpression(comparison) ||
        (comparison.operatorToken.kind !== ts.SyntaxKind.EqualsEqualsEqualsToken &&
         comparison.operatorToken.kind !== ts.SyntaxKind.ExclamationEqualsEqualsToken))
      return false;
    const other = comparison.left === test ? comparison.right : comparison.left;
    return ts.isStringLiteral(other) && other.text === "string";
  };
  let admitted = true;
  const visit = (node: Node): void => {
    if (!admitted) return;
    if (ts.isIdentifier(node) && node !== name && node.text === name.text) {
      const parent = node.parent;
      if (parent && (ts.isShorthandPropertyAssignment(parent) || ts.isExportSpecifier(parent))) admitted = false;
      else if (checker.getSymbolAtLocation(node)?.id === symbol.id && !stringTest(node)) {
        const type = checker.getTypeAtLocation(node);
        if (!type || !(type.flags & TypeFlags.String)) admitted = false;
      }
    }
    node.forEachChild(visit);
  };
  visit(call.getSourceFile());
  return admitted ? access : null;
}

/** The inner `new ArrayBuffer(n)` of an unescaped local private `DataView`:
 * a non-top-level `const view = new DataView(new ArrayBuffer(n), ...)` where
 * `view` is an unannotated `const` identifier whose every reference in the
 * file is either a direct non-optional call of a stated `DataView` method
 * (`get*`/`set*`) or a non-optional read of `byteLength`/`byteOffset`.
 * No other reference or typed array can share that `ArrayBuffer`, so the
 * `DataView`'s writes cannot mutate any modeled view spine. Null otherwise. */
function privateDataViewBuffer(checker: Checker, made: ts.NewExpression,
    libraryFile: (file: SourceFile) => boolean): ts.NewExpression | null {
  const args = made.arguments;
  if (!args || args.length < 1 || args.length > 3 || args.some(ts.isSpreadElement)) return null;
  let firstArg: Node | undefined = args[0];
  while (firstArg && ts.isParenthesizedExpression(firstArg)) firstArg = firstArg.expression;
  if (!firstArg || !ts.isNewExpression(firstArg) || !ts.isIdentifier(firstArg.expression) ||
      !firstArg.arguments || firstArg.arguments.length !== 1 || firstArg.arguments.some(ts.isSpreadElement))
    return null;
  const bufDecls = (checker.getSymbolAtLocation(firstArg.expression)?.declarations ?? []).map(d => d.resolve());
  const bufVars = bufDecls.filter((d): d is ts.VariableDeclaration =>
    !!d && ts.isVariableDeclaration(d) && !!d.type && ts.isIdentifier(d.name));
  const [bufDecl] = bufVars;
  if (!bufDecl || bufVars.length !== 1 || !libraryFile(bufDecl.getSourceFile()) ||
      bufDecl.getText(bufDecl.getSourceFile()).trim() !== "ArrayBuffer: ArrayBufferConstructor" ||
      bufDecls.some(d => !d || (!ts.isInterfaceDeclaration(d) && !typesOnly(d) && d !== bufDecl)))
    return null;
  let init: Node = made;
  while (init.parent && ts.isParenthesizedExpression(init.parent)) init = init.parent;
  const declaration = init.parent;
  const list = declaration?.parent;
  const statement = list?.parent;
  if (!declaration || !ts.isVariableDeclaration(declaration) || declaration.initializer !== init ||
      !ts.isIdentifier(declaration.name) || declaration.type ||
      !list || !ts.isVariableDeclarationList(list) ||
      !(list.flags & ts.NodeFlags.Const) || !statement || !ts.isVariableStatement(statement) ||
      !statement.parent || ts.isSourceFile(statement.parent) ||
      statement.modifiers?.some(m => m.kind === ts.SyntaxKind.ExportKeyword))
    return null;
  const name = declaration.name;
  const symbol = checker.getSymbolAtLocation(name);
  if (!symbol) return null;
  let admitted = true;
  const visit = (node: Node): void => {
    if (!admitted) return;
    if (ts.isIdentifier(node) && node !== name && node.text === name.text) {
      const parent = node.parent;
      if (parent && (ts.isShorthandPropertyAssignment(parent) || ts.isExportSpecifier(parent))) admitted = false;
      else if (checker.getSymbolAtLocation(node)?.id === symbol.id) {
        if (!parent || !ts.isPropertyAccessExpression(parent) || parent.expression !== node ||
            parent.questionDotToken || !ts.isIdentifier(parent.name)) {
          admitted = false;
        } else if (dataViewMethodNames.includes(parent.name.text)) {
          const call = parent.parent;
          if (!call || !ts.isCallExpression(call) || call.expression !== parent || call.questionDotToken ||
              call.typeArguments?.length || call.arguments.some(ts.isSpreadElement))
            admitted = false;
        } else if (dataViewPropertyNames.includes(parent.name.text)) {
          const outer = parent.parent;
          if (isWritten(parent) || (outer && ts.isCallExpression(outer) && outer.expression === parent))
            admitted = false;
        } else {
          admitted = false;
        }
      }
    }
    node.forEachChild(visit);
  };
  visit(made.getSourceFile());
  return admitted ? firstArg : null;
}

export type SelectedGlobalResult =
  | { definition: TypeDefinition; construct?: never; constant?: never }
  | { construct: { declaration: DeclarationIdentity; typeParams: ValueRoot["typeParams"]; type: TypeTerm }; constant?: never }
  | { constant: { declaration: DeclarationIdentity; type: TypeTerm }; definition?: never; construct?: never }
  | null;

type ReviewedGlobalForms = { entry: GlobalEntry; forms?: Stated[] };
type ReviewedGlobalSingle = { entry: GlobalEntry; stated?: Stated };
type GlobalConstructForm = { binders: string[]; type: TypeTerm };

function globalSpanOf(node: Node): Span {
  return [node.getStart(node.getSourceFile()), node.end];
}

const missingGlobalEntryErrors = new WeakMap<object, boolean>();

function reviewedGlobalForms(context: SelectionContext, name: string, member: string | undefined,
    node: Node, what: string): ReviewedGlobalForms {
  const text = node.getText(node.getSourceFile()).trim();
  const declOrigin = declarationOrigin(node.getSourceFile(), context.libraryFile);
  const entry = globalEntry(context.spec, name, member, signature => signature === text, declOrigin);
  if (!entry) {
    const candidate = context.spec.find(e => e.global === name && e.member === member && (e.origin ?? "library") === declOrigin && e.meta !== undefined);
    if (candidate?.meta !== undefined) {
      throw Error(`${candidate.meta.file}:${candidate.meta.line}: ${what} declaration no longer matches @reviewed pin: expected ${JSON.stringify(candidate.signature)}, found ${JSON.stringify(text)}; re-audit and update the contract`);
    }
    const missing = Error(`${what} is not in the audited library-globals spec: ${text}`);
    missingGlobalEntryErrors.set(missing, true);
    throw missing;
  }
  assertNoBypassedAnnotations([node], what, entry.meta ? `${entry.meta.file}:${entry.meta.line}` : undefined);
  context.onEntry?.(entry, node.getSourceFile().fileName);
  for (const definition of entry.definitions ?? []) context.define(definition);
  const written = entry.stated;
  const listed = entry.forms;
  const stated = typeof written === "function" ? written(context.library, context.view, context.iterator) : written;
  const several = typeof listed === "function" ? listed(context.library, context.view, context.iterator) : listed;
  if (stated !== undefined && several !== undefined) throw Error(`${what} states a signature beside its forms`);
  const forms = several ?? (stated === undefined ? undefined : [stated]);
  if (forms === undefined) return { entry };
  const [first] = forms;
  if (!first) throw Error(`${what} states an empty list of forms`);
  const firstBinders = JSON.stringify(first.binders);
  for (const f of forms) {
    if (JSON.stringify(f.binders) !== firstBinders)
      throw Error(`${what} states forms under different binders`);
  }
  return { entry, forms };
}

function reviewedGlobalEntry(context: SelectionContext, name: string, member: string | undefined,
    node: Node, what: string): ReviewedGlobalSingle {
  const { entry, forms } = reviewedGlobalForms(context, name, member, node, what);
  if (forms && forms.length > 1) throw Error(`${what} states several forms, read only as construct signatures`);
  const firstForm = forms?.[0];
  if (firstForm) return { entry, stated: firstForm };
  return { entry };
}

function selectConstructedGlobal(checker: Checker, name: string, declaration: ts.VariableDeclaration,
    constructed: GlobalEntry, uses: readonly Identifier[], context: SelectionContext): SelectedGlobalResult {
  const constructedStated = constructed.stated;
  const constructedForms = constructed.forms;
  const written = typeof constructedStated === "function" ? constructedStated(context.library, context.view, context.iterator) : constructedStated;
  const listed = typeof constructedForms === "function" ? constructedForms(context.library, context.view, context.iterator) : constructedForms;
  if (written !== undefined && listed !== undefined) throw Error(`new ${name}(…) states a signature beside its forms`);
  const forms = listed ?? (written === undefined ? [] : [written]);
  if (!forms.length || forms.some(f => f.binders.length || f.rest))
    throw Error(`new ${name}(…) is reviewed with no construct form`);
  let most = 0;
  for (const f of forms) if (f.params.length > most) most = f.params.length;
  for (const definition of constructed.definitions ?? []) context.define(definition);
  for (const use of uses) {
    const parent = use.parent;
    const typeOfIntrinsic = constructed.typeOf;
    if (ts.isTypeOfExpression(parent) && typeOfIntrinsic !== undefined) {
      context.intrinsic(globalSpanOf(parent), typeOfIntrinsic);
      continue;
    }
    if (!ts.isNewExpression(parent) || parent.expression !== use)
      throw Error(`the global ${name} is only constructed`);
    if ((parent.arguments?.length ?? 0) > most || parent.arguments?.some(ts.isSpreadElement))
      throw Error(`new ${name}(…) is read with at most ${most} argument(s)`);
    const serialized = constructed.serialized;
    const read = serialized === undefined ? null : hrefRead(parent);
    if (read && serialized !== undefined) context.intrinsic(globalSpanOf(read), serialized);
    const privateView = constructed.privateView;
    const privateBuf = privateView === undefined ? null : privateDataViewBuffer(checker, parent, context.libraryFile);
    if (privateBuf && privateView !== undefined) {
      context.intrinsic(globalSpanOf(privateBuf), privateView.buffer);
      context.intrinsic(globalSpanOf(parent), privateView.view);
      context.define(typeDefinitions.privateArrayBuffer);
      context.define(typeDefinitions.privateDataView);
    }
  }
  const source = declaration.getSourceFile();
  const span: Span = [declaration.getStart(source), declaration.end];
  // Each form a construct signature, at its own effect where it states one;
  // several are the meet of their signatures, a construction selecting one.
  const types: TypeTerm[] = [];
  for (const f of forms) {
    types.push({ k: "constructor", effect: f.effect ?? constructed.effect ?? ordinaryEffect,
      params: f.params, rest: null, result: f.result, span });
  }
  const [one] = types;
  return { construct: { declaration: { module: context.identityOf(source), name, span }, typeParams: [],
    type: one !== undefined && types.length === 1 ? one : { k: "intersection", parts: types, span } } };
}

function selectConstantGlobal(name: string, declaration: ts.VariableDeclaration,
    constructed: GlobalEntry, uses: readonly Identifier[], context: SelectionContext): SelectedGlobalResult {
  const constantStated = constructed.stated;
  const written = typeof constantStated === "function" ? constantStated(context.library, context.view, context.iterator) : constantStated;
  if (!written || written.binders.length || written.params.length || written.rest || constructed.forms)
    throw Error(`the constant ${name} is reviewed with no one stated type`);
  for (const definition of constructed.definitions ?? []) context.define(definition);
  const typeOfIntrinsic = constructed.typeOf;
  for (const use of uses) {
    if (isWritten(use)) throw Error(`the global ${name} is written, which the module may not do`);
    // `typeof X` of a global some hosts do not define
    // (`GlobalEntry.typeOf`): a call of its intrinsic.
    if (ts.isTypeOfExpression(use.parent) && typeOfIntrinsic !== undefined)
      context.intrinsic(globalSpanOf(use.parent), typeOfIntrinsic);
  }
  const source = declaration.getSourceFile();
  return { constant: { declaration: { module: context.identityOf(source), name,
    span: [declaration.getStart(source), declaration.end] }, type: written.result } };
}

function resolvedSignatureAmong<T extends Node>(checker: Checker,
    call: ts.CallExpression | ts.NewExpression, candidates: readonly T[]): T | undefined {
  const resolved = checker.getResolvedSignature(call)?.declaration?.resolve();
  if (!resolved) return undefined;
  const resolvedFile = resolved.getSourceFile().fileName;
  for (const m of candidates) {
    if (m.pos === resolved.pos && m.end === resolved.end && m.getSourceFile().fileName === resolvedFile)
      return m;
  }
  return undefined;
}

function selectGlobalSignatureForms(signature: ts.MethodSignatureDeclaration | ts.CallSignatureDeclaration,
    key: string, what: string, entry: Pick<GlobalEntry, "admit" | "effect"> | undefined,
    context: SelectionContext, scopeOf: (member: Node, what: string) => TermScope): FunctionTerm[] {
  if (signature.typeParameters?.length || (ts.isMethodSignatureDeclaration(signature) &&
      (signature.postfixToken || signature.modifiers?.length)))
    throw Error(`${what} is generic, optional or modified`);
  context.clean(signature, `${context.identityOf(signature.getSourceFile())}#${key}`);
  const at = globalSpanOf(signature);
  // `this` as the result is the host: the variable, at this definition.
  const self: TypeTerm = { k: "self", span: at };
  const given = signature.type?.kind === ts.SyntaxKind.ThisType ? self : undefined;
  const raw = signatures(scopeOf(signature, what), signature.parameters, signature.type, signature, at, false, given);
  const read: FunctionTerm[] = [];
  for (const form of raw) read.push({ ...form, effect: entry?.effect ?? form.effect });
  const admit = entry?.admit;
  if (!admit) return read;
  let index = -1;
  for (let i = 0; i < signature.parameters.length; i++) {
    const p = signature.parameters[i];
    if (p && ts.isIdentifier(p.name) && p.name.text === admit.parameter) { index = i; break; }
  }
  const parameter = signature.parameters[index];
  if (!parameter || parameter.dotDotDotToken) throw Error(`${what} has no parameter ${admit.parameter}`);
  const stated: TypeTerm[] = [];
  for (const atom of admit.safe) stated.push({ k: "atom", name: atom, span: at });
  if (parameter.questionToken && !admit.safe.includes("undefined"))
    stated.push({ k: "atom", name: "undefined", span: at });
  const [only] = stated;
  const type: TypeTerm = stated.length === 1 && only ? only : { k: "union", parts: stated, span: at };
  const out: FunctionTerm[] = [];
  for (const form of read) {
    const params: TypeTerm[] = [];
    for (let i = 0; i < form.params.length; i++) {
      const p = form.params[i];
      if (p !== undefined) params.push(i === index ? type : p);
    }
    out.push({ ...form, params });
  }
  return out;
}

/** Whether `access` (`Object.prototype`) is the direct two-argument idiom
 * `Object.prototype.hasOwnProperty.call(obj, key)` without spreads or optional
 * chaining. */
function isLegacyOwnPropertyCall(access: ts.PropertyAccessExpression): boolean {
  const method = access.parent;
  if (!ts.isPropertyAccessExpression(method) || method.expression !== access || method.questionDotToken ||
      method.name.text !== "hasOwnProperty") return false;
  const apply = method.parent;
  if (!ts.isPropertyAccessExpression(apply) || apply.expression !== method || apply.questionDotToken ||
      apply.name.text !== "call") return false;
  const call = apply.parent;
  return ts.isCallExpression(call) && call.expression === apply && !call.questionDotToken &&
    call.arguments.length === 2 && !call.arguments.some(ts.isSpreadElement);
}

type GlobalMemberRefusalRule = {
  readonly global: string;
  readonly member: string;
  readonly code: DiscouragedCode;
  readonly match: (access: ts.PropertyAccessExpression) => boolean;
};

/** Declarative rules mapping unreviewed global-member accesses to discouraged
 * refusal classifications. */
const globalMemberRefusalRules: readonly GlobalMemberRefusalRule[] = [
  {
    global: "Object",
    member: "prototype",
    code: "prefer-object-has-own",
    match: isLegacyOwnPropertyCall,
  },
];

/** Attach a known refusal classification after a missing-spec global property
 * lookup fails, without changing which programs are refused. Because
 * `selectGlobalFields` groups all reads of a global member across the file, a
 * matched rule reports the matched site even if another unclassified access to
 * the same member appears earlier in the file. */
function rethrowClassifiedGlobalMemberRefusal(
    name: string,
    key: string,
    accesses: readonly ts.PropertyAccessExpression[],
    error: unknown,
): never {
  if (error !== null && typeof error === "object" && missingGlobalEntryErrors.get(error) === true) {
    for (const rule of globalMemberRefusalRules) {
      if (rule.global !== name || rule.member !== key) continue;
      for (const access of accesses) {
        if (rule.match(access)) {
          throw attachClassification(
            declarationError(globalSpanOf(access.expression), discouragedMessage(rule.code), error),
            discouraged(rule.code),
          );
        }
      }
    }
  }
  throw error;
}

type GlobalConstructRefusalRule = {
  readonly global: string;
  readonly code: DiscouragedCode;
  readonly match: (entry: GlobalEntry, signature: ts.ConstructSignatureDeclaration, expression: ts.NewExpression) => boolean;
};

/** Declarative rules mapping refused global constructs to discouraged refusal
 * classifications. */
const globalConstructRefusalRules: readonly GlobalConstructRefusalRule[] = [
  {
    global: "Array",
    code: "prefer-initialized-array",
    // Either the length-filled construct lacked `.fill(v)`, or the non-generic
    // `new Array(length)` overload received a length argument.
    match: (entry, signature, expression) =>
      entry.filled !== undefined ||
      (!signature.typeParameters?.length && expression.arguments?.length === 1 &&
        !expression.arguments.some(ts.isSpreadElement)),
  },
];

function throwClassifiedGlobalConstructRefusal(
    name: string,
    entry: GlobalEntry,
    signature: ts.ConstructSignatureDeclaration,
    expression: ts.NewExpression,
    fallback: string,
): never {
  for (const rule of globalConstructRefusalRules) {
    if (rule.global !== name) continue;
    if (rule.match(entry, signature, expression)) {
      throw attachClassification(
        declarationError(globalSpanOf(expression.expression), discouragedMessage(rule.code)),
        discouraged(rule.code),
      );
    }
  }
  throw Error(fallback);
}

type GlobalCallRefusalRule = {
  readonly global: string;
  readonly code: DiscouragedCode;
  readonly match: (signature: ts.CallSignatureDeclaration, call: ts.CallExpression) => boolean;
};

/** Declarative rules mapping refused global calls to discouraged refusal
 * classifications. */
const globalCallRefusalRules: readonly GlobalCallRefusalRule[] = [
  {
    global: "Array",
    code: "prefer-initialized-array",
    // Calling `Array(length)` or `Array<T>(length)` creates a sparse holey
    // array identically to `new Array(length)` without `.fill(v)`.
    match: (signature, call) => {
      const first = signature.parameters[0];
      return signature.parameters.length === 1 && first !== undefined && first.dotDotDotToken === undefined &&
        call.arguments.length === 1 && !call.arguments.some(ts.isSpreadElement);
    },
  },
];

function rethrowClassifiedGlobalCallRefusal(
    name: string,
    signature: ts.CallSignatureDeclaration,
    calls: readonly ts.CallExpression[],
    error: unknown,
): never {
  if (error !== null && typeof error === "object" && missingGlobalEntryErrors.get(error) === true) {
    for (const rule of globalCallRefusalRules) {
      if (rule.global !== name) continue;
      for (const call of calls) {
        if (rule.match(signature, call)) {
          throw attachClassification(
            declarationError(globalSpanOf(call.expression), discouragedMessage(rule.code), error),
            discouraged(rule.code),
          );
        }
      }
    }
  }
  throw error;
}

function selectGlobalFields(checker: Checker, name: string, first: Identifier,
    type: Type, keys: Map<string, ts.PropertyAccessExpression[]>,
    context: SelectionContext, scopeOf: (member: Node, what: string) => TermScope):
    Extract<TypeTerm, { k: "object" }>["fields"] {
  const fields: Extract<TypeTerm, { k: "object" }>["fields"] = [];
  for (const [key, accesses] of keys) {
    const what = `${name}.${key}`;
    const rawDecls = checker.getPropertyOfType(type, key)?.declarations ?? [];
    const nodes: (Node | undefined)[] = [];
    const methods: ts.MethodSignatureDeclaration[] = [];
    for (const d of rawDecls) {
      const r = d.resolve();
      nodes.push(r);
      if (r && ts.isMethodSignatureDeclaration(r)) methods.push(r);
    }
    const [property] = nodes;
    if (methods.length && methods.length === nodes.length) {
      const chosen = new Map<ts.MethodSignatureDeclaration, ts.CallExpression[]>();
      for (const access of accesses) {
        const call = access.parent;
        // `X.m\`…\`` where the library spec reads the member only as a template
        // tag (`GlobalEntry.templateTag`): the tagged template is reported,
        // and the member joins no value for it.
        if (ts.isTaggedTemplateExpression(call) && call.tag === access) {
          const [declared, ...others] = methods;
          if (!declared || others.length || reviewedGlobalForms(context, name, key, declared, what).entry.templateTag !== "raw" ||
              call.typeArguments?.length || call.questionDotToken)
            throw Error(`${what} is not read as a template tag`);
          context.rawTemplate(globalSpanOf(call));
          continue;
        }
        if (!ts.isCallExpression(call) || call.expression !== access || call.questionDotToken)
          throw Error(`the method ${what} is only called, on its host`);
        const overload = resolvedSignatureAmong(checker, call, methods);
        if (!overload) throw Error(`TypeScript resolves the call of ${what} to no overload it declares`);
        // `X.m(…)?.value` read only as a string (`GlobalEntry.ownString`):
        // a call of the intrinsic with the call's arguments, the member
        // joining no value for it.
        const ownString = reviewedGlobalForms(context, name, key, overload, what).entry.ownString;
        const read = ownString !== undefined && !call.arguments.some(ts.isSpreadElement) ? ownStringRead(checker, call) : null;
        if (read && ownString !== undefined) {
          context.intrinsic(globalSpanOf(read), ownString);
          continue;
        }
        const prev = chosen.get(overload);
        if (prev) prev.push(call);
        else chosen.set(overload, [call]);
      }
      const selected: (FunctionTerm | Extract<TypeTerm, { k: "scheme" }>)[] = [];
      for (const [overload, methodCalls] of chosen) {
        const { entry, forms: stated } = reviewedGlobalForms(context, name, key, overload, what);
        if (entry.prototypeTest) throw Error(`${what} is read only compared with ${name}.prototype`);
        if (entry.templateTag) throw Error(`${what} is read only as a template tag`);
        // A test of the calculus: each call is reported, and the member
        // joins no value.
        const entryTest = entry.test;
        if (entryTest) {
          for (const call of methodCalls) {
            const [argument, ...more] = call.arguments;
            if (!argument || more.length || ts.isSpreadElement(argument) || call.typeArguments?.length)
              throw Error(`${what} is a test of one argument`);
            context.test(globalSpanOf(call), entryTest);
          }
          continue;
        }
        // `Object.freeze` of a fresh object literal of named fields, a call
        // of `%Freeze:K%` (`freezeIntrinsic`), `K` the fields' names: no
        // other reference to the literal exists. Any other argument is
        // refused.
        if (entry.freezes) {
          for (const call of methodCalls) {
            const [argument, ...more] = call.arguments;
            let literal: Node | undefined = argument;
            while (literal && ts.isParenthesizedExpression(literal)) literal = literal.expression;
            if (!literal || more.length || !ts.isObjectLiteralExpression(literal))
              throw Error(`${what} is admitted of one object literal only, which no other reference holds`);
            const litKeys: string[] = [];
            for (const member of literal.properties) {
              const named = ts.isPropertyAssignment(member) ? member.name : ts.isShorthandPropertyAssignment(member) &&
                !member.objectAssignmentInitializer ? member.name : undefined;
              const k = named && (ts.isIdentifier(named) || ts.isStringLiteral(named)) ? named.text : undefined;
              if (k === undefined || k === "__proto__" || litKeys.includes(k))
                throw Error(`${what} is admitted of a literal of named fields only: no method, accessor, spread, ` +
                  "computed key or `__proto__`");
              litKeys.push(k);
            }
            context.intrinsic(globalSpanOf(call), freezeName(litKeys));
          }
          continue;
        }
        // A call of an intrinsic stating the same step: each call is
        // reported, with its arguments as written, and the member joins no
        // value. Explicit type arguments are TypeScript's instance of the
        // declaration; the intrinsic's is proposed and checked on its own.
        const entryIntrinsic = entry.intrinsic;
        if (entryIntrinsic) {
          for (const call of methodCalls) {
            if (call.arguments.some(ts.isSpreadElement))
              throw Error(`${what} is read as an intrinsic, called without spreads`);
            context.intrinsic(globalSpanOf(call), entryIntrinsic);
          }
          continue;
        }
        // Signatures the library spec states instead of the declared one: each
        // one's parameters bound the arguments, as for a construct. Several
        // are overloads of the one declaration, each the host's steps at the
        // arguments it states (`Array.from` of an array and of a string).
        if (stated) {
          const firstStated = stated[0];
          if (firstStated) {
            for (const call of methodCalls) {
              if (!stated.some(form => argumentsFitStated(call, form)))
                boundedArguments(call, firstStated, what);
            }
          }
          const at = globalSpanOf(overload);
          const sigs: FunctionTerm[] = [];
          for (const form of stated) {
            sigs.push({ k: "function", effect: form.effect ?? entry.effect ?? ordinaryEffect,
              receiver: { k: "self", span: at }, params: form.params, rest: form.rest ?? null, result: form.result, span: at });
          }
          // A generic statement is a scheme over its binders, which every
          // form names alike, as a generic interface method is.
          const binders = stated[0]?.binders ?? [];
          if (!binders.length) {
            for (const sig of sigs) selected.push(sig);
          } else {
            const schemeSigs: Extract<TypeTerm, { k: "scheme" }>["signatures"] = [];
            for (const sig of sigs) schemeSigs.push(sig);
            const schemeBinders: Extract<TypeTerm, { k: "scheme" }>["binders"] = [];
            for (const bName of binders) schemeBinders.push({ name: bName, bound: null, resolution: null, default: null, span: at });
            const scheme: Extract<TypeTerm, { k: "scheme" }> = { k: "scheme", signatures: schemeSigs, span: at, binders: schemeBinders };
            selected.push(scheme);
          }
          continue;
        }
        for (const form of selectGlobalSignatureForms(overload, key, what, entry, context, scopeOf)) {
          if (form.receiver) throw Error(`the method ${what} states its receiver`);
          selected.push({ ...form, receiver: { k: "self", span: form.span } satisfies TypeTerm });
        }
      }
      if (!selected.length) continue;
      const span = globalSpanOf(accesses[0] ?? first);
      // A reviewed method is readonly: neither the global nor a value its
      // methods return as the receiver (`process.on(…)`) admits replacing it.
      // Its overloads, generic ones among them, are one term.
      fields.push({ name: key, optional: false, readonly: true, span, type: overloadTerm(selected, span, what) });
    } else if (nodes.length === 1 && property && ts.isPropertySignatureDeclaration(property) && property.type &&
        !property.modifiers?.some(m => m.kind !== ts.SyntaxKind.ReadonlyKeyword)) {
      let reviewed: ReviewedGlobalSingle;
      try {
        reviewed = reviewedGlobalEntry(context, name, key, property, what);
      } catch (error) {
        rethrowClassifiedGlobalMemberRefusal(name, key, accesses, error);
      }
      const { stated: entryStated } = reviewed;
      context.clean(property, `${context.identityOf(property.getSourceFile())}#${key}`);
      // A member read at a stated contract is a readonly view: no write of
      // it is admitted.
      const optional = property.postfixToken?.kind === ts.SyntaxKind.QuestionToken;
      const propertySpan = globalSpanOf(property);
      const propertyScope = scopeOf(property, what);
      const propertyType = entryStated ? entryStated.result : typeTerm(propertyScope, property.type, property);
      fields.push({ name: key, optional,
        readonly: !!entryStated || property.modifiers?.some(m => m.kind === ts.SyntaxKind.ReadonlyKeyword) === true,
        type: optional && !entryStated && propertyScope.exactOptional === false ? optionalTerm(propertyType, propertySpan) : propertyType,
        span: propertySpan });
    } else throw Error(`${what} is not one property signature or method signatures`);
  }
  return fields;
}

function selectGlobalCalls(checker: Checker, name: string, parts: readonly TypeDeclaration[],
    calls: readonly ts.CallExpression[], valueUses: readonly Identifier[],
    context: SelectionContext, scopeOf: (member: Node, what: string) => TermScope):
    { callForms: FunctionTerm[]; calledConstructs: GlobalConstructForm[] } {
  // The call signatures the client's calls of the global resolve to, each
  // once, with the calls that chose it.
  const declared: ts.CallSignatureDeclaration[] = [];
  for (const part of parts) {
    if (!ts.isInterfaceDeclaration(part)) continue;
    for (const m of part.members) if (ts.isCallSignatureDeclaration(m)) declared.push(m);
  }
  const chosen = new Map<ts.CallSignatureDeclaration, ts.CallExpression[]>();
  for (const call of calls) {
    const signature = resolvedSignatureAmong(checker, call, declared);
    if (!signature) throw Error(`TypeScript resolves the call of ${name} to no call signature it declares`);
    const prev = chosen.get(signature);
    if (prev) prev.push(call);
    else chosen.set(signature, [call]);
  }
  // A value is every call signature: whoever receives it may call any. A
  // standard library global is read as one only where the library spec states
  // each for it (`value`).
  if (valueUses.length) {
    if (!declared.length) throw Error(`${name} is read as a value, which declares no call signature`);
    for (const signature of declared) {
      if (!reviewedGlobalEntry(context, name, undefined, signature, `${name} as a value`).entry.value)
        throw Error(`${name} is read as a value only where the library spec states its call signatures for one`);
      if (!chosen.has(signature)) chosen.set(signature, []);
    }
  }
  const what = `${name}(…)`;
  // A call the library spec reads as the global's construct, `Error(m)`: each is
  // reported, and its statement joins the construct signatures.
  const calledConstructs: GlobalConstructForm[] = [];
  const callForms: FunctionTerm[] = [];
  for (const [signature, sigCalls] of chosen) {
    let reviewed: ReviewedGlobalSingle;
    try {
      reviewed = reviewedGlobalEntry(context, name, undefined, signature, what);
    } catch (error) {
      rethrowClassifiedGlobalCallRefusal(name, signature, sigCalls, error);
    }
    const { entry, stated: entryStated } = reviewed;
    if (entry.construct) {
      if (!entryStated) throw Error(`${what} is read as a construct with no statement`);
      for (const call of sigCalls) {
        if (call.arguments.length > entryStated.params.length || call.arguments.some(ts.isSpreadElement))
          throw Error(`${what} is read with at most ${entryStated.params.length} argument(s)`);
        context.construct(globalSpanOf(call));
      }
      const type: Extract<TypeTerm, { k: "constructor" }> = { k: "constructor", effect: entry.effect ?? ordinaryEffect,
        params: entryStated.params, rest: null, result: entryStated.result, span: globalSpanOf(signature) };
      calledConstructs.push({ binders: entryStated.binders, type });
      continue;
    }
    // A call signature the library spec states instead of the declared one, as a
    // member's: its parameters bound the arguments.
    if (entryStated) {
      if (entryStated.binders.length) throw Error(`${what} is stated with binders, which a call signature cannot hold`);
      for (const call of sigCalls) boundedArguments(call, entryStated, what);
      const at = globalSpanOf(signature);
      callForms.push({ k: "function", effect: entry.effect ?? ordinaryEffect, receiver: null, params: entryStated.params,
        rest: entryStated.rest ?? null, result: entryStated.result, span: at });
      continue;
    }
    for (const form of selectGlobalSignatureForms(signature, name, what, entry, context, scopeOf)) {
      if (form.receiver) throw Error(`${what} states its receiver`);
      callForms.push(form);
    }
  }
  return { callForms, calledConstructs };
}

function selectGlobalConstructs(checker: Checker, name: string, parts: readonly TypeDeclaration[],
    constructs: readonly ts.NewExpression[], calledConstructs: readonly GlobalConstructForm[],
    context: SelectionContext, scopeOf: (member: Node, what: string) => TermScope): GlobalConstructForm[] {
  // The construct signatures the client's `new` expressions resolve to, each
  // read as the library spec states it (`stated`), or, outside the standard
  // library, as declared. A stated signature's parameters bound the
  // arguments: the host is stated only at those.
  const declaredNew: ts.ConstructSignatureDeclaration[] = [];
  for (const part of parts) {
    if (!ts.isInterfaceDeclaration(part)) continue;
    for (const m of part.members) if (ts.isConstructSignatureDeclaration(m)) declaredNew.push(m);
  }
  const built = new Map<ts.ConstructSignatureDeclaration, ts.NewExpression[]>();
  for (const expression of constructs) {
    const signature = resolvedSignatureAmong(checker, expression, declaredNew);
    if (!signature) throw Error(`TypeScript resolves \`new ${name}\` to no construct signature it declares`);
    const prev = built.get(signature);
    if (prev) prev.push(expression);
    else built.set(signature, [expression]);
  }
  const whatNew = `new ${name}(…)`;
  const constructForms: GlobalConstructForm[] = [...calledConstructs];
  for (const [signature, expressions] of built) {
    const { entry, forms: entryForms } = reviewedGlobalForms(context, name, undefined, signature, whatNew);
    const span = globalSpanOf(signature);
    // A construct of an intrinsic stating the same step, `new Promise(e)`:
    // each is reported, with its arguments as written, and joins no value.
    const entryIntrinsic = entry.intrinsic;
    if (entryIntrinsic) {
      for (const expression of expressions) {
        if (expression.arguments?.some(ts.isSpreadElement))
          throw Error(`${whatNew} is read as an intrinsic, constructed without spreads`);
        context.intrinsic(globalSpanOf(expression), entryIntrinsic);
      }
      continue;
    }
    // A construct of a length filled at once, `new Array<T>(n).fill(v)`:
    // the construct is a call of the length check at `n`, and the call of
    // `fill` a call of the filling intrinsic at it and `v`; both are
    // reported once every construct is found of that form, and join no
    // value. Any other construct of this signature is refused.
    const filled = entry.filled;
    if (filled) {
      const reads: { expression: ts.NewExpression; call: ts.CallExpression }[] = [];
      for (const expression of expressions) {
        const call = fillCall(checker, expression, context.libraryFile);
        if (!call || expression.arguments?.length !== 1 || expression.arguments.some(ts.isSpreadElement)) {
          throwClassifiedGlobalConstructRefusal(
            name, entry, signature, expression,
            `${whatNew} of a length is read only filled directly (\`${whatNew}.fill(v)\`)`,
          );
        }
        reads.push({ expression, call });
      }
      for (const { expression, call } of reads) {
        context.intrinsic(globalSpanOf(expression), filled.length);
        context.intrinsic(globalSpanOf(call), filled.fill);
      }
      continue;
    }
    if (entryForms) {
      let most = 0;
      for (const f of entryForms) if (f.params.length > most) most = f.params.length;
      for (const expression of expressions) {
        if ((expression.arguments?.length ?? 0) <= most && !expression.arguments?.some(ts.isSpreadElement)) continue;
        throwClassifiedGlobalConstructRefusal(
          name, entry, signature, expression,
          `${whatNew} is read with at most ${most} argument(s)`,
        );
      }
      for (const stated of entryForms) {
        const type: Extract<TypeTerm, { k: "constructor" }> = { k: "constructor", effect: stated.effect ?? entry.effect ?? ordinaryEffect,
          params: stated.params, rest: null, result: stated.result, span };
        constructForms.push({ binders: stated.binders, type });
      }
      continue;
    }
    if (signature.typeParameters?.length) throw Error(`${whatNew} is generic`);
    context.clean(signature, `${context.identityOf(signature.getSourceFile())}#${name}`);
    for (const form of signatures(scopeOf(signature, whatNew), signature.parameters, signature.type, signature, span, false)) {
      if (form.receiver) throw Error(`${whatNew} states its receiver`);
      const type: Extract<TypeTerm, { k: "constructor" }> = { k: "constructor", effect: form.effect, params: form.params,
        rest: form.rest, result: form.result, span };
      constructForms.push({ binders: [], type });
    }
  }
  return constructForms;
}

export function selectGlobal(checker: Checker, uses: readonly Identifier[], context: SelectionContext): SelectedGlobalResult {
  const [first] = uses;
  if (!first) throw Error("a global value without a reference");
  const name = first.text;
  const rawDecls = checker.getSymbolAtLocation(first)?.declarations ?? [];
  const declarations: (Node | undefined)[] = [];
  const functions: ts.FunctionDeclaration[] = [];
  const namespaces: ts.ModuleDeclaration[] = [];
  const variables: ts.VariableDeclaration[] = [];
  for (const d of rawDecls) {
    const r = d.resolve();
    declarations.push(r);
    if (r && ts.isFunctionDeclaration(r) && !r.body) functions.push(r);
    if (r && ts.isModuleDeclaration(r)) namespaces.push(r);
    if (r && ts.isVariableDeclaration(r) && !!r.type && ts.isIdentifier(r.name)) variables.push(r);
  }
  // A global declared as a function, `declare function parseInt(…)`, or a
  // function merged with a namespace (`setTimeout` and its `__promisify__`),
  // which is only called: the namespace's members are not read.
  if (functions.length && declarations.every(d => !!d && (ts.isFunctionDeclaration(d) || ts.isModuleDeclaration(d)))) {
    const fn = globalFunction(checker, name, uses, functions, context);
    return fn ? { definition: fn.definition } : null;
  }
  // A global declared as a namespace alone, `declare namespace Reflect`.
  if (namespaces.length && namespaces.length === declarations.length) {
    const ns = globalNamespace(checker, name, uses, namespaces, context);
    return ns ? { definition: ns.definition } : null;
  }
  const [declaration] = variables;
  if (!declaration || declarations.some(d => !d ||
      (!ts.isInterfaceDeclaration(d) && !typesOnly(d) && !variables.some(v => v === d))))
    throw Error(`the global ${name} is not an annotated variable`);
  const where = (node: Node, key: string): string => `${context.identityOf(node.getSourceFile())}#${key}`;
  for (const variable of variables) context.clean(variable, where(variable, name));
  // Every declaration of the variable comes from an origin its entries
  // admit: one from elsewhere states a value no entry reviews.
  const admitted = globalOrigins(context.spec, name);
  for (const variable of variables) {
    const origin = declarationOrigin(variable.getSourceFile(), context.libraryFile);
    if (!admitted.has(origin))
      throw Error(`the global ${name} is declared in ${context.identityOf(variable.getSourceFile())} (${origin}), an origin no reviewed entry admits`);
  }
  // A global whose declared type is not read (`GlobalEntry.constructs`):
  // its one declaration as reviewed, every use a `new` expression, read at
  // the stated forms.
  const declaredText = declaration.getText(declaration.getSourceFile()).trim();
  const constructed = variables.length === 1 ? globalEntry(context.spec, name, undefined,
    signature => signature === declaredText, declarationOrigin(declaration.getSourceFile(), context.libraryFile)) : undefined;
  if (constructed?.constructs) {
    assertNoBypassedAnnotations([declaration], name, constructed.meta ? `${constructed.meta.file}:${constructed.meta.line}` : undefined);
    context.onEntry?.(constructed, declaration.getSourceFile().fileName);
    return selectConstructedGlobal(checker, name, declaration, constructed, uses, context);
  }
  // A constant of the standard library (`GlobalEntry.constant`): its one
  // declaration as reviewed, every reference a read of the value.
  if (constructed?.constant) {
    assertNoBypassedAnnotations([declaration], name, constructed.meta ? `${constructed.meta.file}:${constructed.meta.line}` : undefined);
    context.onEntry?.(constructed, declaration.getSourceFile().fileName);
    return selectConstantGlobal(name, declaration, constructed, uses, context);
  }
  assertNoBypassedAnnotations(variables, name);
  // The interface the variable is annotated with, a plain or qualified name.
  const annotation = declaration.type;
  const written = annotation && ts.isTypeReferenceNode(annotation)
    ? ts.isQualifiedName(annotation.typeName) ? annotation.typeName.right : annotation.typeName : null;
  const holder = written && ts.isIdentifier(written) ? context.lookup(written, where(declaration, written.text)) : null;
  if (!holder || !ts.isInterfaceDeclaration(holder) || holder.typeParameters?.length)
    throw Error(`the global ${name} is not annotated with a non-generic interface`);
  const parts = context.partners.get(holder) ?? [holder];
  // A member's declaration is read in its own interface: the variable's, or
  // a base TypeScript found it in, which must bind no type parameters.
  const scopeOf = (member: Node, what: string): TermScope => {
    const owner = member.parent;
    if (!ts.isInterfaceDeclaration(owner)) throw Error(`${what} is not an interface member`);
    if (!parts.includes(owner) && owner.typeParameters?.length)
      throw Error(`${what} is inherited from a generic interface`);
    return context.valueScope(member, what);
  };
  const type = checker.getTypeAtLocation(first);
  if (!type) throw Error(`TypeScript gives ${name} no type`);
  const keys = new Map<string, ts.PropertyAccessExpression[]>();
  const calls: ts.CallExpression[] = [];
  const constructs: ts.NewExpression[] = [];
  // References reading the global as a value, `xs.filter(Boolean)`.
  const valueUses: Identifier[] = [];
  // `X.m(e) === X.prototype` or `!==`, either side, with `X` this global at
  // both references: the comparison, where the library spec reads `X.m` only so
  // (`GlobalEntry.prototypeTest`), and the call `X.m(e)`.
  const useKeys = new Set<string>();
  for (const u of uses) useKeys.add(globalSpanOf(u).join(":"));
  const ofThis = (n: Node, key: string): n is ts.PropertyAccessExpression => ts.isPropertyAccessExpression(n) &&
    !n.questionDotToken && ts.isIdentifier(n.expression) && useKeys.has(globalSpanOf(n.expression).join(":")) &&
    ts.isIdentifier(n.name) && n.name.text === key;
  const prototypeComparison = (use: Identifier): { binary: ts.BinaryExpression; call: ts.CallExpression } | null => {
    const access = use.parent;
    const operand = ofThis(access, "prototype") ? access : access.parent;
    const binary = operand?.parent;
    if (!operand || !binary || !ts.isBinaryExpression(binary) ||
        (binary.operatorToken.kind !== ts.SyntaxKind.EqualsEqualsEqualsToken &&
         binary.operatorToken.kind !== ts.SyntaxKind.ExclamationEqualsEqualsToken)) return null;
    const call = ts.isCallExpression(binary.left) ? binary.left : binary.right;
    const read = call === binary.left ? binary.right : binary.left;
    if (!ts.isCallExpression(call) || call.questionDotToken || call.typeArguments || !ofThis(read, "prototype") ||
        !ts.isPropertyAccessExpression(call.expression) || !ofThis(call.expression, call.expression.name.text) ||
        (operand !== call && operand !== read)) return null;
    return { binary, call };
  };
  for (const use of uses) {
    const compared = prototypeComparison(use);
    if (compared) {
      const { binary, call } = compared;
      if (!ts.isPropertyAccessExpression(call.expression)) throw Error(`${name}: a prototype comparison calls a member`);
      const key = call.expression.name.text;
      const what = `${name}.${key}(…) compared with ${name}.prototype`;
      const methods: ts.MethodSignatureDeclaration[] = [];
      for (const d of checker.getPropertyOfType(type, key)?.declarations ?? []) {
        const r = d.resolve();
        if (r && ts.isMethodSignatureDeclaration(r)) methods.push(r);
      }
      const overload = resolvedSignatureAmong(checker, call, methods);
      if (!overload) throw Error(`TypeScript resolves the call of ${name}.${key} to no overload it declares`);
      const { entry } = reviewedGlobalEntry(context, name, key, overload, what);
      const protoTest = entry.prototypeTest;
      if (!protoTest || call.arguments.length !== 1 || call.arguments.some(ts.isSpreadElement))
        throw Error(`${what} is not read as a prototype test of one argument`);
      context.intrinsic(globalSpanOf(binary), protoTest);
      continue;
    }
    const parent = use.parent;
    if (ts.isPropertyAccessExpression(parent) && parent.expression === use && !parent.questionDotToken &&
        ts.isIdentifier(parent.name)) {
      const prev = keys.get(parent.name.text);
      if (prev) prev.push(parent);
      else keys.set(parent.name.text, [parent]);
    } else if (ts.isCallExpression(parent) && parent.expression === use && !parent.questionDotToken)
      calls.push(parent);
    else if (ts.isNewExpression(parent) && parent.expression === use)
      constructs.push(parent);
    else if (ts.isBinaryExpression(parent) && parent.right === use &&
        parent.operatorToken.kind === ts.SyntaxKind.InstanceOfKeyword) {
      // `e instanceof X`, read only where the library spec states it as a test of
      // the calculus, against the variable's declaration as reviewed.
      const { entry } = reviewedGlobalEntry(context, name, undefined, declaration, `${name} as the right operand of instanceof`);
      // A test of the calculus, or an intrinsic stating the Boolean alone.
      const entryIntrinsic = entry.intrinsic;
      const entryTest = entry.test;
      if (entryIntrinsic) context.intrinsic(globalSpanOf(parent), entryIntrinsic);
      else if (entryTest) context.test(globalSpanOf(parent), entryTest);
      else throw Error(`${name} is not read as an instanceof test`);
    }
    else if (isWritten(use)) throw Error(`the global ${name} is written, which the module may not do`);
    else valueUses.push(use);
  }
  const fields = selectGlobalFields(checker, name, first, type, keys, context, scopeOf);
  const { callForms, calledConstructs } = selectGlobalCalls(checker, name, parts, calls, valueUses, context, scopeOf);
  const constructForms = selectGlobalConstructs(checker, name, parts, constructs, calledConstructs, context, scopeOf);
  if (valueUses.length && constructForms.length)
    throw Error(`${name} is both constructed and read as a value`);
  const source = declaration.getSourceFile();
  const identity: DeclarationIdentity = { module: context.identityOf(source), name,
    span: [declaration.getStart(source), declaration.end] };
  if (constructForms.length) {
    if (fields.length || callForms.length)
      throw Error(`${name} is both constructed and read through its members or calls`);
    // Overloads the library spec states alike are one signature.
    const distinctMap = new Map<string, GlobalConstructForm>();
    for (const f of constructForms) {
      distinctMap.set(JSON.stringify([f.binders, termText(f.type)]) ?? "", f);
    }
    const distinct: GlobalConstructForm[] = [...distinctMap.values()];
    const [only] = distinct;
    if (distinct.length === 1 && only) {
      const typeParams: ValueRoot["typeParams"] = [];
      for (const bName of only.binders) typeParams.push({ name: bName, bound: null, resolution: null });
      return { construct: { declaration: identity, typeParams, type: only.type } };
    }
    // Several signatures under the same binders are one generic class's,
    // every instance meeting each; under different ones they are refused.
    const binders = only?.binders ?? [];
    const expectedBinders = JSON.stringify(binders);
    for (const f of distinct) {
      if (JSON.stringify(f.binders) !== expectedBinders)
        throw Error(`new ${name}(…) selects several signatures under different binders`);
    }
    const span = globalSpanOf(first);
    const typeParams: ValueRoot["typeParams"] = [];
    for (const bName of binders) typeParams.push({ name: bName, bound: null, resolution: null });
    const typeParts: TypeTerm[] = [];
    for (const f of distinct) typeParts.push(f.type);
    return { construct: { declaration: identity, typeParams,
      type: { k: "intersection", parts: typeParts, span } } };
  }
  // A global read only through tests is not a value.
  if (!fields.length && !callForms.length) return null;
  return { definition: { declaration: identity, parameters: [], bases: [],
    expression: { k: "object", fields, stringIndex: null, calls: callForms, span: globalSpanOf(first) } } };
}

/**
 * The module's `import.meta`, read at the members its references `uses`
 * select (SOURCE-CONTRACTS.md, "Module metadata"): each reference reads a
 * member by name, `resolve` only called, and each read or call is reported
 * as a call of the intrinsic the member's reviewed entry names. No value
 * denotes the object itself.
 */
export function selectImportMeta(checker: Checker, uses: readonly ts.MetaProperty[],
    context: Pick<SelectionContext, "identityOf" | "libraryFile" | "clean" | "spec" | "intrinsic">): void {
  const [first] = uses;
  if (!first) throw Error("import.meta without a reference");
  const spanOf = (node: Node): Span => [node.getStart(node.getSourceFile()), node.end];
  const keys = new Map<string, ts.PropertyAccessExpression[]>();
  for (const use of uses) {
    const parent = use.parent;
    if (!ts.isPropertyAccessExpression(parent) || parent.expression !== use || parent.questionDotToken ||
        !ts.isIdentifier(parent.name))
      throw Error(`${importMetaName} is read only at a member it names`);
    const outer = parent.parent;
    if ((ts.isBinaryExpression(outer) && outer.left === parent && outer.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
        outer.operatorToken.kind <= ts.SyntaxKind.LastAssignment) || ts.isDeleteExpression(outer) ||
        ((ts.isPrefixUnaryExpression(outer) || ts.isPostfixUnaryExpression(outer)) &&
          (outer.operator === ts.SyntaxKind.PlusPlusToken || outer.operator === ts.SyntaxKind.MinusMinusToken)))
      throw Error(`${importMetaName}.${parent.name.text} is written, which the module may not do`);
    keys.set(parent.name.text, [...keys.get(parent.name.text) ?? [], parent]);
  }
  const type = checker.getTypeAtLocation(first);
  if (!type) throw Error(`TypeScript gives ${importMetaName} no type`);
  const where = (node: Node, key: string) => `${context.identityOf(node.getSourceFile())}#ImportMeta.${key}`;
  for (const [key, accesses] of keys) {
    const what = `${importMetaName}.${key}`;
    const nodes = (checker.getPropertyOfType(type, key)?.declarations ?? []).map(d => d.resolve());
    const [declaration, ...more] = nodes;
    if (!declaration || more.length || !(ts.isPropertySignatureDeclaration(declaration) || ts.isMethodSignatureDeclaration(declaration)))
      throw Error(`${what} is not one declared member`);
    const text = declaration.getText(declaration.getSourceFile()).trim();
    const entry = globalEntry(context.spec, importMetaName, key, signature => signature === text,
      declarationOrigin(declaration.getSourceFile(), context.libraryFile));
    const intrinsic = entry?.intrinsic;
    if (!intrinsic) throw Error(`${what} is not in the audited library-globals spec: ${text}`);
    assertNoBypassedAnnotations([declaration], what, entry.meta ? `${entry.meta.file}:${entry.meta.line}` : undefined);
    context.clean(declaration, where(declaration, key));
    for (const access of accesses) {
      if (ts.isMethodSignatureDeclaration(declaration)) {
        // A call at one argument, its arguments as written.
        const call = access.parent;
        if (!ts.isCallExpression(call) || call.expression !== access || call.questionDotToken ||
            call.typeArguments?.length || call.arguments.length !== 1 || call.arguments.some(ts.isSpreadElement))
          throw Error(`the method ${what} is only called, at one argument`);
        context.intrinsic(spanOf(call), intrinsic);
      } else context.intrinsic(spanOf(access), intrinsic);
    }
  }
}

