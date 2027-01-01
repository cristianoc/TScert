/** Stateless compiler-API declaration resolution, library-type recognition,
 * diagnostic checking, and probe compatibility helpers. */
import { DiagnosticCategory, SymbolFlags, TypeFlags, isTypeReference, type Checker, type Program, type Symbol as CompilerSymbol } from "typescript/unstable/sync";
import * as ts from "typescript/unstable/ast";
import type { Identifier, InterfaceDeclaration, Node, SourceFile, TypeAliasDeclaration, TypeNode } from "typescript/unstable/ast";
import type { Span } from "./span.mts";
import { childrenOf, nameOf, isTypeAlias } from "./syntax.mts";
import { computedAlias, computedForm, FRESH_PLACE, isAmbientClass, mapped, typeTerm, visitType, WITHIN_PLACE, type TermScope } from "./type-term.mts";
import { brandedTypes, compilerApiFamily, hostBrands, hostNodeList, hostTypeRoots } from "./compiler-api.mts";
import { familyOfFile } from "./family-activation.mts";
import { definitions as typeDefinitions, typeEntry, type TypeEntry } from "./library-types.mts";
import type { DeclarationIdentity, TypeDefinition, TypeTerm } from "./declaration-types.mts";
import { type MergedParameter, type ProbeProgram } from "./type-probe.mts";
import { passToolFailure } from "./thrown.mts";
import { definitionKey, identityText, termsText } from "./named-record.mts";
import { aliasKey, declarationOrigin, isTypeDeclaration, mergedParameters, reviewedText, statementsOnPath, targetOf, type DeclarationObservations, type ExactOptional, type LibraryType, type TypeDeclaration } from "./declaration-core.mts";

const compilerApiFile = (file: string): boolean => familyOfFile(file)?.marker === compilerApiFamily.marker;

/** TypeScript's "implicitly has an 'any' type" (TS7008) on a field an
 * ambient class declares without a type: nothing defines the class here, so
 * the field is only read, at `unknown` (`classInstance`), never at the `any`
 * TypeScript gives it. */
export function untypedAmbientField(file: SourceFile, d: { readonly code: number; readonly pos: number; readonly end: number }): boolean {
  if (d.code !== 7008) return false;
  const inside = (node: Node) => node.getStart(file) <= d.pos && d.end <= node.end;
  const visit = (node: Node): boolean => {
    if (!inside(node)) return false;
    if (ts.isClassDeclaration(node) && isAmbientClass(node))
      return node.members.some(m => ts.isPropertyDeclaration(m) && !m.type &&
        !m.modifiers?.some(k => k.kind === ts.SyntaxKind.StaticKeyword) && inside(m.name));
    return node.forEachChild(c => visit(c) || undefined) ?? false;
  };
  return file.statements.some(visit);
}


/** Check overlapping declaration errors and report each file’s diagnostics once. */
export function resolutionClean(program: Program, client: SourceFile, errors: Map<string, readonly { readonly pos: number; readonly end: number; readonly text: string }[]>, observations: Pick<DeclarationObservations, "seen">, node: Node, what: string): void {
  const file = node.getSourceFile();
  let found = errors.get(file.fileName);
  if (!found) {
    found = [...program.getSyntacticDiagnostics(file.fileName),
      ...program.getSemanticDiagnostics(file.fileName)]
      .filter(d => d.category === DiagnosticCategory.Error && !untypedAmbientField(file, d));
    errors.set(file.fileName, found);
    for (const d of found)
      observations.seen?.({ file: file.fileName, client: file === client, pos: [d.pos, d.end],
        start: file.getLineAndCharacterOfPosition(d.pos),
        end: file.getLineAndCharacterOfPosition(d.end), text: d.text });
  }
  const start = node.getStart(file);
  const error = found.find(d => d.pos < node.end && d.end > start);
  if (error) throw Error(`TypeScript reports an error in ${what}: ${error.text}`);
}

/** Construct a declaration identity and check a reviewed branded string. */
export function resolutionIdentityOf(idOf: (file: SourceFile) => string, brands: Set<string>, brandKey: (id: DeclarationIdentity) => string, node: TypeDeclaration): DeclarationIdentity {
  const source = node.getSourceFile();
  // An anonymous class is refused where it is reached, so every
  // declaration here has a name.
  const identity: DeclarationIdentity = { module: idOf(source), name: node.name?.text ?? "",
    span: [node.getStart(source), node.end] };
  const brand = isTypeAlias(node) && compilerApiFile(source.fileName)
    ? brandedTypes.find(b => b.name === node.name.text) : undefined;
  if (brand) {
    if (node.getText(source).trim() !== brand.text)
      throw Error(`the branded string ${brand.name} is not declared as reviewed: ${brand.text}`);
    brands.add(brandKey(identity));
  }
  return identity;
}

/** Resolve a type name and check the imports and exports on its path. */
/** A text of type alias declarations with each type parameter's bound
 * erased: in the parameter list of each `type N<…>` starting a line, every
 * `extends C` at the list's top level, up to the next `,`, the parameter's
 * default `= D` or the list's closing `>` there. Brackets nest; string literals and an arrow's `=>` are
 * no brackets. */
export function withoutBounds(text: string): string {
  let out = "";
  let i = 0;
  const header = /(?:^|\n)type [A-Za-z_$][\w$]*</g;
  for (let m = header.exec(text); m !== null; m = header.exec(text)) {
    if (m.index < i) continue;
    const open = m.index + m[0].length;
    out += text.slice(i, open);
    let depth = 0;
    let erasing = false;
    let j = open;
    for (; j < text.length; j++) {
      const c = text.charAt(j);
      if (c === "\"" || c === "'") {
        const close = text.indexOf(c, j + 1);
        const end = close < 0 ? text.length : close + 1;
        if (!erasing) out += text.slice(j, end);
        j = end - 1;
        continue;
      }
      if (c === "=" && text.charAt(j + 1) === ">") {
        if (!erasing) out += "=>";
        j++;
        continue;
      }
      if (depth === 0 && (c === "," || c === ">" || c === "=")) {
        if (erasing && c === "=") out += " ";
        erasing = false;
      }
      if (depth === 0 && c === ">") break;
      if (!erasing && depth === 0 && /^\s+extends\s/.test(text.slice(j))) {
        erasing = true;
        continue;
      }
      if ("{[(<".includes(c)) depth++;
      else if ("}])>".includes(c)) depth--;
      if (!erasing) out += c;
    }
    i = j;
  }
  return out + text.slice(i);
}

/** A declaration text's tokens, without its layout: its line comments and
 * whitespace dropped, a space kept only between two word characters, and a
 * trailing comma before a closing bracket dropped. Two texts with the same
 * tokens up to these differ in layout alone, which TypeScript does not
 * read. String literals are tokens kept whole. */
export function layoutFree(text: string): string {
  let out = "";
  let gap = false;
  for (let j = 0; j < text.length; j++) {
    const c = text.charAt(j);
    if (c === "\"" || c === "'") {
      const close = text.indexOf(c, j + 1);
      const end = close < 0 ? text.length : close + 1;
      out += text.slice(j, end);
      gap = false;
      j = end - 1;
      continue;
    }
    if (c === "/" && text.charAt(j + 1) === "/") {
      const eol = text.indexOf("\n", j);
      j = eol < 0 ? text.length : eol - 1;
      gap = true;
      continue;
    }
    if (/\s/.test(c)) { gap = true; continue; }
    if ("}])>".includes(c) && out.endsWith(",")) out = out.slice(0, -1);
    if (gap && /\w$/.test(out) && /\w/.test(c)) out += " ";
    out += c;
    gap = false;
  }
  return out;
}

export function resolutionResolveDeclarations(checker: Checker, verifierFile: (file: SourceFile) => boolean, clean: (node: Node, what: string) => void, idOf: (file: SourceFile) => string, identifier: Identifier, what: string): Node[] {
  const target = targetOf(checker, identifier);
  if (!target) throw Error(`unresolved type reference ${what}`);
  const nodes = target.declarations.map((d): Node => {
    const node = d.resolve();
    if (!node) throw Error(`unresolved type reference ${what}`);
    return node;
  });
  // The verifier's `Effects` is no type: a statement is read at a
  // signature's result (`statedResult`), and nowhere else. `Fresh` is read
  // nowhere: a fresh result is stated where its certification reaches the
  // source (docs/drafts/stated-effects.md, §3.1).
  if (nodes.some(n => isTypeAlias(n) && verifierFile(n.getSourceFile()) && n.name.text === "Effects"))
    throw Error(`${WITHIN_PLACE}: ${what}`);
  if (nodes.some(n => isTypeAlias(n) && verifierFile(n.getSourceFile()) && n.name.text === "Fresh"))
    throw Error(`${FRESH_PLACE}: ${what}`);
  for (const statement of statementsOnPath(checker, identifier))
    clean(statement, `${idOf(statement.getSourceFile())} on the path to ${what}`);
  return nodes;
}

/** Require one value declaration for a resolved name (ignoring companion pure type declarations). */
export function resolutionResolveDeclaration(resolveDeclarations: (identifier: Identifier, what: string) => Node[], identifier: Identifier, what: string): Node {
  const all = resolveDeclarations(identifier, what);
  const nodes = all.filter(n => !ts.isInterfaceDeclaration(n) && !isTypeAlias(n));
  const [node] = nodes;
  if (nodes.length !== 1 || !node)
    throw Error(`TypeScript found ${all.length} declarations for ${what}`);
  return node;
}

/** Choose the class or longest parameter list and record the ordered merged parts. */
export function resolutionDeclarationOf(clean: (node: Node, what: string) => void, idOf: (file: SourceFile) => string, partners: Map<TypeDeclaration, readonly TypeDeclaration[]>, aliasNodes: Map<string, ts.TypeAliasDeclaration>, identityOf: (node: TypeDeclaration) => DeclarationIdentity, nodes: readonly Node[], what: string): TypeDeclaration {
  // A class merged with interfaces is the class; otherwise the
  // declaration binding the longest parameter list is the identity.
  const types0 = nodes.filter(isTypeDeclaration);
  const classes = types0.filter(ts.isClassDeclaration);
  const longest = Math.max(0, ...types0.map(n => n.typeParameters?.length ?? 0));
  const node = classes[0] ?? types0.find(n => (n.typeParameters?.length ?? 0) === longest);
  const types = node ? [node, ...types0.filter(n => n !== node)] : types0;
  if (!node || nodes.some(n => !isTypeDeclaration(n) && !ts.isVariableDeclaration(n) &&
        !ts.isFunctionDeclaration(n)) ||
      (types.length > 1 && !types.every(t => ts.isInterfaceDeclaration(t) || (t === node && classes.length === 1))))
    throw Error(types.length > 1 || nodes.length > 1
      ? `TypeScript found ${nodes.length} declarations for ${what}`
      : `${what} is not one type alias, interface or class`);
  const names = (n: TypeDeclaration) => (n.typeParameters ?? []).map(p => p.name.text);
  for (const part of types) {
    if (!part.name) throw Error(`${what} is not one type alias, interface or class`);
    const own = names(part), all = names(node);
    if (own.length > all.length || own.some((n, i) => n !== all[i]))
      throw Error(`the merged declarations of ${what} have different type parameters`);
    clean(part, `${idOf(part.getSourceFile())}#${part.name.text}`);
  }
  partners.set(node, types);
  if (isTypeAlias(node)) aliasNodes.set(aliasKey(identityOf(node)), node);
  return node;
}

/** Resolve a name to its checked merged declaration. */
export function resolutionLookup(resolveDeclarations: (identifier: Identifier, what: string) => Node[], declarationOf: (nodes: readonly Node[], what: string) => TypeDeclaration, identifier: Identifier, what: string): TypeDeclaration {
  return declarationOf(resolveDeclarations(identifier, what), what);
}

/** Read a reference’s alias, retaining tool failures. */
export function resolutionAliasOf(lookup: (identifier: Identifier, what: string) => TypeDeclaration, name: Identifier | null): TypeAliasDeclaration | null {
  if (!name) return null;
  try {
    const node = lookup(name, name.text);
    return isTypeAlias(node) ? node : null;
  } catch (error) {
    passToolFailure(error);
    return null;
  }
}

/** Recognize a library-spec type by its declarations’ origins and reviewed headings. */
export function resolutionStatedType(
  libraryFile: (file: SourceFile) => boolean,
  nodes: readonly (Node | undefined)[],
  spec?: readonly TypeEntry[],
): TypeEntry | null {
  const parts = nodes.filter((n): n is TypeDeclaration => !!n && isTypeDeclaration(n));
  const [first] = parts;
  const name = first?.name?.text;
  if (!first || !name || parts.some(p => p.name?.text !== name)) return null;
  // Each origin is read through the file system's cache, a call stating no
  // effect: the headings are collected by index (SOURCE-REWRITES.md,
  // "Headings collected by index around a cached file-system read").
  const headings: { origin: string; heading: string }[] = [];
  for (let index = 0; index < parts.length; index++) {
    const part = parts[index];
    if (part === undefined) continue;
    const file = part.getSourceFile();
    const end = ts.isInterfaceDeclaration(part) || ts.isClassDeclaration(part) ? part.members.pos : part.end;
    headings.push({ origin: declarationOrigin(file, libraryFile),
      heading: reviewedText(file.text.slice(part.getStart(file), end)) });
  }
  return typeEntry(name, headings, spec);
}

/** Read a library type through its library spec, array contract or mapped template. */
export function resolutionLibrary(checker: Checker, statedType: (nodes: readonly (Node | undefined)[]) => TypeEntry | null, defineSpec: (definition: TypeDefinition) => void, libraryFile: (file: SourceFile) => boolean, clean: (node: Node, what: string) => void, idOf: (file: SourceFile) => string, exactOptional: ExactOptional, identifier: Identifier, what: string): LibraryType | null {
  const nodes = (targetOf(checker, identifier)?.declarations ?? []).map(d => d.resolve());
  const stated = statedType(nodes);
  if (stated) {
    defineSpec(stated.definition);
    return { k: "stated", identity: stated.definition.declaration };
  }
  // The host package's `NodeArray<T>` (COMPILER-API.md, "Node lists"): a
  // host type of its own, a node list read as a dense readonly array of
  // its elements met with the record of its own members, as the contract
  // states them (`hostNodeListMembers`). Its heritage and declared members
  // are not read.
  if (nodes.length && nodes.every(n => !!n && ts.isInterfaceDeclaration(n) && n.name.text === hostNodeList &&
      compilerApiFile(n.getSourceFile().fileName)))
    return { k: "array", readonly: true, nodeList: true };
  // `Array<T>` and `ReadonlyArray<T>` are the types `T[]` and
  // `readonly T[]` spell: the standard library's global interface,
  // whichever other files merge into it (Node's types add the heritage
  // `RelativeIndexable<T>`). They are read as arrays, as `T[]` is, and no
  // member of any part is read.
  const arrays = nodes.filter((n): n is TypeDeclaration => !!n && isTypeDeclaration(n));
  const [arrayPart] = arrays;
  const arrayName = arrayPart?.name?.text;
  if ((arrayName === "Array" || arrayName === "ReadonlyArray") &&
      arrays.every(n => ts.isInterfaceDeclaration(n) && n.name.text === arrayName) &&
      arrays.some(n => libraryFile(n.getSourceFile()))) {
    arrays.forEach(part => clean(part, `${idOf(part.getSourceFile())}#${arrayName}`));
    return { k: "array", readonly: arrayName === "ReadonlyArray" };
  }
  const types: TypeDeclaration[] = [];
  for (const node of nodes) {
    if (!node || !libraryFile(node.getSourceFile())) return null;
    if (isTypeDeclaration(node)) types.push(node);
  }
  const [first] = types;
  const name = first?.name?.text;
  if (!first || !name || types.some(t => t.name?.text !== name)) return null;
  const cleanAll = () => types.forEach(part => clean(part, `${idOf(part.getSourceFile())}#${name}`));
  let body = types.length === 1 && isTypeAlias(first) ? first.type : undefined;
  while (body && ts.isParenthesizedTypeNode(body)) body = body.type;
  if (!body || !ts.isMappedTypeNode(body)) return null;
  cleanAll();
  // The alias's parameters are positional in its template, and its
  // equation may name nothing else. Its bounds are TypeScript's to check
  // at each reference; only string keys expand.
  const source = first.getSourceFile();
  const where = `${idOf(source)}#${name}`;
  const parameters = (first.typeParameters ?? []).map(p => p.name.text);
  const template = mapped({ source, annotation: false,
    ...(exactOptional.exactOptional === undefined ? {} : { exactOptional: exactOptional.exactOptional }),
    fail: (_node, message) => { throw Error(`${message} in ${where} for ${what}`); },
    named: (node, span) => {
      const index = ts.isIdentifier(node.typeName) ? parameters.indexOf(node.typeName.text) : -1;
      if (index < 0 || node.typeArguments?.length) throw Error(`${where} names a type outside its template`);
      return { k: "parameter", index, span };
    } }, body);
  return { k: "mapped", parameters: parameters.length, template };
}

/** Require every declaration of a value to belong to the standard library. */
export function resolutionIsLibraryValue(checker: Checker, libraryFile: (file: SourceFile) => boolean, name: Identifier): boolean {
  const nodes = (targetOf(checker, name)?.declarations ?? []).map(d => d.resolve());
  return nodes.length > 0 && nodes.every(n => !!n && libraryFile(n.getSourceFile()));
}

/** Check a unique symbol declaration and allocate its identity in first-use order. */
export function resolutionSymbolOf(resolveDeclaration: (identifier: Identifier, what: string) => Node, clean: (node: Node, what: string) => void, idOf: (file: SourceFile) => string, isLibraryValue: (name: Identifier) => boolean, symbolIndex: Map<string, number>, symbols: DeclarationIdentity[], written: Identifier | ts.PropertyAccessExpression): number {
  const name = ts.isIdentifier(written) ? written : written.name;
  if (!ts.isIdentifier(name)) throw Error("a computed key names a symbol");
  const what = `[${ts.isIdentifier(written) ? written.text : `${written.expression.getText()}.${name.text}`}]`;
  const resolved = resolveDeclaration(name, what);
  const node = ts.isVariableDeclaration(resolved) || ts.isPropertySignatureDeclaration(resolved) ? resolved : null;
  const type = node?.type;
  const constant = !!node && ts.isVariableDeclaration(node) && ts.isVariableDeclarationList(node.parent) &&
    !!(node.parent.flags & ts.NodeFlags.Const);
  const property = !!node && ts.isPropertySignatureDeclaration(node) && !node.postfixToken &&
    node.modifiers?.length === 1 && node.modifiers[0]?.kind === ts.SyntaxKind.ReadonlyKeyword;
  if (!node || !(constant || property) || !node.name || !ts.isIdentifier(node.name) ||
      !type || !ts.isTypeOperatorNode(type) || type.operator !== ts.SyntaxKind.UniqueKeyword ||
      type.type.kind !== ts.SyntaxKind.SymbolKeyword)
    throw Error(`the computed key ${what} is not a unique symbol constant`);
  const source = node.getSourceFile();
  clean(node, `${idOf(source)}#${node.name.text}`);
  const identity: DeclarationIdentity = { module: idOf(source), name: node.name.text,
    span: [node.getStart(source), node.end] };
  // Which symbol a constant holds is what made it. `Symbol()` makes a
  // fresh one, its declaration's own; `Symbol.for("k")` the registry's
  // for "k", which every constant made so holds, so that string is its
  // identity. TypeScript also types a constant made otherwise, by any
  // value asserted to be one, a unique symbol, whose symbol may be any
  // other's. A declared constant (`declare const`) or property holds
  // its own, as its type states: an assumption.
  const initializer = ts.isVariableDeclaration(node) ? node.initializer : undefined;
  const library = (callee: Node, name: string): boolean => ts.isIdentifier(callee)
    ? callee.text === name && isLibraryValue(callee)
    : ts.isPropertyAccessExpression(callee) && ts.isIdentifier(callee.expression) &&
      ts.isIdentifier(callee.name) && `${callee.expression.text}.${callee.name.text}` === name &&
      isLibraryValue(callee.expression);
  const [registry, ...more] = initializer && ts.isCallExpression(initializer) &&
    library(initializer.expression, "Symbol.for") ? initializer.arguments : [];
  const key = registry && !more.length && (ts.isStringLiteral(registry) ||
      ts.isNoSubstitutionTemplateLiteral(registry)) ? `Symbol.for ${JSON.stringify(registry.text)}`
    : !initializer || (ts.isCallExpression(initializer) && library(initializer.expression, "Symbol"))
      ? `${identity.module}#${identity.span[0]}:${identity.span[1]}`
      : null;
  if (key === null)
    throw Error(`the computed key ${what} names a constant made neither by \`Symbol()\` nor by ` +
      "`Symbol.for` of a string literal: which symbol it holds is not known");
  let index = symbolIndex.get(key);
  if (index === undefined) {
    index = symbols.length;
    symbols.push(identity);
    symbolIndex.set(key, index);
  }
  return index;
}

/** Allocate a top-level class member’s private symbol in first-use order. */
export function resolutionPrivateOf(idOf: (file: SourceFile) => string, symbolIndex: Map<string, number>, symbols: DeclarationIdentity[], member: Node): number {
  const name = nameOf(member);
  const cls = member.parent;
  if (!name || !ts.isPrivateIdentifier(name) || !cls || !ts.isClassDeclaration(cls) || !cls.name ||
      !ts.isSourceFile(cls.parent))
    throw Error("a private name is declared by a member of a class at a file's top level");
  const source = member.getSourceFile();
  const identity: DeclarationIdentity = { module: idOf(source), name: `${cls.name.text}.${name.text}`,
    span: [name.getStart(source), name.end] };
  const key = `private ${identity.module}#${identity.span[0]}:${identity.span[1]}`;
  let index = symbolIndex.get(key);
  if (index === undefined) {
    index = symbols.length;
    symbols.push(identity);
    symbolIndex.set(key, index);
  }
  return index;
}

/** Resolve a private name to the member declaring its symbol. */
export function resolutionPrivateNameOf(checker: Checker, privateOf: (member: Node) => number, name: ts.PrivateIdentifier): number {
  if (name.parent && (ts.isPropertyDeclaration(name.parent) || ts.isMethodDeclaration(name.parent)) &&
      name.parent.name === name)
    return privateOf(name.parent);
  const members = (checker.getSymbolAtLocation(name)?.declarations ?? []).map(d => d.resolve());
  const [member] = members;
  if (members.length !== 1 || !member) throw Error(`the private name ${name.text} names no one member`);
  return privateOf(member);
}

/** Resolve the declarations used to read a merged parameter list. */
export function resolutionTypeDeclarationsOf(checker: Checker, name: Identifier): Node[] {
  return (targetOf(checker, name)?.declarations ?? []).map(d => d.resolve()).filter((d): d is Node => !!d);
}

/** Read captured parameters followed by the merged declaration’s parameters. */
export function resolutionParametersOf(typeDeclarationsOf: (name: Identifier) => Node[], capturedOf: (declaration: Node) => ts.TypeParameterDeclaration[], declaration: Node): MergedParameter[] {
  if (ts.isFunctionDeclaration(declaration) || ts.isMethodSignatureDeclaration(declaration)) {
    return (declaration.typeParameters ?? []).map(p => ({ name: p.name, constraint: p.constraint, default: p.defaultType }));
  }
  const name = nameOf(declaration);
  const parts = name && ts.isIdentifier(name) ? typeDeclarationsOf(name).filter(isTypeDeclaration) : [];
  const own = isTypeDeclaration(declaration) ? [declaration] : [];
  const captured = capturedOf(declaration).map((p): MergedParameter =>
    ({ name: p.name, constraint: undefined, default: undefined, captured: true }));
  return [...captured, ...mergedParameters(parts.length ? parts : own).map(merged => ({ name: merged.parameter.name,
    constraint: merged.bound?.at.constraint, default: merged.default?.at.defaultType }))];
}

/** Resolve the checked library interface and record its ordered parts. */
export function resolutionLibraryInterface(checker: Checker, client: SourceFile, libraryFile: (file: SourceFile) => boolean, clean: (node: Node, what: string) => void, idOf: (file: SourceFile) => string, partners: Map<TypeDeclaration, readonly TypeDeclaration[]>, name: string): TypeDeclaration {
  const symbol = checker.resolveName(name, SymbolFlags.Interface, client, false);
  const parts = (symbol?.declarations ?? []).map(d => d.resolve())
    .filter((n): n is InterfaceDeclaration => !!n && ts.isInterfaceDeclaration(n));
  const [first] = parts;
  if (!first || !parts.every(part => libraryFile(part.getSourceFile())))
    throw Error(`the standard library declares no ${name}`);
  for (const part of parts) clean(part, `${idOf(part.getSourceFile())}#${name}`);
  partners.set(first, parts);
  return first;
}

/** Allocate a synthetic symbol in first-use order. */
export function resolutionMarkOf(symbolIndex: Map<string, number>, symbols: DeclarationIdentity[], identity: DeclarationIdentity): number {
  const key = `mark ${identity.module}#${identity.name}`;
  let index = symbolIndex.get(key);
  if (index === undefined) {
    index = symbols.length;
    symbols.push(identity);
    symbolIndex.set(key, index);
  }
  return index;
}

/** The library spec's reviewed unique-symbol property (SOURCE-CONTRACTS.md, "The library specifications"). */
export function compatibilityWellKnownSymbol(checker: Checker, client: SourceFile, libraryFile: (file: SourceFile) => boolean, symbolOf: (written: Identifier | ts.PropertyAccessExpression) => number, name: string): number | null {
  const symbol = checker.resolveName("SymbolConstructor", SymbolFlags.Interface, client, false);
  const parts = (symbol?.declarations ?? []).map(d => d.resolve())
    .filter((n): n is InterfaceDeclaration => !!n && ts.isInterfaceDeclaration(n));
  // Node may augment SymbolConstructor with unrelated keys. Validate
  // the one declaration whose identity we need, not that whole interface.
  const fields = parts.flatMap(part => part.members)
    .filter(ts.isPropertySignatureDeclaration)
    .filter(p => ts.isIdentifier(p.name) && p.name.text === name);
  const [property, ...more] = fields;
  if (!property) return null;
  if (more.length || !ts.isIdentifier(property.name) ||
      !libraryFile(property.getSourceFile()) ||
      property.getText(property.getSourceFile()).trim() !== `readonly ${name}: unique symbol;`)
    throw Error(`Symbol.${name} is not declared as reviewed`);
  return symbolOf(property.name);
}

/** Read only the appended reviewed interface from its probe snapshot (SOURCE-CONTRACTS.md, "The library specifications"). */
export function compatibilityReviewed(client: SourceFile, probeProgram: ProbeProgram, body: string, read: (declaration: InterfaceDeclaration) => void): void {
  let index = 0;
  while (client.text.includes(`__TScertReviewed${index}`)) index++;
  const appended = `interface __TScertReviewed${index}${body}`;
  const start = client.text.length + 1;
  probeProgram(new Map([[client.fileName, `${client.text}\n${appended}\n`]]), program => {
    const file = program.getSourceFile(client.fileName);
    const declaration = file?.statements.find((n): n is InterfaceDeclaration => ts.isInterfaceDeclaration(n) &&
      n.getStart(file) === start && n.end === start + appended.length);
    if (!declaration) throw Error("the reviewed signatures do not parse as the appended interface");
    read(declaration);
  });
}

/** The compiler’s synthesized mapped-member readonly bit (COMPILER-API.md, the compiler API contract). */
export function compatibilityMappedReadonly(property: CompilerSymbol): boolean {
  return (property.checkFlags & 8) !== 0;
}

/** Resolve Promise’s ordered declarations for an intrinsic or resolution descriptor. */
export function resolutionPromise(checker: Checker, client: SourceFile, clean: (node: Node, what: string) => void, idOf: (file: SourceFile) => string, partners: Map<TypeDeclaration, readonly TypeDeclaration[]>): InterfaceDeclaration {
  const symbol = checker.resolveName("Promise", SymbolFlags.Interface, client, false);
  const parts = (symbol?.declarations ?? []).map(d => d.resolve())
    .filter((n): n is InterfaceDeclaration => !!n && ts.isInterfaceDeclaration(n));
  const [promise] = parts;
  if (!promise) throw Error("the standard library declares no Promise");
  for (const part of parts) clean(part, `${idOf(part.getSourceFile())}#Promise`);
  partners.set(promise, parts);
  return promise;
}

/** Detect parameter-dependent computed members in the ordered merged parts,
 * including transitive references (in members, heritage bases, or a non-computed
 * generic alias's body) to declarations that themselves have computed members. */
export function elaborationComputedMembers(partners: ReadonlyMap<TypeDeclaration, readonly TypeDeclaration[]>,
    aliasOf: (reference: ts.TypeReferenceNode) => TypeAliasDeclaration | null, node: TypeDeclaration,
    isLibrary?: (node: Node) => boolean,
    resolveDecl?: (reference: ts.TypeReferenceNode | ts.ExpressionWithTypeArguments) => TypeDeclaration | null,
    seen: Set<TypeDeclaration> = new Set(),
    cached?: ReadonlyMap<TypeDeclaration, boolean>): boolean {
  const known = cached?.get(node);
  if (known !== undefined) return known;
  if (isLibrary?.(node) || !node.typeParameters?.length || seen.has(node)) return false;
  const isComputedAlias: boolean = isTypeAlias(node) && computedAlias(node, aliasOf, new Set(), isLibrary);
  if (isComputedAlias) return false;
  seen.add(node);
  const names = new Set(node.typeParameters.map(p => p.name.text));
  const ownShadowed = (part: Node, shadowed: ReadonlySet<string>): ReadonlySet<string> => {
    const bound = childrenOf(part, "typeParameters").filter(ts.isTypeParameterDeclaration);
    if (!bound.length) return shadowed;
    const next = new Set(shadowed);
    for (const p of bound) next.add(p.name.text);
    return next;
  };
  const mentions = (part: Node, shadowed: ReadonlySet<string>): boolean => {
    if (ts.isTypeReferenceNode(part) && ts.isIdentifier(part.typeName) &&
        names.has(part.typeName.text) && !shadowed.has(part.typeName.text)) return true;
    const next = ownShadowed(part, shadowed);
    return part.forEachChild(c => mentions(c, next) || undefined) ?? false;
  };
  const targetHasComputed = (part: ts.TypeReferenceNode | ts.ExpressionWithTypeArguments): boolean => {
    if (!resolveDecl) return false;
    const target = resolveDecl(part);
    if (!target || target === node || isLibrary?.(target)) return false;
    return elaborationComputedMembers(partners, aliasOf, target, isLibrary, resolveDecl, seen, cached);
  };
  const computed = (part: Node, shadowed: ReadonlySet<string>): boolean => {
    if (ts.isTypeNode(part) && !ts.isExpressionWithTypeArguments(part) && mentions(part, shadowed)) {
      const alias = ts.isTypeReferenceNode(part) ? aliasOf(part) : null;
      if (computedForm(part) !== null || ts.isMappedTypeNode(part) ||
          (alias !== null && computedAlias(alias, aliasOf, new Set(), isLibrary))) return true;
      if (ts.isTypeReferenceNode(part) && targetHasComputed(part)) return true;
    }
    if (ts.isExpressionWithTypeArguments(part) && mentions(part, shadowed)) {
      const target = resolveDecl?.(part) ?? null;
      if (target && isTypeAlias(target) && computedAlias(target, aliasOf, new Set(), isLibrary)) return true;
      if (targetHasComputed(part)) return true;
    }
    const next = ownShadowed(part, shadowed);
    return part.forEachChild(c => computed(c, next) || undefined) ?? false;
  };
  const empty = new Set<string>();
  if (isTypeAlias(node)) return computed(node.type, empty);
  return (partners.get(node) ?? [node]).some(part =>
    (ts.isClassDeclaration(part) || ts.isInterfaceDeclaration(part)) &&
    (part.members.some(m => computed(m, empty)) ||
      (part.heritageClauses ?? []).some(cl =>
        cl.token === ts.SyntaxKind.ExtendsKeyword && cl.types.some(t => computed(t, empty)))));
}

export interface DeclarationInstanceRequest {
  node: TypeDeclaration;
  identity: DeclarationIdentity;
  args: readonly TypeTerm[];
  use: Node | null;
  span: Span;
}

/** Reserve a computed declaration's identity before its body is collected. */
export function elaborationInstanceOf(instances: Map<string, DeclarationInstanceRequest>,
    instanceByKey: Map<string, DeclarationInstanceRequest>,
    identityOf: (node: TypeDeclaration) => DeclarationIdentity, node: TypeDeclaration,
    args: readonly TypeTerm[], use: Node | null, span: Span): TypeTerm {
  let open = false;
  args.forEach(arg => visitType(arg, term => { if (term.k === "binder" || term.k === "parameter") open = true; }));
  if (open) throw Error(`${node.name?.text}: computed members are read only at closed type arguments`);
  const original = identityOf(node);
  // An instance is its declaration at its arguments' data: the spans of
  // an occurrence are its provenance, which the reference keeps.
  const key = `[${identityText(original)},${termsText(args)}]`;
  let instance = instances.get(key);
  if (!instance) {
    if (instances.size >= 256) throw Error("computed declaration instances exceed the graph budget of 256");
    const identity = { ...original, module: `tscert/instance/${instances.size}/${original.module}` };
    instance = { node, identity, args, use, span };
    instances.set(key, instance);
    instanceByKey.set(definitionKey(identity), instance);
  } else if (!instance.use && use) {
    instance.use = use;
  }
  return { k: "reference", reference: { name: original.name, target: instance.identity, arguments: [], span }, args: [], span };
}

