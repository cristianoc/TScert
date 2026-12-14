// Declarative host-family contract for the TypeScript compiler API
// (`typescript@7.0.2`, COMPILER-API.md, HOST-FAMILIES.md).
//
// Everything the compiler-API contract states beyond the package's own
// declarations: package pin, host enums read as values, branded strings,
// family root, audited shapes, corrections, omitted members, node method
// footprints, node-list members, named views of host classes/interfaces,
// stated type guards, audited sync implementations, and open-read keys.
// The generated guard table lives beside it in `typescript-guards.d.ts`.

/**
 * @hostPackage typescript@7.0.2
 * @installation tools d4dd6af2e526953d47e88c50064e92375286e4ac30c9dfa80f9edff1d0954a9a
 * @marker RemoteNode
 * @tag kind:number:SyntaxKind
 * @tableRules literal, audited, generic(Token, KeywordTypeNode, KeywordExpression), base(NodeBase)
 * @undefinedInputs node
 * @hostNodeBuilders dist/ast/factory.generated.d.ts, dist/ast/clone.d.ts, dist/ast/visitor.generated.d.ts, dist/ast/visitor.d.ts
 * @hostTypeRoots Node, NodeArray, Type
 * @hostNodeList NodeArray
 * @guardsEntry ./unstable/ast
 * @openRead kind, getStart, name, close
 * @openReadReceiver body, type
 */
export {};

// ── Host enums read as values (COMPILER-API.md, T5) ─────────────────────────

/** @hostEnum syntaxKind */
declare enum SyntaxKind {}
/** @hostEnum nodeFlags */
declare enum NodeFlags {}
/** @hostEnum typeFlags */
declare enum TypeFlags {}
/** @hostEnum symbolFlags */
declare enum SymbolFlags {}
/** @hostEnum signatureKind */
declare enum SignatureKind {}
/** @hostEnum elementFlags */
declare enum ElementFlags {}
/** @hostEnum diagnosticCategory */
declare enum DiagnosticCategory {}
/** @hostEnum typePredicateKind */
declare enum TypePredicateKind {}

// ── Branded strings (COMPILER-API.md, reading rule 5) ───────────────────────

/**
 * @branded
 * @reviewed export type Path = string & {
 *     __pathBrand: any;
 * };
 */
type Path = string;

/**
 * @branded
 * @reviewed export type __String = (string & {
 *     __escapedIdentifier: void;
 * }) | InternalSymbolName;
 */
type __String = string;

// ── Family root, omitted members, and node method footprints (T3) ───────────

/**
 * @familyRoot inheritance
 * @reviewed export interface Node extends ReadonlyTextRange {
 */
interface Node {
  /**
   * Builds a fresh array on each read (`node.generated.js:221`).
   * @omit allocates
   * @reviewed readonly jsDoc?: readonly Node[] | undefined;
   */
  readonly jsDoc?: readonly Node[] | undefined;

  /**
   * @footprint callbacks
   * @reviewed forEachChild<T>(visitor: (node: Node) => T, visitArray?: (nodes: NodeArray<Node>) => T): T | undefined;
   * @spec TypeScript 7.0.2 dist/api/node/node.generated.js RemoteNode.forEachChild, getOrCreateChildAtNodeIndex
   * @onThrow top
   * @stores other
   * @callsArgs during
   * @passesOwnAllocations
   */
  forEachChild<T>(
    visitor: (node: Node) => T,
    visitArray?: (nodes: readonly Node[]) => T,
  ): T | undefined;

  /**
   * @footprint empty
   * @reviewed getSourceFile(): SourceFile;
   * @spec TypeScript 7.0.2 dist/api/node/node.generated.js getSourceFile
   * @onThrow footprint
   */
  getSourceFile(): Effects<{ onThrow: true }, SourceFile>;

  /**
   * @footprint empty
   * @reviewed getStart(sourceFile?: SourceFile, includeJsDocComment?: boolean): number;
   * @spec TypeScript 7.0.2 dist/api/node/node.generated.js getStart; dist/ast/astnav.js getTokenPosOfNode; RemoteNode.jsDoc
   * @onThrow footprint
   * @stores other
   */
  getStart(
    sourceFile?: SourceFile,
    includeJsDocComment?: boolean,
  ): Effects<{ onThrow: true }, number>;

  /**
   * @footprint empty
   * @reviewed getFullStart(): number;
   * @spec TypeScript 7.0.2 dist/api/node/node.generated.js getFullStart
   * @onThrow footprint
   */
  getFullStart(): Effects<{ onThrow: true }, number>;

  /**
   * @footprint empty
   * @reviewed getEnd(): number;
   * @spec TypeScript 7.0.2 dist/api/node/node.generated.js getEnd
   * @onThrow footprint
   */
  getEnd(): Effects<{ onThrow: true }, number>;

  /**
   * @footprint empty
   * @reviewed getWidth(sourceFile?: SourceFile): number;
   * @spec TypeScript 7.0.2 dist/api/node/node.generated.js getWidth
   * @onThrow footprint
   */
  getWidth(sourceFile?: SourceFile): Effects<{ onThrow: true }, number>;

  /**
   * @footprint empty
   * @reviewed getFullWidth(): number;
   * @spec TypeScript 7.0.2 dist/api/node/node.generated.js getFullWidth
   * @onThrow footprint
   */
  getFullWidth(): Effects<{ onThrow: true }, number>;

  /**
   * @footprint empty
   * @reviewed getLeadingTriviaWidth(sourceFile?: SourceFile): number;
   * @spec TypeScript 7.0.2 dist/api/node/node.generated.js getLeadingTriviaWidth
   * @onThrow footprint
   */
  getLeadingTriviaWidth(
    sourceFile?: SourceFile,
  ): Effects<{ onThrow: true }, number>;

  /**
   * @footprint empty
   * @reviewed getFullText(sourceFile?: SourceFile): string;
   * @spec TypeScript 7.0.2 dist/api/node/node.generated.js getFullText
   * @onThrow footprint
   */
  getFullText(sourceFile?: SourceFile): Effects<{ onThrow: true }, string>;

  /**
   * @footprint empty
   * @reviewed getText(sourceFile?: SourceFile): string;
   * @spec TypeScript 7.0.2 dist/api/node/node.generated.js getText
   * @onThrow footprint
   */
  getText(sourceFile?: SourceFile): Effects<{ onThrow: true }, string>;
}

interface SourceFile {
  /**
   * Mutated lazily by `astnav.js:510-513` (`getOrCreateToken`).
   * @omit assigned
   * @reviewed tokenCache?: Map<string, Node>;
   */
  tokenCache?: Map<string, Node>;

  /**
   * @footprint empty
   * @reviewed getLineAndCharacterOfPosition(position: number): LineAndCharacter;
   * @spec TypeScript 7.0.2 dist/api/node/node.js RemoteSourceFile.getLineStarts
   * @onThrow footprint
   * @stores other
   */
  getLineAndCharacterOfPosition(
    position: number,
  ): Effects<{ onThrow: true }, unknown>;
}

// ── Audited shapes for tags no upstream declaration states ──────────────────

/**
 * JavaScript JSDoc `@typedef` / `@callback` statement (`SyntaxKind` 345).
 * @auditedShape JSTypeAliasDeclaration
 * @bases DeclarationBase, StatementBase, ModifiersBase
 */
interface JSTypeAliasDeclaration {
  /**
   * @from TypeAliasDeclaration
   * @reviewed readonly name: Identifier;
   */
  readonly name: unknown;
  /**
   * @from TypeAliasDeclaration
   * @reviewed readonly typeParameters?: NodeArray<TypeParameterDeclaration>;
   */
  readonly typeParameters?: unknown;
  /**
   * @from TypeAliasDeclaration
   * @reviewed readonly type: TypeNode;
   */
  readonly type: unknown;
}

/**
 * JavaScript JSDoc `@import` statement (`SyntaxKind` 346).
 * @auditedShape JSImportDeclaration
 * @bases DeclarationBase, StatementBase, ModifiersBase
 */
interface JSImportDeclaration {
  /**
   * @from ImportDeclaration
   * @reviewed readonly importClause?: ImportClause;
   */
  readonly importClause?: unknown;
  /**
   * @from ImportDeclaration
   * @reviewed readonly moduleSpecifier: Expression;
   */
  readonly moduleSpecifier: unknown;
  /**
   * @from ImportDeclaration
   * @reviewed readonly attributes?: ImportAttributes;
   */
  readonly attributes?: unknown;
}

// ── Corrections: fields required in upstream `.d.ts` but absent at run time ─

/** @corrections */
declare namespace Corrections {
  interface PropertySignature {
    /**
     * @from PropertySignatureDeclaration
     * @reviewed readonly initializer: Expression;
     */
    readonly initializer?: unknown;
  }
  interface PropertyAssignment {
    /**
     * @from PropertyAssignment
     * @reviewed readonly type: TypeNode;
     */
    readonly type?: unknown;
  }
  interface ShorthandPropertyAssignment {
    /**
     * @from ShorthandPropertyAssignment
     * @reviewed readonly type: TypeNode;
     */
    readonly type?: unknown;
  }
  interface ExportAssignment {
    /**
     * @from ExportAssignment
     * @reviewed readonly type: TypeNode;
     */
    readonly type?: unknown;
  }
  interface DefaultClause {
    /**
     * @from DefaultClause
     * @reviewed readonly expression: Expression;
     */
    readonly expression?: unknown;
  }
  interface NoSubstitutionTemplateLiteral {
    /**
     * @from TemplateLiteralLikeNodeBase
     * @reviewed readonly rawText: string;
     */
    readonly rawText?: unknown;
    /**
     * @from TemplateLiteralLikeNodeBase
     * @reviewed readonly templateFlags: TokenFlags;
     */
    readonly templateFlags?: unknown;
  }
  interface SourceFile {
    /**
     * @from Node
     * @reviewed readonly parent: Node;
     */
    readonly parent?: unknown;
  }
  interface TaggedTemplateExpression {
    /**
     * @from TaggedTemplateExpression
     * @reviewed readonly questionDotToken: QuestionDotToken;
     */
    readonly questionDotToken?: unknown;
  }
  interface JSDocTemplateTag {
    /**
     * @from JSDocTemplateTag
     * @reviewed readonly constraint: Node;
     */
    readonly constraint?: unknown;
  }
}

// ── NodeArray own members (COMPILER-API.md, T4) ─────────────────────────────

/** @nodeListMembers */
interface NodeArray {
  /**
   * @from ReadonlyTextRange
   * @backing getter
   * @reviewed readonly pos: number;
   */
  readonly pos: number;
  /**
   * @from ReadonlyTextRange
   * @backing getter
   * @reviewed readonly end: number;
   */
  readonly end: number;
  /**
   * @from NodeArray
   * @backing field
   * @reviewed hasTrailingComma?: boolean;
   */
  readonly hasTrailingComma: boolean | undefined;
  /**
   * @from NodeArray
   * @backing field
   * @reviewed transformFlags: number;
   */
  readonly transformFlags: number;
}

// ── Named views of host classes and interfaces (reading rule 4) ─────────────

/** @hostView */
interface API {
  /** @reviewed parseConfigFile(file: DocumentIdentifier): ConfigResponse; */
  parseConfigFile(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed close(): void;
   */
  close(): void;
  /** @reviewed updateSnapshot(params?: FromLSP extends true ? LSPUpdateSnapshotParams : UpdateSnapshotParams): Snapshot; */
  updateSnapshot(...args: unknown[]): unknown;
}

/** @hostView */
interface Snapshot {
  /**
   * @request
   * @reviewed getProjects(): readonly Project[];
   */
  getProjects(): unknown;
  /**
   * @request
   * @reviewed dispose(): void;
   */
  dispose(): void;
  /** @reviewed getDefaultProjectForFile(file: DocumentIdentifier): Project | undefined; */
  getDefaultProjectForFile(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getProject(configFileName: string): Project | undefined;
   */
  getProject(...args: unknown[]): unknown;
}

/** @hostView */
interface Project {
  /** @reviewed readonly checker: Checker; */
  readonly checker: unknown;
  /** @reviewed readonly compilerOptions: CompilerOptions; */
  readonly compilerOptions: unknown;
  /** @reviewed readonly configFileName: string; */
  readonly configFileName: string;
  /** @reviewed readonly program: Program; */
  readonly program: unknown;
  /** @reviewed readonly rootFiles: readonly string[]; */
  readonly rootFiles: readonly string[];
}

/** @hostView */
interface Program {
  /** @reviewed getDeclarationDiagnostics(file?: DocumentIdentifier): readonly Diagnostic[]; */
  getDeclarationDiagnostics(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getGlobalDiagnostics(): readonly Diagnostic[];
   */
  getGlobalDiagnostics(): unknown;
  /**
   * @request
   * @reviewed getProgramDiagnostics(): readonly Diagnostic[];
   */
  getProgramDiagnostics(): unknown;
  /** @reviewed getSemanticDiagnostics(file?: DocumentIdentifier): readonly Diagnostic[]; */
  getSemanticDiagnostics(...args: unknown[]): unknown;
  /** @reviewed getSourceFile(file: DocumentIdentifier): SourceFile | undefined; */
  getSourceFile(...args: unknown[]): unknown;
  /** @reviewed getSourceFileMetadata(fileName: string): SourceFileMetadata | undefined; */
  getSourceFileMetadata(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getSourceFileNames(): readonly string[];
   */
  getSourceFileNames(): readonly string[];
  /** @reviewed getSyntacticDiagnostics(file?: DocumentIdentifier): readonly Diagnostic[]; */
  getSyntacticDiagnostics(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed isSourceFileDefaultLibrary(file: SourceFile): boolean;
   */
  isSourceFileDefaultLibrary(...args: unknown[]): boolean;
}

/** @hostView */
interface Checker {
  /**
   * @request
   * @reviewed getContextualType(node: Expression): Type | undefined;
   */
  getContextualType(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getAliasedSymbol(symbol: Symbol): Symbol;
   */
  getAliasedSymbol(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getConstantValue(node: Node): string | number | undefined;
   */
  getConstantValue(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getExportsOfModule(symbol: Symbol): readonly Symbol[];
   */
  getExportsOfModule(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getImmediateAliasedSymbol(symbol: Symbol): Symbol | undefined;
   */
  getImmediateAliasedSymbol(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getIndexInfosOfType(type: Type): readonly IndexInfo[];
   */
  getIndexInfosOfType(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getNonNullableType(type: Type): Type | undefined;
   */
  getNonNullableType(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getParameterType(signature: Signature, index: number): Type | undefined;
   */
  getParameterType(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getPropertiesOfType(type: Type): readonly Symbol[];
   */
  getPropertiesOfType(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getPropertyOfType(type: Type, name: string): Symbol | undefined;
   */
  getPropertyOfType(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getResolvedSignature(node: Node): Signature | undefined;
   */
  getResolvedSignature(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getReturnTypeOfSignature(signature: Signature): Type | undefined;
   */
  getReturnTypeOfSignature(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getShorthandAssignmentValueSymbol(node: Node): Symbol | undefined;
   */
  getShorthandAssignmentValueSymbol(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getSignaturesOfType(type: Type, kind: SignatureKind): readonly Signature[];
   */
  getSignaturesOfType(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getSymbolAtLocation(node: Node): Symbol | undefined;
   */
  getSymbolAtLocation(node: Node): unknown;
  /**
   * @request
   * @fresh
   * @reviewed getSymbolAtLocation(nodes: readonly Node[]): (Symbol | undefined)[];
   */
  getSymbolAtLocation(nodes: readonly Node[]): unknown[];
  /**
   * @request
   * @reviewed getTypeArguments(type: TypeReference): readonly Type[];
   */
  getTypeArguments(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getTypeAtLocation(node: Node): Type | undefined;
   */
  getTypeAtLocation(node: Node): unknown;
  /**
   * @request
   * @fresh
   * @reviewed getTypeAtLocation(nodes: readonly Node[]): (Type | undefined)[];
   */
  getTypeAtLocation(nodes: readonly Node[]): unknown[];
  /**
   * @request
   * @reviewed getTypeFromTypeNode(node: TypeNode): Type | undefined;
   */
  getTypeFromTypeNode(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getTypeOfSymbol(symbol: Symbol): Type | undefined;
   */
  getTypeOfSymbol(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed getTypePredicateOfSignature(signature: Signature): TypePredicate | undefined;
   */
  getTypePredicateOfSignature(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed isArrayType(type: Type): boolean;
   */
  isArrayType(...args: unknown[]): boolean;
  /**
   * @request
   * @reviewed isTupleType(type: Type): boolean;
   */
  isTupleType(...args: unknown[]): boolean;
  /**
   * @request
   * @reviewed isUndefinedSymbol(symbol: Symbol): boolean;
   */
  isUndefinedSymbol(...args: unknown[]): boolean;
  /**
   * @request
   * @reviewed isUnknownSymbol(symbol: Symbol): boolean;
   */
  isUnknownSymbol(...args: unknown[]): boolean;
  /** @reviewed resolveName(name: string, meaning: SymbolFlags, location?: Node | DocumentPosition, excludeGlobals?: boolean): Symbol | undefined; */
  resolveName(...args: unknown[]): unknown;
  /**
   * @request
   * @reviewed typeToString(type: Type, enclosingDeclaration?: Node, flags?: number): string;
   */
  typeToString(...args: unknown[]): string;
}

/** @hostView */
interface NodeHandle {
  /**
   * @request
   * @reviewed resolve(project?: Project): Node | undefined;
   */
  resolve(...args: unknown[]): unknown;
}

/** @hostView */
interface Symbol {
  /** @reviewed readonly checkFlags: number; */
  readonly checkFlags: number;
  /** @reviewed readonly declarations: readonly NodeHandle[]; */
  readonly declarations: readonly unknown[];
  /** @reviewed readonly flags: SymbolFlags; */
  readonly flags: unknown;
  /** @reviewed readonly id: number; */
  readonly id: number;
  /** @reviewed readonly name: string; */
  readonly name: string;
  /** @reviewed readonly valueDeclaration: NodeHandle | undefined; */
  readonly valueDeclaration: unknown;
  /**
   * @request
   * @table
   * @reviewed getMembers(): ReadonlyMap<__String, Symbol>;
   */
  getMembers(): unknown;
  /**
   * @request
   * @table
   * @reviewed getExports(): ReadonlyMap<__String, Symbol>;
   */
  getExports(): unknown;
}

/** @hostView */
interface Type {
  /** @reviewed readonly flags: TypeFlags; */
  readonly flags: unknown;
  /** @reviewed readonly id: number; */
  readonly id: number;
  /**
   * @request
   * @reviewed getSymbol(): Symbol | undefined;
   */
  getSymbol(): unknown;
  /**
   * @request
   * @reviewed getAliasTypeArguments(): readonly Type[];
   */
  getAliasTypeArguments(): unknown;
  /**
   * @request
   * @reviewed getAliasSymbol(): Symbol | undefined;
   */
  getAliasSymbol(): unknown;
  /**
   * @request
   * @reviewed isErrorType(): boolean;
   */
  isErrorType(): boolean;
}

/**
 * Predicates about `this` (COMPILER-API.md, "Audits of sync members"): omit
 * `parameterIndex`, which the client sets to `0` where upstream declares `undefined`.
 * @hostView
 */
interface ThisTypePredicate {
  /** @reviewed readonly kind: TypePredicateKind.This; */
  readonly kind: unknown;
  /** @reviewed readonly parameterName: undefined; */
  readonly parameterName: undefined;
  /** @reviewed readonly type: Type; */
  readonly type: Type;
}

/** @hostView */
interface AssertsThisTypePredicate {
  /** @reviewed readonly kind: TypePredicateKind.AssertsThis; */
  readonly kind: unknown;
  /** @reviewed readonly parameterName: undefined; */
  readonly parameterName: undefined;
  /** @reviewed readonly type: Type | undefined; */
  readonly type: Type | undefined;
}

/** @hostView */
interface Signature {
  /** @reviewed readonly declaration?: NodeHandle | undefined; */
  readonly declaration?: unknown;
  /**
   * @request
   * @reviewed getParameters(): readonly Symbol[];
   */
  getParameters(): unknown;
  /**
   * @request
   * @reviewed getThisParameter(): Symbol | undefined;
   */
  getThisParameter(): unknown;
  /**
   * @request
   * @reviewed getTypeParameters(): readonly TypeParameter[];
   */
  getTypeParameters(): unknown;
  /** @reviewed readonly thisParameter?: number | undefined; */
  readonly thisParameter?: number | undefined;
}

// ── Stated type guards over `Type` (COMPILER-API.md, T7, C6) ────────────────

/**
 * @statedGuard
 * @reviewed export declare function isUnionType(type: Type): type is UnionType;
 * @impl
 * function isUnionType(type) {
 *     return (type.flags & TypeFlags.Union) !== 0;
 * }
 */
declare function isUnionType(type: Type): boolean;

/**
 * @statedGuard
 * @reviewed export declare function isIntersectionType(type: Type): type is IntersectionType;
 * @impl
 * function isIntersectionType(type) {
 *     return (type.flags & TypeFlags.Intersection) !== 0;
 * }
 */
declare function isIntersectionType(type: Type): boolean;

/**
 * @statedGuard
 * @reviewed export declare function isStringLiteralType(type: Type): type is StringLiteralType;
 * @impl
 * function isStringLiteralType(type) {
 *     return (type.flags & TypeFlags.StringLiteral) !== 0;
 * }
 */
declare function isStringLiteralType(type: Type): boolean;

/**
 * @statedGuard
 * @reviewed export declare function isNumberLiteralType(type: Type): type is NumberLiteralType;
 * @impl
 * function isNumberLiteralType(type) {
 *     return (type.flags & TypeFlags.NumberLiteral) !== 0;
 * }
 */
declare function isNumberLiteralType(type: Type): boolean;

/**
 * @statedGuard
 * @reviewed export declare function isBigIntLiteralType(type: Type): type is BigIntLiteralType;
 * @impl
 * function isBigIntLiteralType(type) {
 *     return (type.flags & TypeFlags.BigIntLiteral) !== 0;
 * }
 */
declare function isBigIntLiteralType(type: Type): boolean;

/**
 * @statedGuard
 * @reviewed export declare function isBooleanLiteralType(type: Type): type is BooleanLiteralType;
 * @impl
 * function isBooleanLiteralType(type) {
 *     return (type.flags & TypeFlags.BooleanLiteral) !== 0;
 * }
 */
declare function isBooleanLiteralType(type: Type): boolean;

/**
 * @statedGuard
 * @reviewed export declare function isTypeReference(type: Type): type is TypeReference;
 * @impl
 * function isTypeReference(type) {
 *     return isObjectType(type) && (type.objectFlags & ObjectFlags.Reference) !== 0;
 * }
 */
declare function isTypeReference(type: Type): boolean;

/**
 * @statedGuard
 * @reviewed export declare function isTupleType(type: Type): type is TupleType;
 * @impl
 * function isTupleType(type) {
 *     return isObjectType(type) && (type.objectFlags & ObjectFlags.Tuple) !== 0;
 * }
 */
declare function isTupleType(type: Type): boolean;

// ── Audited sync implementations (COMPILER-API.md, C7) ──────────────────────

/** @auditedSyncOwner Symbol */
interface SymbolSyncAudit {
  /**
   * @impl
   * getMembers() {
   *         return this.membersCache ??= this.fetchSymbolTable("getMembersOfSymbol");
   *     }
   */
  getMembers(): unknown;

  /**
   * @impl
   * getExports() {
   *         return this.exportsCache ??= this.fetchSymbolTable("getExportsOfSymbol");
   *     }
   */
  getExports(): unknown;

  /**
   * @impl
   * fetchSymbolTable(method) {
   *         const symbols = this.objectRegistry.fetchSymbols(this, method, undefined, this.canonicalProject.id);
   *         const table = new Map();
   *         for (const symbol of symbols) {
   *             table.set(symbol.escapedName, symbol);
   *         }
   *         return table;
   *     }
   */
  fetchSymbolTable(method: string): unknown;
}

/** @auditedSyncOwner SnapshotObjectRegistry */
interface SnapshotObjectRegistrySyncAudit {
  /**
   * @impl
   * fetchSymbols(source, method, handles, projectId) {
   *         if (handles) {
   *             const result = new Array(handles.length);
   *             let allCached = true;
   *             for (let i = 0; i < handles.length; i++) {
   *                 const cached = this.getSymbol(handles[i]);
   *                 if (!cached) {
   *                     allCached = false;
   *                     break;
   *                 }
   *                 result[i] = cached;
   *             }
   *             if (allCached)
   *                 return result;
   *         }
   *         const symbolData = this.client.apiRequest(method, {
   *             snapshot: this.snapshotId,
   *             project: projectId,
   *             objectId: source.id,
   *         });
   *         if (symbolData == null)
   *             return [];
   *         else
   *             return symbolData.map(data => this.getOrCreateSymbol(data));
   *     }
   */
  fetchSymbols(...args: unknown[]): unknown;
}

/** @auditedSyncOwner Checker */
interface CheckerSyncAudit {
  /**
   * @impl
   * getTypePredicateOfSignature(signature) {
   *         const data = this.client.apiRequest("getTypePredicateOfSignature", {
   *             snapshot: this.snapshotId,
   *             project: this.project.id,
   *             signature: signature.id,
   *         });
   *         if (!data)
   *             return undefined;
   *         return {
   *             kind: data.kind,
   *             parameterIndex: data.parameterIndex,
   *             parameterName: data.parameterName,
   *             type: data.type ? this.objectRegistry.getOrCreateType(data.type) : undefined,
   *         };
   *     }
   */
  getTypePredicateOfSignature(signature: unknown): unknown;
}
