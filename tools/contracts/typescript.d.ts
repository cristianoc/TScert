// Human-authored host-family overlay for the TypeScript compiler API
// (`typescript@7.0.2`, COMPILER-API.md, HOST-FAMILIES.md).
//
// Everything trusted from upstream declarations vs modified/restricted,
// typechecked directly against the installed `typescript` package.
// Machine-generated hashes, guard table, and reviewed declaration/JS
// snapshots live beside this file in `typescript.audit.json`
// (`node dev/host-audit.mts lock tools/contracts/typescript.d.ts --write | --check`).

import type * as ts from "typescript/unstable/ast";
import type * as tsSync from "typescript/unstable/sync";
import type { Callbacks, HostRequests, HostTables } from "./helpers.d.ts";

/**
 * @hostPackage typescript@7.0.2
 * @installation tools
 * @marker RemoteNode
 * @tag kind:number:SyntaxKind
 * @tableRules literal, audited, generic(Token, KeywordTypeNode, KeywordExpression), base(NodeBase)
 * @undefinedInputs node
 * @hostNodeBuilders dist/ast/factory.generated.d.ts, dist/ast/clone.d.ts, dist/ast/visitor.generated.d.ts, dist/ast/visitor.d.ts
 * @hostTypeRoots Node, NodeArray, Type
 * @hostNodeList NodeArray
 * @guardsEntry ./unstable/ast
 * @syncEntry ./unstable/sync
 * @openRead kind, getStart, name, close
 * @openReadReceiver body, type
 */
export {};

// ── Host enums read as values (COMPILER-API.md, T5) ─────────────────────────

/** @hostEnum syntaxKind */
type _SyntaxKind = ts.SyntaxKind;
/** @hostEnum nodeFlags */
type _NodeFlags = ts.NodeFlags;
/** @hostEnum typeFlags */
type _TypeFlags = tsSync.TypeFlags;
/** @hostEnum symbolFlags */
type _SymbolFlags = tsSync.SymbolFlags;
/** @hostEnum signatureKind */
type _SignatureKind = tsSync.SignatureKind;
/** @hostEnum elementFlags */
type _ElementFlags = tsSync.ElementFlags;
/** @hostEnum diagnosticCategory */
type _DiagnosticCategory = tsSync.DiagnosticCategory;
/** @hostEnum typePredicateKind */
type _TypePredicateKind = tsSync.TypePredicateKind;

// ── Branded strings erased to `string` in output positions ────────────────────

/** @branded */
type Path = ts.Path;
/** @branded */
type __String = ts.__String;

// ── Family root, omitted members, and node method footprints (T3) ───────────

/** @familyRoot inheritance */
interface Node {
  /**
   * Builds a fresh array on each read (`node.generated.js:221`).
   * @omit allocates
   */
  readonly jsDoc?: readonly ts.Node[] | undefined;

  /**
   * @spec TypeScript 7.0.2 dist/api/node/node.generated.js RemoteNode.forEachChild, getOrCreateChildAtNodeIndex
   * @stores other
   * @callsArgs during
   * @passesOwnAllocations
   */
  forEachChild<T>(
    visitor: (node: ts.Node) => T,
    visitArray?: (nodes: ts.NodeArray<ts.Node>) => T,
  ): Effects<Callbacks, T | undefined>;

  /** @spec TypeScript 7.0.2 dist/api/node/node.generated.js getSourceFile */
  getSourceFile(): Effects<{ onThrow: true }, ts.SourceFile>;

  /**
   * @spec TypeScript 7.0.2 dist/api/node/node.generated.js getStart; dist/ast/astnav.js getTokenPosOfNode; RemoteNode.jsDoc
   * @stores other
   */
  getStart(
    sourceFile?: ts.SourceFile,
    includeJsDocComment?: boolean,
  ): Effects<{ onThrow: true }, number>;

  /** @spec TypeScript 7.0.2 dist/api/node/node.generated.js getFullStart */
  getFullStart(): Effects<{ onThrow: true }, number>;

  /** @spec TypeScript 7.0.2 dist/api/node/node.generated.js getEnd */
  getEnd(): Effects<{ onThrow: true }, number>;

  /** @spec TypeScript 7.0.2 dist/api/node/node.generated.js getWidth */
  getWidth(sourceFile?: ts.SourceFile): Effects<{ onThrow: true }, number>;

  /** @spec TypeScript 7.0.2 dist/api/node/node.generated.js getFullWidth */
  getFullWidth(): Effects<{ onThrow: true }, number>;

  /** @spec TypeScript 7.0.2 dist/api/node/node.generated.js getLeadingTriviaWidth */
  getLeadingTriviaWidth(
    sourceFile?: ts.SourceFile,
  ): Effects<{ onThrow: true }, number>;

  /** @spec TypeScript 7.0.2 dist/api/node/node.generated.js getFullText */
  getFullText(sourceFile?: ts.SourceFile): Effects<{ onThrow: true }, string>;

  /** @spec TypeScript 7.0.2 dist/api/node/node.generated.js getText */
  getText(sourceFile?: ts.SourceFile): Effects<{ onThrow: true }, string>;
}

interface SourceFile {
  /**
   * Mutated lazily by `astnav.js:510-513` (`getOrCreateToken`).
   * @omit assigned
   */
  tokenCache?: Map<string, ts.Node>;

  /**
   * @spec TypeScript 7.0.2 dist/api/node/node.js RemoteSourceFile.getLineStarts
   * @stores other
   */
  getLineAndCharacterOfPosition(
    position: number,
  ): Effects<{ onThrow: true }, ts.LineAndCharacter>;
}

// ── Audited shapes for runtime tags absent from upstream `.d.ts` ────────────

/**
 * JavaScript JSDoc `@typedef` / `@callback` statement (`SyntaxKind` 345).
 * @auditedShape JSTypeAliasDeclaration
 * @bases DeclarationBase, StatementBase, ModifiersBase
 */
interface JSTypeAliasDeclaration {
  /** @from TypeAliasDeclaration */
  readonly name: ts.Identifier;
  /** @from TypeAliasDeclaration */
  readonly typeParameters?: ts.NodeArray<ts.TypeParameterDeclaration>;
  /** @from TypeAliasDeclaration */
  readonly type: ts.TypeNode;
}

/**
 * JavaScript JSDoc `@import` statement (`SyntaxKind` 346).
 * @auditedShape JSImportDeclaration
 * @bases DeclarationBase, StatementBase, ModifiersBase
 */
interface JSImportDeclaration {
  /** @from ImportDeclaration */
  readonly importClause?: ts.ImportClause;
  /** @from ImportDeclaration */
  readonly moduleSpecifier: ts.Expression;
  /** @from ImportDeclaration */
  readonly attributes?: ts.ImportAttributes;
}

// ── Corrections: fields required in upstream `.d.ts` but absent at run time ─

/** @corrections */
declare namespace Corrections {
  interface PropertySignature {
    /** @from PropertySignatureDeclaration */
    readonly initializer?: ts.Expression;
  }
  interface PropertyAssignment {
    /** @from PropertyAssignment */
    readonly type?: ts.TypeNode;
  }
  interface ShorthandPropertyAssignment {
    /** @from ShorthandPropertyAssignment */
    readonly type?: ts.TypeNode;
  }
  interface ExportAssignment {
    /** @from ExportAssignment */
    readonly type?: ts.TypeNode;
  }
  interface DefaultClause {
    /** @from DefaultClause */
    readonly expression?: ts.Expression;
  }
  interface NoSubstitutionTemplateLiteral {
    /** @from TemplateLiteralLikeNodeBase */
    readonly rawText?: string;
    /** @from TemplateLiteralLikeNodeBase */
    readonly templateFlags?: ts.TokenFlags;
  }
  interface SourceFile {
    /** @from Node */
    readonly parent?: ts.Node;
  }
  interface TaggedTemplateExpression {
    /** @from TaggedTemplateExpression */
    readonly questionDotToken?: ts.QuestionDotToken;
  }
  interface JSDocTemplateTag {
    /** @from JSDocTemplateTag */
    readonly constraint?: ts.Node;
  }
}

// ── NodeArray own members (COMPILER-API.md, T4) ─────────────────────────────

/** @nodeListMembers */
interface NodeArray {
  /**
   * @from ReadonlyTextRange
   * @backing getter
   */
  readonly pos: number;
  /**
   * @from ReadonlyTextRange
   * @backing getter
   */
  readonly end: number;
  /**
   * @from NodeArray
   * @backing field
   */
  readonly hasTrailingComma: boolean | undefined;
  /**
   * @from NodeArray
   * @backing field
   */
  readonly transformFlags: number;
}

// ── Trusted views of host classes and interfaces (reading rule 4) ───────────

/** @hostView API */
type APIView = Pick<tsSync.API, "parseConfigFile" | "updateSnapshot"> &
  HostRequests<Pick<tsSync.API, "close">>;

/** @hostView Snapshot */
type SnapshotView = Pick<tsSync.Snapshot, "getDefaultProjectForFile"> &
  HostRequests<Pick<tsSync.Snapshot, "getProjects" | "dispose" | "getProject">>;

/** @hostView Project */
type ProjectView = Pick<
  tsSync.Project,
  "checker" | "compilerOptions" | "configFileName" | "program" | "rootFiles"
>;

/** @hostView Program */
type ProgramView = Pick<
  tsSync.Program,
  | "getDeclarationDiagnostics"
  | "getSemanticDiagnostics"
  | "getSourceFile"
  | "getSourceFileMetadata"
  | "getSyntacticDiagnostics"
> &
  HostRequests<
    Pick<
      tsSync.Program,
      | "getGlobalDiagnostics"
      | "getProgramDiagnostics"
      | "getSourceFileNames"
      | "isSourceFileDefaultLibrary"
    >
  >;

/** @hostView Checker */
type CheckerView = Pick<tsSync.Checker, "resolveName"> &
  HostRequests<
    Pick<
      tsSync.Checker,
      | "getContextualType"
      | "getAliasedSymbol"
      | "getConstantValue"
      | "getExportsOfModule"
      | "getImmediateAliasedSymbol"
      | "getIndexInfosOfType"
      | "getNonNullableType"
      | "getParameterType"
      | "getPropertiesOfType"
      | "getPropertyOfType"
      | "getResolvedSignature"
      | "getReturnTypeOfSignature"
      | "getShorthandAssignmentValueSymbol"
      | "getSignaturesOfType"
      | "getTypeArguments"
      | "getTypeFromTypeNode"
      | "getTypePredicateOfSignature"
      | "isArrayType"
      | "isTupleType"
      | "isUndefinedSymbol"
      | "isUnknownSymbol"
      | "typeToString"
    >
  > & {
    /** @request */
    getSymbolAtLocation(node: ts.Node): tsSync.Symbol | undefined;
    /**
     * @request
     * @fresh
     */
    getSymbolAtLocation(
      nodes: readonly ts.Node[],
    ): (tsSync.Symbol | undefined)[];
    /** @request */
    getTypeAtLocation(node: ts.Node): tsSync.Type | undefined;
    /**
     * @request
     * @fresh
     */
    getTypeAtLocation(nodes: readonly ts.Node[]): (tsSync.Type | undefined)[];
    /** @request */
    getTypeOfSymbol(symbol: tsSync.Symbol): tsSync.Type | undefined;
  };

/** @hostView NodeHandle */
type NodeHandleView = HostRequests<Pick<tsSync.NodeHandle, "resolve">>;

/** @hostView Symbol */
type SymbolView = Pick<
  tsSync.Symbol,
  "checkFlags" | "declarations" | "flags" | "id" | "name" | "valueDeclaration"
> &
  HostTables<Pick<tsSync.Symbol, "getMembers" | "getExports">>;

/** @hostView Type */
type TypeView = Pick<tsSync.Type, "flags" | "id"> &
  HostRequests<
    Pick<
      tsSync.Type,
      "getSymbol" | "getAliasTypeArguments" | "getAliasSymbol" | "isErrorType"
    >
  >;

/**
 * Predicates about `this` (COMPILER-API.md, "Audits of sync members"): omit
 * `parameterIndex`, which the client sets to `0` where upstream declares `undefined`.
 * @hostView ThisTypePredicate
 */
type ThisTypePredicateView = Pick<
  tsSync.ThisTypePredicate,
  "kind" | "parameterName" | "type"
>;

/** @hostView AssertsThisTypePredicate */
type AssertsThisTypePredicateView = Pick<
  tsSync.AssertsThisTypePredicate,
  "kind" | "parameterName" | "type"
>;

/** @hostView Signature */
type SignatureView = Pick<tsSync.Signature, "declaration" | "thisParameter"> &
  HostRequests<
    Pick<
      tsSync.Signature,
      "getParameters" | "getThisParameter" | "getTypeParameters"
    >
  >;

// ── Stated type guards over `Type` (COMPILER-API.md, T7, C6) ────────────────

/** @statedGuard */
declare function isUnionType(type: tsSync.Type): type is tsSync.UnionType;
/** @statedGuard */
declare function isIntersectionType(
  type: tsSync.Type,
): type is tsSync.IntersectionType;
/** @statedGuard */
declare function isStringLiteralType(
  type: tsSync.Type,
): type is tsSync.StringLiteralType;
/** @statedGuard */
declare function isNumberLiteralType(
  type: tsSync.Type,
): type is tsSync.NumberLiteralType;
/** @statedGuard */
declare function isBigIntLiteralType(
  type: tsSync.Type,
): type is tsSync.BigIntLiteralType;
/** @statedGuard */
declare function isBooleanLiteralType(
  type: tsSync.Type,
): type is tsSync.BooleanLiteralType;
/** @statedGuard */
declare function isTypeReference(
  type: tsSync.Type,
): type is tsSync.TypeReference;
/** @statedGuard */
declare function isTupleType(type: tsSync.Type): type is tsSync.TupleType;

// ── Audited sync implementations (COMPILER-API.md, C7) ──────────────────────

/** @auditedSync Symbol */
type AuditedSymbolSync = "getMembers" | "getExports" | "fetchSymbolTable";
/** @auditedSync SnapshotObjectRegistry */
type AuditedRegistrySync = "fetchSymbols";
/** @auditedSync Checker */
type AuditedCheckerSync = "getTypePredicateOfSignature";
