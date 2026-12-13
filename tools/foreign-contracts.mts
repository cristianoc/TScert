/** Declarative `.d.ts` foreign contract loader (docs/drafts/declarative-foreign-contracts.md;
 * SOURCE-CONTRACTS.md, "Prototype contracts", "Library globals", "Library modules").
 *
 * Reads standard `.d.ts` files (typechecked by `tools/tsconfig.json` against
 * `tools/resolvable.d.ts`) containing `interface`, `declare namespace`, and
 * `declare module` declarations annotated with TScert's type wrappers
 * (`Effects<P, T>`, `Fresh<T>`, `Dense<T>`, `Sparse<T>`, `SafeInt`, `NonHost`)
 * and JSDoc tags (`@spec`, `@reviewed`, `@from`, `@onThrow`, `@stores`,
 * `@callsArgs`, `@passesOwnAllocations`, `@requires`, `@ensures`, `@host`).
 *
 * Uses TypeScript 7's official lexical scanner (`typescript/unstable/ast/scanner`)
 * synchronously so loading static contract files never spawns a `tsgo` process
 * or perturbs compiler telemetry, while delegating clause elaboration to
 * `nativeBounds` (`tools/named-record.mts`), effect attachment to
 * `withConditions` / `footprintEffect` (`tools/type-graph.mts`), and trust
 * checks to `checkTrust` (`tools/builtin-trust.mts`). */
import { SyntaxKind } from "typescript/unstable/ast";
import { createScanner, type Scanner } from "typescript/unstable/ast/scanner";
import { readBytes } from "./files.mts";
import type { CallEffect, ClosedFootprint, TypeTerm } from "./declaration-types.mts";
import { emptyEffect, footprintEffect, ordinaryEffect, withConditions, type ArrayPresence } from "./type-graph.mts";
import { ensuresTags, requiresTags } from "./bound-annotations.mts";
import { nativeBounds } from "./named-record.mts";
import { checkTrust, type BuiltinTrust } from "./builtin-trust.mts";
import { transparent, type HostClass } from "./host-operations.mts";
import type { PrimitiveKind, SpecEntry } from "./array-prototype.mts";
import type { GlobalEntry } from "./library-globals.mts";
import type { ModuleEntry } from "./library-modules.mts";

type AtomName = Extract<TypeTerm, { k: "atom" }>["name"];
type Change = "keep" | "init" | "scalar" | "extend" | "grow" | "any";

const spanZero: [number, number] = [0, 0];
const contractHost: HostClass = transparent("its contract holds of any value of its parameter types");
const atom = (name: AtomName): TypeTerm => ({ k: "atom", name, span: spanZero });
const optionalTerm = (type: TypeTerm): TypeTerm =>
  type.k === "union" ? { k: "union", parts: [...type.parts, atom("undefined")], span: spanZero }
  : { k: "union", parts: [type, atom("undefined")], span: spanZero };

const knownTags = new Set([
  "spec", "reviewed", "from", "onThrow", "stores", "callsArgs",
  "passesOwnAllocations", "requires", "ensures", "host",
]);

type ParsedJsDoc = {
  readonly tags: Map<string, string[]>;
  readonly requires: string[];
  readonly ensures: string[];
};

/** Parse all `@tag` entries from the last JSDoc comment in `trivia`, refusing
 * any unrecognised tag so typos (`@ensure`, `@require`) fail at load time. */
function parseJsDoc(trivia: string, where: string): ParsedJsDoc {
  const tags = new Map<string, string[]>();
  const open = trivia.lastIndexOf("/**");
  const close = open < 0 ? -1 : trivia.indexOf("*/", open + 3);
  if (open >= 0 && close >= 0) {
    const lines = trivia.slice(open + 3, close).split("\n").map(l => l.replace(/^\s*\*?\s?/, ""));
    let currentName: string | null = null;
    let currentLines: string[] = [];
    const flush = (): void => {
      if (currentName === null) return;
      const list = tags.get(currentName) ?? [];
      list.push(currentLines.join("\n").trim());
      tags.set(currentName, list);
      currentName = null;
      currentLines = [];
    };
    for (const line of lines) {
      const m = /^@(\w+)\b(.*)$/.exec(line.trim());
      if (m !== null) {
        flush();
        const name = m[1] ?? "";
        if (!knownTags.has(name)) throw Error(`${where}: unknown foreign-contract tag @${name}`);
        currentName = name;
        currentLines = [(m[2] ?? "").trim()];
      } else if (currentName !== null) {
        currentLines.push(line);
      }
    }
    flush();
  }
  return { tags, requires: requiresTags(trivia), ensures: ensuresTags(trivia) };
}

function singleTag(doc: ParsedJsDoc, name: string, where: string): string | undefined {
  const values = doc.tags.get(name);
  if (values === undefined || values.length === 0) return undefined;
  if (values.length > 1) throw Error(`${where}: duplicate @${name} tag`);
  return values[0];
}

function trustFromDoc(doc: ParsedJsDoc, where: string, effects: readonly (CallEffect | undefined)[]): BuiltinTrust {
  const spec = singleTag(doc, "spec", where);
  const onThrowRaw = singleTag(doc, "onThrow", where) ?? "top";
  const storesRaw = singleTag(doc, "stores", where) ?? "operands";
  const callsArgsRaw = singleTag(doc, "callsArgs", where) ?? "during";
  const passesOwnAllocations = doc.tags.has("passesOwnAllocations");
  return checkTrust(where, { onThrow: onThrowRaw, stores: storesRaw, callsArgs: callsArgsRaw, passesOwnAllocations, spec }, effects);
}

const parseChange = (text: string): Change | null =>
  text === "keep" || text === "init" || text === "scalar" || text === "extend" || text === "grow" || text === "any" ? text : null;
const onValue = (c: Change): ClosedFootprint["value"] => c === "extend" || c === "grow" ? "scalar" : c;
const onSpine = (c: Change): ClosedFootprint["spine"] => c === "init" || c === "scalar" ? "keep" : c;

const primitiveReceivers: ReadonlyMap<string, TypeTerm> = new Map<string, TypeTerm>([
  ["String", atom("string")],
  ["Number", atom("number")],
  ["BigInt", atom("bigint")],
  ["Boolean", atom("boolean")],
]);

type ParsedReturn = {
  readonly result: TypeTerm;
  readonly effect: CallEffect | undefined;
  readonly hasWrapper: boolean;
};

type ParsedCallable = {
  readonly name: string;
  readonly binders: string[];
  readonly paramNames: string[];
  readonly params: TypeTerm[];
  readonly rest: TypeTerm | null;
  readonly result: TypeTerm;
  readonly effect: CallEffect | undefined;
  readonly explicitEffect: boolean;
  readonly hasBounds: boolean;
  readonly hasWrapper: boolean;
  readonly doc: ParsedJsDoc;
  readonly rawText: string;
};

class ContractParser {
  private readonly text: string;
  private readonly fileName: string;
  private readonly scanner: Scanner;
  private token: SyntaxKind;
  private readonly aliases: Map<string, TypeTerm> = new Map<string, TypeTerm>();

  constructor(text: string, fileName: string) {
    this.text = text;
    this.fileName = fileName;
    this.scanner = createScanner(true, undefined, text);
    this.token = this.scanner.scan();
  }

  private fail(msg: string): never {
    const pos = this.scanner.getTokenStart();
    const line = this.text.slice(0, pos).split("\n").length;
    throw Error(`${this.fileName}:${line}: ${msg} (at ${JSON.stringify(this.scanner.getTokenText())})`);
  }

  private current(): SyntaxKind {
    return this.token;
  }

  private next(): SyntaxKind {
    this.token = this.scanner.scan();
    return this.token;
  }

  private expect(kind: SyntaxKind, what: string): void {
    if (this.current() !== kind) this.fail(`expected ${what}`);
    this.next();
  }

  private isWord(word: string): boolean {
    const k = this.current();
    return this.scanner.getTokenText() === word &&
      (k === SyntaxKind.Identifier || k >= SyntaxKind.FirstKeyword && k <= SyntaxKind.LastKeyword);
  }

  private takeName(): string {
    const k = this.current();
    if (k !== SyntaxKind.Identifier && !(k >= SyntaxKind.FirstKeyword && k <= SyntaxKind.LastKeyword))
      this.fail("expected an identifier");
    const name = this.scanner.getTokenText();
    this.next();
    return name;
  }

  private triviaBefore(): string {
    return this.text.slice(this.scanner.getTokenFullStart(), this.scanner.getTokenStart());
  }

  parseFile(): ForeignContracts {
    const interfaces = new Map<string, SpecEntry[]>();
    const globals: GlobalEntry[] = [];
    const modules: ModuleEntry[] = [];
    while (this.current() !== SyntaxKind.EndOfFile) {
      if (this.current() === SyntaxKind.ExportKeyword) {
        this.next();
        this.expect(SyntaxKind.OpenBraceToken, "'{' after export");
        this.expect(SyntaxKind.CloseBraceToken, "'}' in export {}");
        this.expect(SyntaxKind.SemicolonToken, "';' after export {}");
      } else if (this.current() === SyntaxKind.TypeKeyword) {
        this.next();
        const name = this.takeName();
        if (this.current() === SyntaxKind.LessThanToken) this.fail(`generic contract alias ${name} is not supported`);
        this.expect(SyntaxKind.EqualsToken, "'=' in type alias");
        const { type } = this.parseType([]);
        this.expect(SyntaxKind.SemicolonToken, "';' after type alias");
        this.aliases.set(name, type);
      } else if (this.current() === SyntaxKind.InterfaceKeyword) {
        this.parseInterface(interfaces);
      } else if (this.current() === SyntaxKind.DeclareKeyword) {
        this.next();
        if (this.current() === SyntaxKind.NamespaceKeyword) {
          globals.push(...this.parseNamespace());
        } else if (this.current() === SyntaxKind.ModuleKeyword) {
          modules.push(...this.parseModule());
        } else {
          this.fail("expected 'namespace' or 'module' after 'declare'");
        }
      } else {
        this.fail("unsupported top-level declaration in foreign contract file");
      }
    }
    return { interfaces, globals, modules };
  }

  private parseTypeParams(): string[] {
    if (this.current() !== SyntaxKind.LessThanToken) return [];
    this.next();
    const names: string[] = [];
    while (this.current() !== SyntaxKind.GreaterThanToken) {
      names.push(this.takeName());
      if (this.current() === SyntaxKind.CommaToken) this.next();
      else break;
    }
    this.expect(SyntaxKind.GreaterThanToken, "'>'");
    return names;
  }

  private parseInterface(out: Map<string, SpecEntry[]>): void {
    this.expect(SyntaxKind.InterfaceKeyword, "'interface'");
    const ifaceName = this.takeName();
    const ifaceBinders = this.parseTypeParams();
    this.expect(SyntaxKind.OpenBraceToken, "'{'");
    const receiver = primitiveReceivers.get(ifaceName);
    const groups: { name: string; overloads: ParsedCallable[] }[] = [];
    while (this.current() !== SyntaxKind.CloseBraceToken) {
      const callable = this.parseCallable(receiver, ifaceBinders, `${this.fileName}:${ifaceName}`);
      const last = groups.at(-1);
      if (last !== undefined && last.name === callable.name) last.overloads.push(callable);
      else groups.push({ name: callable.name, overloads: [callable] });
    }
    this.expect(SyntaxKind.CloseBraceToken, "'}'");
    const entries = out.get(ifaceName) ?? [];
    for (const group of groups) {
      const where = `${this.fileName}:${ifaceName}.${group.name}`;
      const first = group.overloads[0];
      if (first === undefined) continue;
      for (let i = 1; i < group.overloads.length; i++) {
        const extra = group.overloads[i];
        if (extra !== undefined && (extra.doc.tags.has("spec") || extra.doc.tags.has("reviewed") || extra.doc.tags.has("from")))
          throw Error(`${where}: @spec, @reviewed, and @from belong on the first overload only`);
      }
      const from = singleTag(first.doc, "from", where) ?? ifaceName;
      const reviewedTag = singleTag(first.doc, "reviewed", where);
      const signature = reviewedTag ?? first.rawText;
      const needsStated = group.overloads.length > 1 || reviewedTag !== undefined || first.hasWrapper || first.hasBounds;
      if (!needsStated) {
        const trust = trustFromDoc(first.doc, where, [undefined]);
        entries.push({ name: group.name, from, trust, signature });
        continue;
      }
      // A single overload with an explicit effect and no preconditions also sets
      // `entry.effect` so dynamic sibling overloads (such as String.prototype.split's
      // literal-separator form) inherit it.
      const single = group.overloads.length === 1 ? first : undefined;
      const hoistEffect = single !== undefined && single.explicitEffect && !single.hasBounds ? single.effect : undefined;
      const stated = group.overloads.map(o => ({
        params: o.params,
        ...(o.rest === null ? {} : { rest: o.rest }),
        result: o.result,
        ...(hoistEffect === undefined && o.effect !== undefined ? { effect: o.effect } : {}),
      }));
      const trustEffects = stated.map(s => s.effect ?? hoistEffect);
      const trust = trustFromDoc(first.doc, where, trustEffects);
      entries.push({
        name: group.name,
        from,
        trust,
        signature,
        ...(hoistEffect === undefined ? {} : { effect: hoistEffect }),
        stated,
      });
    }
    out.set(ifaceName, entries);
  }

  private parseNamespace(): GlobalEntry[] {
    this.expect(SyntaxKind.NamespaceKeyword, "'namespace'");
    const globalName = this.takeName();
    this.expect(SyntaxKind.OpenBraceToken, "'{'");
    const entries: GlobalEntry[] = [];
    while (this.current() !== SyntaxKind.CloseBraceToken) {
      if (this.current() === SyntaxKind.FunctionKeyword) {
        const trivia = this.triviaBefore();
        this.next();
        const callable = this.parseCallable(undefined, [], `${this.fileName}:${globalName}`, trivia);
        const where = `${this.fileName}:${globalName}.${callable.name}`;
        const reviewed = singleTag(callable.doc, "reviewed", where);
        if (reviewed === undefined) throw Error(`${where}: namespace declaration requires @reviewed`);
        const hostTag = singleTag(callable.doc, "host", where);
        const host: HostClass = hostTag === undefined ? contractHost : transparent(hostTag);
        const trust = trustFromDoc(callable.doc, where, [callable.effect]);
        entries.push({
          host,
          trust,
          global: globalName,
          member: callable.name,
          signature: reviewed,
          ...(callable.effect === undefined ? {} : { effect: callable.effect }),
        });
      } else if (this.current() === SyntaxKind.ConstKeyword) {
        const trivia = this.triviaBefore();
        this.next();
        const member = this.takeName();
        const where = `${this.fileName}:${globalName}.${member}`;
        this.expect(SyntaxKind.ColonToken, "':' in const declaration");
        this.parseType([]);
        this.expect(SyntaxKind.SemicolonToken, "';' after const declaration");
        const doc = parseJsDoc(trivia, where);
        const reviewed = singleTag(doc, "reviewed", where);
        if (reviewed === undefined) throw Error(`${where}: namespace constant requires @reviewed`);
        const hostTag = singleTag(doc, "host", where);
        const host: HostClass = hostTag === undefined ? contractHost : transparent(hostTag);
        const trust = trustFromDoc(doc, where, [undefined]);
        entries.push({ host, trust, global: globalName, member, signature: reviewed });
      } else {
        this.fail(`unsupported statement in namespace ${globalName}`);
      }
    }
    this.expect(SyntaxKind.CloseBraceToken, "'}'");
    return entries;
  }

  private parseModule(): ModuleEntry[] {
    this.expect(SyntaxKind.ModuleKeyword, "'module'");
    if (this.current() !== SyntaxKind.StringLiteral) this.fail("expected string module specifier");
    const rawModule = this.scanner.getTokenValue();
    this.next();
    const moduleName = rawModule.startsWith("node:") ? rawModule.slice(5) : rawModule;
    this.expect(SyntaxKind.OpenBraceToken, "'{'");
    const entries: ModuleEntry[] = [];
    while (this.current() !== SyntaxKind.CloseBraceToken) {
      const trivia = this.triviaBefore();
      const start = this.scanner.getTokenStart();
      if (this.current() === SyntaxKind.ExportKeyword) this.next();
      this.expect(SyntaxKind.FunctionKeyword, "'function'");
      const callable = this.parseCallable(undefined, [], `${this.fileName}:${rawModule}`, trivia, start);
      const where = `${this.fileName}:${rawModule}.${callable.name}`;
      const reviewed = singleTag(callable.doc, "reviewed", where) ?? callable.rawText;
      const trust = trustFromDoc(callable.doc, where, [callable.effect]);
      entries.push({
        trust,
        module: moduleName,
        name: callable.name,
        signature: reviewed,
        stated: {
          binders: callable.binders,
          params: callable.params,
          ...(callable.rest === null ? {} : { rest: callable.rest }),
          result: callable.result,
        },
        ...(callable.effect === undefined ? {} : { effect: callable.effect }),
      });
    }
    this.expect(SyntaxKind.CloseBraceToken, "'}'");
    return entries;
  }

  private parseCallable(
      receiver: TypeTerm | undefined,
      outerBinders: readonly string[],
      prefix: string,
      givenTrivia?: string,
      givenStart?: number,
  ): ParsedCallable {
    const trivia = givenTrivia ?? this.triviaBefore();
    const start = givenStart ?? this.scanner.getTokenStart();
    const name = this.takeName();
    const where = `${prefix}.${name}`;
    const doc = parseJsDoc(trivia, where);
    const ownBinders = this.parseTypeParams();
    const binders = [...ownBinders, ...outerBinders];
    this.expect(SyntaxKind.OpenParenToken, "'('");
    const paramNames: string[] = [];
    const params: TypeTerm[] = [];
    let rest: TypeTerm | null = null;
    let hasWrapper = false;
    while (this.current() !== SyntaxKind.CloseParenToken) {
      const isRest = this.current() === SyntaxKind.DotDotDotToken;
      if (isRest) this.next();
      const paramName = this.takeName();
      const optional = this.current() === SyntaxKind.QuestionToken;
      if (optional) this.next();
      this.expect(SyntaxKind.ColonToken, `':' after parameter ${paramName}`);
      const parsed = this.parseType(binders);
      if (parsed.hasWrapper) hasWrapper = true;
      if (isRest) {
        if (parsed.type.k !== "array") this.fail(`rest parameter ${paramName} must have an array type`);
        rest = parsed.type.element;
      } else {
        paramNames.push(paramName);
        params.push(optional ? optionalTerm(parsed.type) : parsed.type);
      }
      if (this.current() === SyntaxKind.CommaToken) this.next();
      else break;
    }
    this.expect(SyntaxKind.CloseParenToken, "')'");
    this.expect(SyntaxKind.ColonToken, "':' before return type");
    const ret = this.parseReturnType(binders);
    if (ret.hasWrapper) hasWrapper = true;
    const end = this.scanner.getTokenEnd();
    this.expect(SyntaxKind.SemicolonToken, "';'");
    const rawText = this.text.slice(start, end).trim();
    const hasBounds = doc.requires.length > 0 || doc.ensures.length > 0;
    let effect = ret.effect;
    if (hasBounds) {
      if (rest !== null) throw Error(`${where}: bound clauses require plain fixed parameters`);
      const namedParams: [string, TypeTerm][] = [];
      for (let i = 0; i < paramNames.length; i++) {
        const pn = paramNames[i];
        const pt = params[i];
        if (pn !== undefined && pt !== undefined) namedParams.push([pn, pt]);
      }
      const bounds = nativeBounds({
        ...(receiver === undefined ? {} : { receiver }),
        params: namedParams,
        result: ret.result,
        requires: doc.requires,
        ensures: doc.ensures,
      });
      effect = withConditions(effect ?? ordinaryEffect, bounds.pre, bounds.ensures);
    }
    return {
      name,
      binders: ownBinders,
      paramNames,
      params,
      rest,
      result: ret.result,
      effect,
      explicitEffect: ret.effect !== undefined,
      hasBounds,
      hasWrapper,
      doc,
      rawText,
    };
  }

  private parseReturnType(binders: readonly string[]): ParsedReturn {
    if (this.isWord("Effects")) {
      this.next();
      this.expect(SyntaxKind.LessThanToken, "'<' after Effects");
      const frame = this.parseFrameLiteral();
      this.expect(SyntaxKind.CommaToken, "',' in Effects<P, T>");
      let fresh = false;
      let inner: { type: TypeTerm; hasWrapper: boolean };
      if (this.isWord("Fresh")) {
        fresh = true;
        inner = this.parseFresh(binders);
      } else {
        inner = this.parseType(binders);
      }
      this.expect(SyntaxKind.GreaterThanToken, "'>' closing Effects");
      const effect = !fresh && !frame.onThrow && frame.footprint.value === "keep" && frame.footprint.spine === "keep" &&
          frame.footprint.view === undefined
        ? emptyEffect
        : footprintEffect(frame.footprint, { onThrow: frame.onThrow, fresh });
      return { result: inner.type, effect, hasWrapper: true };
    }
    if (this.isWord("Fresh")) {
      const inner = this.parseFresh(binders);
      return {
        result: inner.type,
        effect: footprintEffect({ value: "any", spine: "any" }, { fresh: true }),
        hasWrapper: true,
      };
    }
    const parsed = this.parseType(binders);
    return { result: parsed.type, effect: undefined, hasWrapper: parsed.hasWrapper };
  }

  private parseFresh(binders: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    this.next();
    this.expect(SyntaxKind.LessThanToken, "'<' after Fresh");
    const inner = this.parseType(binders);
    this.expect(SyntaxKind.GreaterThanToken, "'>' closing Fresh");
    if (inner.type.k !== "array") this.fail("`Fresh` requires an array type");
    return { type: inner.type, hasWrapper: true };
  }

  private parseFrameLiteral(): { footprint: ClosedFootprint; onThrow: boolean } {
    this.expect(SyntaxKind.OpenBraceToken, "'{' in Effects frame");
    let value: ClosedFootprint["value"] = "keep";
    let spine: ClosedFootprint["spine"] = "keep";
    let view: ClosedFootprint["spine"] | undefined;
    let onThrow = false;
    while (this.current() !== SyntaxKind.CloseBraceToken) {
      let key: string;
      if (this.current() === SyntaxKind.StringLiteral) {
        key = this.scanner.getTokenValue();
        this.next();
      } else {
        key = this.takeName();
      }
      this.expect(SyntaxKind.ColonToken, `':' after frame key ${key}`);
      if (key === "onThrow") {
        this.expect(SyntaxKind.TrueKeyword, "'true' for onThrow");
        onThrow = true;
      } else {
        if (this.current() !== SyntaxKind.StringLiteral) this.fail(`expected change string for ${key}`);
        const change = parseChange(this.scanner.getTokenValue());
        this.next();
        if (change === null) this.fail(`invalid change for ${key}`);
        if (key === "values" || key === "fields") value = onValue(change);
        else if (key === "spines") spine = onSpine(change);
        else if (key === "views") view = onSpine(change);
        else if (key === "else") { value = onValue(change); spine = onSpine(change); }
        else this.fail(`unsupported Effects frame key ${key}`);
      }
      if (this.current() === SyntaxKind.SemicolonToken || this.current() === SyntaxKind.CommaToken) this.next();
    }
    this.expect(SyntaxKind.CloseBraceToken, "'}' closing Effects frame");
    return {
      footprint: view === undefined ? { value, spine } : { value, spine, view },
      onThrow,
    };
  }

  private parseType(binders: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    return this.parseUnion(binders);
  }

  private parseUnion(binders: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    if (this.current() === SyntaxKind.BarToken) this.next();
    const first = this.parseIntersection(binders);
    if (this.current() !== SyntaxKind.BarToken) return first;
    const parts: TypeTerm[] = [first.type];
    let hasWrapper = first.hasWrapper;
    while (this.current() === SyntaxKind.BarToken) {
      this.next();
      const next = this.parseIntersection(binders);
      parts.push(next.type);
      if (next.hasWrapper) hasWrapper = true;
    }
    return { type: { k: "union", parts, span: spanZero }, hasWrapper };
  }

  private parseIntersection(binders: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    const first = this.parsePrefix(binders);
    if (this.current() !== SyntaxKind.AmpersandToken) return first;
    const parts: TypeTerm[] = [first.type];
    let hasWrapper = first.hasWrapper;
    while (this.current() === SyntaxKind.AmpersandToken) {
      this.next();
      const next = this.parsePrefix(binders);
      parts.push(next.type);
      if (next.hasWrapper) hasWrapper = true;
    }
    return { type: { k: "intersection", parts, span: spanZero }, hasWrapper };
  }

  private parsePrefix(binders: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    if (this.current() === SyntaxKind.ReadonlyKeyword) {
      this.next();
      const inner = this.parsePostfix(binders);
      if (inner.type.k !== "array") this.fail("`readonly` applies to an array type");
      return { type: { ...inner.type, readonly: true }, hasWrapper: inner.hasWrapper };
    }
    return this.parsePostfix(binders);
  }

  private parsePostfix(binders: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    let cur = this.parsePrimary(binders);
    while (this.current() === SyntaxKind.OpenBracketToken) {
      this.next();
      this.expect(SyntaxKind.CloseBracketToken, "']' in array type");
      cur = {
        type: { k: "array", presence: "readable", readonly: false, element: cur.type, span: spanZero },
        hasWrapper: cur.hasWrapper,
      };
    }
    return cur;
  }

  private parsePrimary(binders: readonly string[]): { type: TypeTerm; hasWrapper: boolean } {
    const t = this.current();
    if (t === SyntaxKind.OpenParenToken) {
      this.next();
      const inner = this.parseType(binders);
      this.expect(SyntaxKind.CloseParenToken, "')'");
      return inner;
    }
    if (t === SyntaxKind.StringKeyword) { this.next(); return { type: atom("string"), hasWrapper: false }; }
    if (t === SyntaxKind.NumberKeyword) { this.next(); return { type: atom("number"), hasWrapper: false }; }
    if (t === SyntaxKind.BooleanKeyword) { this.next(); return { type: atom("boolean"), hasWrapper: false }; }
    if (t === SyntaxKind.BigIntKeyword) { this.next(); return { type: atom("bigint"), hasWrapper: false }; }
    if (t === SyntaxKind.SymbolKeyword) { this.next(); return { type: atom("symbol"), hasWrapper: false }; }
    if (t === SyntaxKind.UndefinedKeyword) { this.next(); return { type: atom("undefined"), hasWrapper: false }; }
    if (t === SyntaxKind.NullKeyword) { this.next(); return { type: atom("null"), hasWrapper: false }; }
    if (t === SyntaxKind.VoidKeyword) { this.next(); return { type: atom("void"), hasWrapper: false }; }
    if (t === SyntaxKind.NeverKeyword) { this.next(); return { type: atom("never"), hasWrapper: false }; }
    if (t === SyntaxKind.UnknownKeyword) { this.next(); return { type: atom("unknown"), hasWrapper: false }; }
    if (t === SyntaxKind.ObjectKeyword) { this.next(); return { type: atom("object"), hasWrapper: false }; }
    if (t === SyntaxKind.TrueKeyword) { this.next(); return { type: { k: "literal", name: "true", text: "true", span: spanZero }, hasWrapper: false }; }
    if (t === SyntaxKind.FalseKeyword) { this.next(); return { type: { k: "literal", name: "false", text: "false", span: spanZero }, hasWrapper: false }; }
    if (t === SyntaxKind.StringLiteral) {
      const value = this.scanner.getTokenValue();
      this.next();
      return { type: { k: "literal", name: "string", text: value, span: spanZero }, hasWrapper: false };
    }
    if (t === SyntaxKind.Identifier) {
      const name = this.scanner.getTokenText();
      this.next();
      if (name === "SafeInt") return { type: atom("safeInt"), hasWrapper: true };
      if (name === "NonHost") return { type: atom("nonHost"), hasWrapper: true };
      if (name === "Dense" || name === "Sparse") {
        const presence: ArrayPresence = name === "Dense" ? "dense" : "sparse";
        this.expect(SyntaxKind.LessThanToken, `'<' after ${name}`);
        const inner = this.parseType(binders);
        this.expect(SyntaxKind.GreaterThanToken, `'>' closing ${name}`);
        if (inner.type.k !== "array") this.fail(`\`${name}\` requires an array type`);
        return { type: { ...inner.type, presence }, hasWrapper: true };
      }
      if (name === "Array" || name === "ReadonlyArray") {
        this.expect(SyntaxKind.LessThanToken, `'<' after ${name}`);
        const elem = this.parseType(binders);
        this.expect(SyntaxKind.GreaterThanToken, `'>' closing ${name}`);
        return {
          type: { k: "array", presence: "readable", readonly: name === "ReadonlyArray", element: elem.type, span: spanZero },
          hasWrapper: elem.hasWrapper,
        };
      }
      if (binders.includes(name)) return { type: { k: "binder", name, span: spanZero }, hasWrapper: false };
      const aliased = this.aliases.get(name);
      if (aliased !== undefined) return { type: aliased, hasWrapper: true };
      this.fail(`unsupported type name ${name}`);
    }
    this.fail("expected a type");
  }
}

export type ForeignContracts = {
  readonly interfaces: ReadonlyMap<string, readonly SpecEntry[]>;
  readonly globals: readonly GlobalEntry[];
  readonly modules: readonly ModuleEntry[];
};

/** Parse declarative foreign contracts from `.d.ts` source text. */
export function parseForeignContracts(text: string, fileName: string): ForeignContracts {
  return new ContractParser(text, fileName).parseFile();
}

/** Load declarative foreign contracts from a `.d.ts` file via `tools/files.mts`. */
export function loadForeignContracts(filePath: string): ForeignContracts {
  return parseForeignContracts(readBytes(filePath).toString("utf8"), filePath);
}

/** Load the primitive wrapper prototype contracts (`String`, `Number`, `BigInt`,
 * `Boolean`) from a declarative `.d.ts` file. */
export function loadPrimitiveContracts(filePath: string): Readonly<Record<string, readonly SpecEntry[]>> &
    Readonly<Record<PrimitiveKind, readonly SpecEntry[]>> {
  const { interfaces } = loadForeignContracts(filePath);
  const requireInterface = (name: string): readonly SpecEntry[] => {
    const entries = interfaces.get(name);
    if (entries === undefined) throw Error(`${filePath}: missing interface ${name}`);
    return entries;
  };
  return {
    string: requireInterface("String"),
    number: requireInterface("Number"),
    bigint: requireInterface("BigInt"),
    boolean: requireInterface("Boolean"),
  };
}

/** Load global namespace contracts from a declarative `.d.ts` file. */
export function loadGlobalContracts(filePath: string): readonly GlobalEntry[] {
  return loadForeignContracts(filePath).globals;
}
