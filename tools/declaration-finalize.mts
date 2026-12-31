/** Transitive declaration closure, mapped-type settling, Promise binder
 * tagging, and final `DeclarationDocument` assembly. */
import type { Span } from "./span.mts";
import { mapTypeParts, visitType, type MappedTransform } from "./type-term.mts";
import { arrayPrototype, functionPrototype } from "./array-prototype.mts";
import { intrinsicModule, nonThenable, stableDefinition } from "./intrinsics.mts";
import type { DeclarationDocument, DeclarationIdentity, SourceTypeParameter, TypeDefinition, TypeRoot, TypeTerm, ValueRoot, WrittenApplication } from "./declaration-types.mts";
import { withPromise } from "./type-graph.mts";
import { messageOf } from "./thrown.mts";
import { deferredInDocument, definitionKey, identityText, settleDocument, type SettleRecords } from "./named-record.mts";
import { documentHolds } from "./fragment-parts.mts";
import { declarationError, type TypeDeclaration } from "./declaration-core.mts";
import { collect, type DeclarationCollectionContext, type DeclarationInstance } from "./declaration-elaborate.mts";
import type { DeclarationInstanceRequest } from "./declaration-resolution.mts";

/** Whether the parts of a declaration document name an array or a tuple
 * type, which Lean reads at `ArrayProto`. */
export function namesArray(parts: { definitions: TypeDefinition[]; values: ValueRoot[]; applications: WrittenApplication[] }): boolean {
  return documentHolds({ roots: [], symbols: [], values: parts.values, applications: parts.applications, definitions: parts.definitions }, t => t.k === "array" || t.k === "tuple", () => false);
}

export interface DeclarationStart {
  node: TypeDeclaration;
  span: Span;
  instance?: DeclarationInstance;
}

export interface ClosureContributions {
  values: ValueRoot[];
  applications: WrittenApplication[];
  selections: readonly TypeDefinition[];
  specDefinitions: readonly TypeDefinition[];
  primitiveProtos: readonly TypeDefinition[];
  regexpDefinitions: readonly TypeDefinition[];
  collectionDefinitions: readonly TypeDefinition[];
  arrayProto: TypeDefinition[];
  needsArrayProto: boolean;
  arrayAt: () => Span;
  arrayPrototype: (definitions: readonly TypeDefinition[]) => TypeDefinition[];
}

export interface CollectedDeclarations {
  definitions: TypeDefinition[];
  arrayProto: TypeDefinition[];
}

/** Initial declarations, instances, value batches, then the demanded array prototype. */
export function closeDeclarations(starts: readonly DeclarationStart[], valueStarts: readonly TypeDeclaration[],
    instances: ReadonlyMap<string, DeclarationInstanceRequest>, context: DeclarationCollectionContext,
    contributions: ClosureContributions): CollectedDeclarations {
  const seen = new Set<string>();
  const definitions: TypeDefinition[] = [];
  const queuedValues = valueStarts.length;
  collectFrom(starts, seen, definitions, context);
  let collectedInstances = collectInstances(instances, 0, seen, definitions, context);
  // A value a definition names through `typeof` is read while the graph
  // is collected; the declarations its type names join the graph.
  for (let from = queuedValues; from < valueStarts.length;) {
    const to = valueStarts.length;
    const at = starts[0]?.span ?? [0, 0];
    collectFrom(valueStarts.slice(from, to).map(node => ({ node, span: at })), seen, definitions, context);
    collectedInstances = collectInstances(instances, collectedInstances, seen, definitions, context);
    from = to;
  }
  // An array type reaching the unit directly or through a declaration is read
  // at the prototype contract; its value dependencies join the graph.
  let arrayProto = contributions.arrayProto;
  const allDefs = [...definitions, ...contributions.selections, ...contributions.specDefinitions,
    ...contributions.primitiveProtos, ...contributions.regexpDefinitions, ...contributions.collectionDefinitions];
  if (!arrayProto.length && (contributions.needsArrayProto ||
      namesArray({ values: contributions.values, applications: contributions.applications, definitions: allDefs }))) {
    const at = contributions.arrayAt();
    const from = valueStarts.length;
    try {
      arrayProto = contributions.arrayPrototype(allDefs);
    } catch (error) {
      throw declarationError(at, messageOf(error), error);
    }
    collectFrom(valueStarts.slice(from).map(node => ({ node, span: at })), seen, definitions, context);
  }
  return { definitions, arrayProto };
}

/** Collect each start in order and locate its refusal at that use. */
export function collectFrom(list: readonly DeclarationStart[], seen: Set<string>, definitions: TypeDefinition[],
    context: DeclarationCollectionContext): void {
  for (const { node: start, span, instance } of list) {
    try {
      collect(start, seen, definitions, context, instance);
    } catch (error) {
      throw declarationError(span, messageOf(error), error);
    }
  }
}

/** Drain instances in insertion order, retaining each sweep's map snapshot. */
export function collectInstances(instances: ReadonlyMap<string, DeclarationInstanceRequest>, collectedInstances: number,
    seen: Set<string>, definitions: TypeDefinition[], context: DeclarationCollectionContext): number {
  while (collectedInstances < instances.size) {
    const pending = [...instances.values()].slice(collectedInstances);
    collectedInstances = instances.size;
    collectFrom(pending.map(instance => ({ node: instance.node,
      span: instance.use ? [instance.use.getStart(instance.use.getSourceFile()), instance.use.end] : instance.span, instance })), seen, definitions, context);
  }
  return collectedInstances;
}

/** Append contributions in discovery order and place the array prototype first. */
export function appendDocumentDefinitions(definitions: TypeDefinition[], selections: readonly TypeDefinition[],
    specDefinitions: readonly TypeDefinition[], primitiveProtos: readonly TypeDefinition[],
    regexpDefinitions: readonly TypeDefinition[], collectionDefinitions: readonly TypeDefinition[],
    stableListed: boolean, arrayProto: readonly TypeDefinition[]): void {
  definitions.push(...selections, ...specDefinitions, ...primitiveProtos, ...regexpDefinitions, ...collectionDefinitions,
    ...(stableListed ? [stableDefinition] : []));
  // First, so its row follows the four fixed ones in every table.
  definitions.unshift(...arrayProto);
}

/** Settle the complete graph, retaining the definition and value arrays. */
export function settleDeclarations(parts: { definitions: TypeDefinition[]; values: ValueRoot[]; applications: WrittenApplication[] },
    records: Set<string>, refused: (where: string, error: unknown) => never,
    transform?: (id: string) => MappedTransform | undefined): WrittenApplication[] {
  const isRecord = (id: DeclarationIdentity): Effects<{}, boolean> => records.has(definitionKey(id));
  const settledDocument = transform ? settleDocument(parts, isRecord, refused, transform) : settleDocument(parts, isRecord, refused);
  parts.definitions.splice(0, parts.definitions.length, ...settledDocument.definitions);
  parts.values.splice(0, parts.values.length, ...settledDocument.values);
  return settledDocument.applications;
}

/** Promise bounds on values supplied by the environment. */
export function promisedValues(values: readonly ValueRoot[]): ValueRoot[] {
  return values.map(v => v.binding.specifier === intrinsicModule ? v :
    { ...v, typeParams: promisedBinders(v.typeParams, v.type), type: promisedMethods(v.type) });
}

/** Promise bounds on definitions outside the client's module and its instances. */
export function promisedDefinitions(definitions: readonly TypeDefinition[], clientModule: string,
    localInstances: Set<string>): TypeDefinition[] {
  return definitions.map(d => d.declaration.module === clientModule || localInstances.has(d.declaration.module) ? d :
    { ...d, expression: d.expression && promisedMethods(d.expression) });
}

/** Build the document and refuse a mapped type whose expansion is incomplete. */
export function finalizeDeclarations(roots: TypeRoot[], definitions: TypeDefinition[], values: ValueRoot[],
    symbols: DeclarationDocument["symbols"], applications: WrittenApplication[], settledAt: Span): DeclarationDocument {
  const document: DeclarationDocument = { roots, definitions, values, symbols, applications };
  if (deferredInDocument(document))
    throw declarationError(settledAt, "a mapped type over a named type is left unexpanded in the declaration document");
  return document;
}

/** A value declared outside the program's sources (a package, a declaration
 * file, an ambient declaration) is the environment's: a statement its type
 * reaches, through a reference to a definition whose equation reads one,
 * would state an effect of code no run checks. A program class's members are
 * the exception: its instances are the program's values, whose conformance
 * external code preserves (DESIGN.md, "Trust surface"). */
export function externalStatements(externals: readonly { what: string; type: TypeTerm }[],
    definitions: readonly TypeDefinition[], stated: Set<string>, classes: Set<string>): void {
  const keyOf = (id: DeclarationIdentity) => `${id.module}#${id.span[0]}:${id.span[1]}`;
  const byKey = new Map(definitions.map(d => [keyOf(d.declaration), d] as const));
  for (const { what, type } of externals) {
    const seen = new Set<string>();
    const work: TypeTerm[] = [type];
    for (let term = work.pop(); term !== undefined; term = work.pop())
      visitType(term, part => {
        if (part.k !== "reference") return;
        const key = keyOf(part.reference.target);
        if (seen.has(key) || classes.has(key)) return;
        seen.add(key);
        if (stated.has(key))
          throw Error(`the value ${what}, declared outside the program's sources, is typed through ${part.reference.name}, whose statement (\`Effects\`) states an effect of code no run checks`);
        const definition = byKey.get(key);
        if (definition?.expression) work.push(definition.expression);
        work.push(...definition?.bases ?? []);
      });
  }
}

// Polarity bitmask: positive = caller obligation, negative = callee guarantee,
// invariant = both (writable fields, arrays, tuples, index signatures, bounds).
const POL_POS = 1;
const POL_NEG = 2;
const POL_INV = 3;
const flipPolarity = (p: number): number => ((p & POL_POS) << 1) | ((p & POL_NEG) >> 1);
const composePolarity = (outer: number, inner: number): number =>
  ((outer & POL_POS) ? inner : 0) | ((outer & POL_NEG) ? flipPolarity(inner) : 0);

/** A `@requires` precondition on a function type in a negative (contravariant
 * parameter) or invariant (writable field, array, tuple, or index signature)
 * position of an external or ambient declaration acts as an unverified callee
 * guarantee: unchecked external code would be assumed to satisfy the clause
 * when invoking the caller's callback. Only positive (caller-obligation)
 * positions are admitted on external/ambient declarations. */
export function externalPreconditions(externals: readonly { what: string; type: TypeTerm; invariant?: boolean }[],
    definitions: readonly TypeDefinition[]): void {
  if (externals.length === 0) return;
  const byKey = new Map(definitions.map(d => [definitionKey(d.declaration), d] as const));
  const variance = new Map<string, number[]>();
  for (const d of definitions) {
    const opaque = d.expression === null && d.bases.length === 0;
    variance.set(definitionKey(d.declaration), d.parameters.map(() => opaque ? POL_INV : 0));
  }
  const argVariance = (key: string, index: number): number => variance.get(key)?.[index] ?? POL_INV;
  const walkChildren = (term: TypeTerm, pol: number, visit: (child: TypeTerm, childPol: number) => void): void => {
    switch (term.k) {
      case "function":
        if (term.receiver) visit(term.receiver, flipPolarity(pol));
        for (const p of term.params) visit(p, flipPolarity(pol));
        if (term.rest) visit(term.rest, flipPolarity(pol));
        visit(term.result, pol);
        return;
      case "constructor":
        for (const p of term.params) visit(p, flipPolarity(pol));
        if (term.rest) visit(term.rest, flipPolarity(pol));
        visit(term.result, pol);
        for (const f of term.statics ?? []) visit(f.type, f.readonly ? pol : POL_INV);
        return;
      case "scheme":
        for (const b of term.binders) {
          if (b.bound) visit(b.bound, POL_INV);
          if (b.default) visit(b.default, POL_INV);
        }
        for (const s of term.signatures) visit(s, pol);
        return;
      case "object":
        for (const f of term.fields) visit(f.type, f.readonly ? pol : POL_INV);
        for (const c of term.calls) visit(c, pol);
        if (term.stringIndex) visit(term.stringIndex.value, term.stringIndex.readonly ? pol : POL_INV);
        if (term.numberIndex) visit(term.numberIndex.value, term.numberIndex.readonly ? pol : POL_INV);
        if (term.symbolIndex) visit(term.symbolIndex.value, term.symbolIndex.readonly ? pol : POL_INV);
        if (term.prototype) visit(term.prototype, pol);
        return;
      case "array":
        visit(term.element, term.readonly ? pol : POL_INV);
        return;
      case "tuple": {
        const inner = term.readonly ? pol : POL_INV;
        for (const p of term.required) visit(p, inner);
        for (const p of term.optional) visit(p, inner);
        if (term.rest) visit(term.rest, inner);
        return;
      }
      case "union":
      case "intersection":
        for (const p of term.parts) visit(p, pol);
        return;
      case "pack":
        visit(term.of, pol);
        return;
      case "atom":
      case "literal":
      case "unique":
      case "callable":
      case "self":
      case "parameter":
      case "binder":
      case "reference":
        return;
      default: {
        const exhaustive: never = term;
        return exhaustive;
      }
    }
  };
  let changed = true;
  while (changed) {
    changed = false;
    for (const d of definitions) {
      if (d.parameters.length === 0) continue;
      const slots = variance.get(definitionKey(d.declaration));
      if (!slots) continue;
      const collectVar = (term: TypeTerm, pol: number): void => {
        if (pol === 0) return;
        if (term.k === "parameter") {
          const prev = slots[term.index] ?? 0;
          const next = prev | pol;
          if (next !== prev) { slots[term.index] = next; changed = true; }
          return;
        }
        if (term.k === "reference") {
          const targetKey = definitionKey(term.reference.target);
          for (let i = 0; i < term.args.length; i++) {
            const arg = term.args[i];
            if (arg) collectVar(arg, composePolarity(pol, argVariance(targetKey, i)));
          }
          return;
        }
        walkChildren(term, pol, collectVar);
      };
      if (d.expression) collectVar(d.expression, POL_POS);
      for (const b of d.bases) collectVar(b, POL_POS);
    }
  }
  const check = (term: TypeTerm, pol: number, where: string, seen: Map<string, number>): void => {
    if (pol === 0) return;
    if ((term.k === "function" || term.k === "constructor") && term.effect.pre.length > 0 && (pol & POL_NEG) !== 0)
      throw Error(`a precondition (\`@requires\`) in a contravariant or writable position of external/ambient declaration ${where} states a guarantee of code no run checks`);
    if (term.k === "reference") {
      const key = definitionKey(term.reference.target);
      for (let i = 0; i < term.args.length; i++) {
        const arg = term.args[i];
        if (arg) check(arg, composePolarity(pol, argVariance(key, i)), where, seen);
      }
      const def = byKey.get(key);
      if (!def) return;
      const prev = seen.get(key) ?? 0;
      const added = pol & ~prev;
      if (added === 0) return;
      seen.set(key, prev | added);
      if (def.expression) check(def.expression, added, where, seen);
      for (const b of def.bases) check(b, added, where, seen);
      return;
    }
    walkChildren(term, pol, (child, childPol) => check(child, childPol, where, seen));
  };
  for (const { what, type, invariant } of externals) check(type, invariant ? POL_INV : POL_POS, what, new Map());
}


/** The binders a `Promise<…>` or `PromiseLike<…>` argument of `type` names. */
export function promisedNames(type: TypeTerm): Set<string> {
  const names = new Set<string>();
  const visit = (t: TypeTerm, inside: boolean): void => {
    switch (t.k) {
      case "binder": if (inside) names.add(t.name); return;
      case "reference": {
        const promise = (t.reference.name === "Promise" || t.reference.name === "PromiseLike") &&
          /typescript\/lib\//.test(t.reference.target.module);
        for (const a of t.args) visit(a, inside || promise);
        return;
      }
      case "union": case "intersection": for (const p of t.parts) visit(p, inside); return;
      case "array": visit(t.element, inside); return;
      case "tuple": for (const p of [...t.required, ...t.optional, ...(t.rest ? [t.rest] : [])]) visit(p, inside); return;
      case "object":
        for (const f of t.fields) visit(f.type, inside);
        for (const c of t.calls) visit(c, inside);
        if (t.stringIndex) visit(t.stringIndex.value, inside);
        if (t.numberIndex) visit(t.numberIndex.value, inside);
        if (t.symbolIndex) visit(t.symbolIndex.value, inside);
        if (t.prototype) visit(t.prototype, inside);
        return;
      case "function": case "constructor":
        for (const p of t.params) visit(p, inside);
        if (t.rest) visit(t.rest, inside);
        visit(t.result, inside);
        if (t.k === "function" && t.receiver) visit(t.receiver, inside);
        if (t.k === "constructor") t.statics?.forEach(field => visit(field.type, inside));
        return;
      case "scheme":
        for (const b of t.binders) {
          if (b.bound) visit(b.bound, inside);
          if (b.default) visit(b.default, inside);
        }
        for (const f of t.signatures) visit(f, inside); return;
      case "pack": visit(t.of, inside); return;
      default: return;
    }
  };
  visit(type, false);
  return names;
}
/** Each binder a promise argument names, bounded by `nonThenable` as well. */
export function promisedBinders(binders: SourceTypeParameter<TypeTerm>[], type: TypeTerm): SourceTypeParameter<TypeTerm>[] {
  const promised = promisedNames(type);
  return binders.map((b): SourceTypeParameter<TypeTerm> => !promised.has(b.name) ? b : { ...b, bound: b.bound === null ? nonThenable
    : { k: "intersection", span: b.bound.span, parts: [b.bound, nonThenable] } });
}
type SchemeBinder = Extract<TypeTerm, { k: "scheme" }>["binders"][number];
/** Scheme binders retain their defaults and source spans when a bound grows. */
export function promisedSchemeBinders(binders: SchemeBinder[], type: TypeTerm): SchemeBinder[] {
  const promised = promisedNames(type);
  return binders.map((b): SchemeBinder => !promised.has(b.name) ? b : { ...b, bound: b.bound === null ? nonThenable
    : { k: "intersection", span: b.bound.span, parts: [b.bound, nonThenable] } });
}
/** The generic methods of a type, each binder a promise argument names
 * bounded by `nonThenable`. */
export function promisedMethods(type: TypeTerm): TypeTerm {
  const mapped = mapTypeParts(type, promisedMethods);
  return mapped.k === "scheme" ? { ...mapped, binders: promisedSchemeBinders(mapped.binders, mapped) } : mapped;
}

