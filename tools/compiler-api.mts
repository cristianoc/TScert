/** The compiler API as a host library (COMPILER-API.md): the reviewed
 * contract under which code reading TypeScript's trees and checker through
 * the package `typescript` is verified.
 *
 * All declarative contract data (package pin, host enums, family overlays,
 * branded strings, named host views, stated guards, audited sync methods,
 * node-list members, and the generated audit lockfile / guard table) is loaded
 * from `tools/contracts/typescript.d.ts` and `tools/contracts/typescript.audit.json`
 * via `tools/foreign-contracts.mts`. This module retains only the pure reading
 * functions (`readsAsOptionalUnknown`, `hostBrands`, `requestReading`,
 * `tableReading`, `nodeListMembers`) and re-exports the loaded contract. */
import { join } from "node:path";
import type { CallEffect, DeclarationIdentity, TypeTerm } from "./declaration-types.mts";
import { footprintEffect } from "./type-graph.mts";
import type { FamilyDescription, GuardTable } from "./host-families.mts";
import { loadHostFamilyContract, type HostNodeListMember, type HostView } from "./foreign-contracts.mts";
import { moduleLocation } from "./url-strings.mts";
import * as ts from "typescript/unstable/ast";
import type { Node } from "typescript/unstable/ast";
import { nameOf } from "./syntax.mts";

const contractsDir: string = join(moduleLocation(import.meta.dirname), "contracts");
const loaded = loadHostFamilyContract(
  join(contractsDir, "typescript.d.ts"),
  join(contractsDir, "typescript.audit.json"),
);

/** Reading rule 2: a property of a host declaration declared `any` states
 * nothing, and is read as an optional member of type `unknown`, as the
 * syntax tree's brands (`_expressionBrand: any`), which no runtime node
 * owns, are. Whether `member` is such a property. */
export function readsAsOptionalUnknown(member: Node): boolean {
  const name = nameOf(member);
  const type = ts.isPropertySignatureDeclaration(member) || ts.isPropertyDeclaration(member) ? member.type : undefined;
  return !!name && ts.isIdentifier(name) && type?.kind === ts.SyntaxKind.AnyKeyword;
}

/** The host package: its name and the version the contract was reviewed
 * against (`tools/contracts/typescript.d.ts`). */
export const hostPackage: { readonly name: string; readonly version: string } = loaded.hostPackage;

/** The host enums the contract reads as values (`tools/contracts/typescript.d.ts`). */
export const hostEnums: readonly { readonly name: string; readonly file: string }[] = loaded.hostEnums;

/** The compiler API's generated guard table (`tools/contracts/typescript.audit.json`). */
export const compilerApiGuards: GuardTable = loaded.family.guards;

/** The compiler API's family description (`tools/contracts/typescript.d.ts`). */
export const compilerApiFamily: FamilyDescription = loaded.family;

/** The package's node builders (`tools/contracts/typescript.d.ts`). */
export const hostNodeBuilders: readonly string[] = loaded.hostNodeBuilders;

/** The interfaces of the host package that are host types by themselves
 * (`tools/contracts/typescript.d.ts`). */
export const hostTypeRoots: readonly string[] = loaded.hostTypeRoots;

/** The branded strings (`tools/contracts/typescript.d.ts`). */
export const brandedTypes: readonly { readonly name: string; readonly text: string }[] = loaded.brandedTypes;

/** A brand lookup preserves existing array prefixes on normal return. */
export type BrandPredicate = (id: DeclarationIdentity) => Effects<{ values: "any"; spines: "grow" }, boolean>;

/** A host-produced type with each branded string where the host produces it
 * (`out`) read as `string` (reading rule 5): a primitive result, a readonly
 * member, a callback's parameter. Where the client produces one (`out`
 * false: a parameter of a host function, a callback's result) or both
 * (`null`: a writable member, a type argument, a binder's bound), the brand
 * is an introduction obligation only a value the package produced meets,
 * which the calculus cannot state: refused (L5). A brand left unread here, as
 * a client annotation naming it or an alias of it, keeps its declared
 * definition, `string & { … }`, which no value meets and which is refused
 * where it is used. */
export function hostBrands(t: TypeTerm, out: boolean | null, brand: BrandPredicate,
    fail: (message: string) => never): Effects<{ values: "any"; spines: "grow" }, TypeTerm> {
  const go = (u: TypeTerm, o: boolean | null): Effects<{ values: "any"; spines: "grow" }, TypeTerm> => hostBrands(u, o, brand, fail);
  switch (t.k) {
    case "reference":
      if (brand(t.reference.target)) {
        if (out === true) return { k: "atom", name: "string", span: t.span };
        return fail(`the host's branded string ${t.reference.name} where the client would produce one: only the package produces its values (COMPILER-API.md, L5)`);
      }
      return { ...t, args: t.args.map(a => go(a, null)) };
    case "union": case "intersection": return { ...t, parts: t.parts.map(p => go(p, out)) };
    case "array": return { ...t, element: go(t.element, t.readonly ? out : null) };
    case "tuple": {
      const o = t.readonly ? out : null;
      return { ...t, required: t.required.map(e => go(e, o)), optional: t.optional.map(e => go(e, o)),
        rest: t.rest && go(t.rest, o) };
    }
    case "object":
      return { ...t, fields: t.fields.map(f => ({ ...f, type: go(f.type, f.readonly ? out : null) })),
        stringIndex: t.stringIndex && { ...t.stringIndex, value: go(t.stringIndex.value, t.stringIndex.readonly ? out : null) },
        ...(t.numberIndex ? { numberIndex: { ...t.numberIndex, value: go(t.numberIndex.value, t.numberIndex.readonly ? out : null) } } : {}),
        ...(t.symbolIndex ? { symbolIndex: { ...t.symbolIndex, value: go(t.symbolIndex.value, t.symbolIndex.readonly ? out : null) } } : {}),
        calls: t.calls.map(c => hostBrandsFunction(c, out, brand, fail)),
        ...(t.prototype ? { prototype: go(t.prototype, out) } : {}) };
    case "function": return hostBrandsFunction(t, out, brand, fail);
    case "constructor": return hostBrandsConstructor(t, out, brand, fail);
    case "pack": return { ...t, of: go(t.of, out) };
    case "scheme":
      return { ...t, binders: t.binders.map(b => ({ ...b, bound: b.bound && go(b.bound, null), default: b.default && go(b.default, null) })),
        signatures: t.signatures.map(s => s.k === "function" ? hostBrandsFunction(s, out, brand, fail)
          : hostBrandsConstructor(s, out, brand, fail)) };
    default: return t;
  }
}
function hostBrandsConstructor(t: Extract<TypeTerm, { k: "constructor" }>, out: boolean | null,
    brand: BrandPredicate, fail: (message: string) => never): Effects<{ values: "any"; spines: "grow" }, Extract<TypeTerm, { k: "constructor" }>> {
  const flip = out === null ? null : !out;
  const go = (u: TypeTerm, o: boolean | null): Effects<{ values: "any"; spines: "grow" }, TypeTerm> => hostBrands(u, o, brand, fail);
  return { ...t, params: t.params.map(p => go(p, flip)), rest: t.rest && go(t.rest, flip), result: go(t.result, out),
    ...(t.statics ? { statics: t.statics.map(s => ({ ...s, type: go(s.type, s.readonly ? out : null) })) } : {}) };
}
function hostBrandsFunction(t: Extract<TypeTerm, { k: "function" }>, out: boolean | null,
    brand: BrandPredicate, fail: (message: string) => never): Effects<{ values: "any"; spines: "grow" }, Extract<TypeTerm, { k: "function" }>> {
  const flip = out === null ? null : !out;
  const go = (u: TypeTerm, o: boolean | null): Effects<{ values: "any"; spines: "grow" }, TypeTerm> => hostBrands(u, o, brand, fail);
  return { ...t, receiver: t.receiver && go(t.receiver, flip), params: t.params.map(p => go(p, flip)),
    rest: t.rest && go(t.rest, flip), result: go(t.result, out) };
}

/** The named views of the host classes and interfaces (`tools/contracts/typescript.d.ts`). */
export const hostViews: readonly HostView[] = loaded.hostViews;

/** The stated type guards over `Type` (`tools/contracts/typescript.d.ts`). */
export const statedGuards: readonly { readonly name: string; readonly text: string; readonly implementation: string }[] = loaded.statedGuards;

/** The reading of a view member explicitly marked `request`: each signature
 * at `{value: any, spine: grow}`, on normal return only. An unmarked member
 * retains its declared effects, including methods whose serialization runs
 * getters or `toJSON` of program objects. A `fresh` entry additionally states
 * that an array result's spine is allocated by the call. */
export function requestReading(type: TypeTerm, fresh: boolean): TypeTerm {
  const effect: CallEffect = footprintEffect({ value: "any", spine: "grow" });
  const at = (t: TypeTerm): TypeTerm => {
    if (t.k === "function" && t.effect.promise === null)
      return { ...t, effect: footprintEffect({ value: "any", spine: "grow" }, { fresh: fresh && t.result.k === "array" }) };
    if (t.k === "intersection") {
      const parts: TypeTerm[] = [];
      for (const p of t.parts) parts.push(at(p));
      return { ...t, parts };
    }
    if (t.k === "scheme")
      return { ...t, signatures: t.signatures.map(s => s.k === "function" && s.effect.promise === null ? { ...s, effect } : s) };
    return t;
  };
  return at(type);
}

/** A symbol table's reading (COMPILER-API.md, "Audits of sync members"):
 * a `table` member's signature `(): ReadonlyMap<K, V>`, `K` a branded
 * string, read with `string` at `K`. Its result is a native `Map` the
 * package filled with strings it produced at its keys, so a key it gives is
 * a string (reading rule 5), and `get` and `has`, the standard `Map`
 * methods, take any key: a string the client produces reads the entry the
 * map stores or nothing. Any other signature is refused. */
export function tableReading(type: TypeTerm, isLibraryMap: (id: DeclarationIdentity) => Effects<{}, boolean>,
    brand: (id: DeclarationIdentity) => boolean, fail: (message: string) => never): TypeTerm {
  if (type.k !== "function" || type.params.length || type.rest || type.result.k !== "reference" ||
      !isLibraryMap(type.result.reference.target) || type.result.args.length !== 2)
    return fail("a symbol table's signature is not `(): ReadonlyMap<K, V>`");
  const [key, value] = type.result.args;
  if (!key || !value || key.k !== "reference" || !brand(key.reference.target))
    return fail("a symbol table's key is no branded string of the package");
  return { ...type, result: { ...type.result, args: [{ k: "atom", name: "string", span: key.span }, value] } };
}

type SyncMethodOwner = "Symbol" | "Checker" | "SnapshotObjectRegistry";
function parseSyncOwner(owner: string): SyncMethodOwner {
  if (owner === "Symbol" || owner === "Checker" || owner === "SnapshotObjectRegistry") return owner;
  throw Error(`typescript.d.ts: unexpected @auditedSyncOwner ${owner}`);
}

/** The audited implementations of the symbol tables and the type predicate
 * (`tools/contracts/typescript.d.ts`). */
export const auditedSyncMethods: readonly { readonly owner: SyncMethodOwner; readonly name: string; readonly implementation: string }[] =
  loaded.auditedSyncMethods.map(m => ({ owner: parseSyncOwner(m.owner), name: m.name, implementation: m.implementation }));

/** The host package's node list interface (`tools/contracts/typescript.d.ts`). */
export const hostNodeList: string = loaded.hostNodeList;

/** A node list's own members (`tools/contracts/typescript.d.ts`). */
export const hostNodeListMembers: readonly HostNodeListMember[] = loaded.hostNodeListMembers;

/** The record of a node list's own members, each a required readonly field
 * at its contract, located at `span`: the model's node list is the dense
 * readonly array of its elements met with this record. */
export function nodeListMembers(span: TypeTerm["span"]): Effects<{ values: "any"; spines: "grow" }, TypeTerm> {
  const atom = (name: "number" | "boolean" | "undefined"): TypeTerm => ({ k: "atom", name, span });
  return { k: "object", stringIndex: null, calls: [], span, fields: hostNodeListMembers.map(m => ({
    name: m.name, optional: false, readonly: true, span,
    type: m.contract === "number" ? atom("number")
      : { k: "union", parts: [atom("boolean"), atom("undefined")], span } })) };
}
