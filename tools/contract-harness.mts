/** Shared runtime contract test harness used both by TScert's own
 * `tests/native-contracts.mts` and by users via `@cristianoc/tscert/contract-test`.
 *
 * Evaluates a parsed `.d.ts` contract's `@requires` preconditions, `@ensures`
 * postconditions, and claimed frame preservation (e.g. non-mutation of arrays
 * whose spine or cells the frame promises to keep) on concrete inputs under
 * Node. Passing tests are evidence for a human audit, never proof. */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import type { CallEffect, ExitSchema, GuardTag, IndexFact, Region, TypeTerm } from "./declaration-types.mts";
import { parseForeignContracts } from "./foreign-contracts.mts";
import { typeCompanions, typeRegistry, views } from "./library-types.mts";
import { assertUserContractScope } from "./user-contracts.mts";

export type AnyTypedView = Uint8Array | Uint16Array | Int32Array | Float64Array;

function must<T>(value: T | null | undefined, message: string): T {
  assert.ok(value !== null && value !== undefined, message);
  return value;
}

function isTypedView(value: unknown): value is AnyTypedView {
  return value instanceof Uint8Array || value instanceof Uint16Array ||
    value instanceof Int32Array || value instanceof Float64Array;
}

/** Check whether a runtime value satisfies a calculus guard tag. */
export function matchesTag(value: unknown, tag: GuardTag): boolean {
  if (tag === "null") return value === null;
  if (tag === "undefined") return value === undefined;
  if (tag === "true") return value === true;
  if (tag === "false") return value === false;
  if (tag === "notNull") return value !== null;
  if (tag === "notUndefined") return value !== undefined;
  if (tag === "notTrue") return value !== true;
  return value !== false;
}

/** Read a linear-term projection (`length`, `strLength`, `view`, `floor`, `ceil`,
 * `trunc`, or integer `value`) from a runtime value. */
export function readTerm(kind: string, value: unknown): number | undefined {
  if (kind === "strLength") {
    assert.ok(typeof value === "string");
    return value.length;
  }
  if (kind === "length") {
    assert.ok(Array.isArray(value));
    return value.length;
  }
  if (kind === "view") {
    assert.ok(isTypedView(value), "expected a typed array view");
    return value.length;
  }
  if (kind === "floor" || kind === "ceil" || kind === "trunc") {
    if (typeof value !== "number") return undefined;
    const r = kind === "floor" ? Math.floor(value) : kind === "ceil" ? Math.ceil(value) : Math.trunc(value);
    return Number.isSafeInteger(r) ? r : undefined;
  }
  assert.equal(kind, "value");
  if (typeof value !== "number" || !Number.isSafeInteger(value)) return undefined;
  return value;
}

/** Evaluate an emitted `IndexFact` against concrete call/exit slot values.
 * Fails loudly on an unexpected fact shape so a change cannot silently drop an
 * obligation. */
export function evaluateIndexFact(f: IndexFact, slots: readonly unknown[]): boolean {
  if (f.int) return Number.isSafeInteger(slots[f.int.slot]);
  if (f.pastSafe) return slots[f.pastSafe.slot] === 2 ** 53;
  if (f.ownKey) {
    const obj = slots[f.ownKey.object];
    const key = slots[f.ownKey.key];
    return typeof obj === "object" && obj !== null &&
      (typeof key === "string" || typeof key === "number" || typeof key === "symbol") &&
      Object.prototype.hasOwnProperty.call(obj, key);
  }
  if (f.either) return evaluateIndexFact(f.either.left, slots) || evaluateIndexFact(f.either.right, slots);
  if (f.bound) {
    const arr = slots[f.bound.array];
    const idx = slots[f.bound.index];
    if (!Array.isArray(arr) || typeof idx !== "number" || !Number.isSafeInteger(idx) || idx < 0) return false;
    return f.bound.strict ? idx < arr.length : idx <= arr.length;
  }
  if (f.guarded) {
    assert.equal(f.guarded.path.length, 0);
    if (matchesTag(slots[f.guarded.slot], f.guarded.tag)) return true;
    return evaluateIndexFact(f.guarded.body, slots);
  }
  if (f.linear) {
    if (f.linear.fact.le !== undefined) {
      const comparison = f.linear.fact.le;
      let sum = 0n;
      for (const [term, coefficient] of comparison.form) {
        assert.equal(term.atEntry, undefined);
        assert.equal(typeof term.kind, "string");
        let cur: unknown = slots[term.slot];
        for (const key of term.path) {
          if (typeof cur !== "object" || cur === null) return false;
          cur = Reflect.get(cur, key);
        }
        const v = readTerm(String(term.kind), cur);
        if (v === undefined) return false;
        sum += BigInt(coefficient) * BigInt(v);
      }
      return sum <= BigInt(comparison.bound);
    }
    const comparison = must(f.linear.fact.ne, "expected a linear bound");
    let sum = 0n;
    for (const [term, coefficient] of comparison.form) {
      assert.equal(term.atEntry, undefined);
      assert.equal(typeof term.kind, "string");
      let cur: unknown = slots[term.slot];
      for (const key of term.path) {
        if (typeof cur !== "object" || cur === null) return false;
        cur = Reflect.get(cur, key);
      }
      const v = readTerm(String(term.kind), cur);
      if (v === undefined) return false;
      sum += BigInt(coefficient) * BigInt(v);
    }
    return sum !== BigInt(comparison.bound);
  }
  if (f.every) {
    assert.equal(f.every.path.length, 0);
    const seq = slots[f.every.slot];
    assert.ok(Array.isArray(seq) || isTypedView(seq));
    const bound = (b: typeof f.every.start): number => {
      if (b.base === null) return b.offset;
      assert.equal(b.base.path.length, 0);
      assert.equal(typeof b.base.kind, "string");
      return must(readTerm(String(b.base.kind), slots[b.base.slot]), "bound term") + b.offset;
    };
    const start = bound(f.every.start);
    const stop = bound(f.every.stop);
    for (let i = start; i < stop; i++) {
      const elem: unknown = seq[i];
      for (const bf of f.every.body) {
        const g = must(bf.guarded, "expected guarded element tag fact");
        assert.ok(g.target.self && g.target.self.path.length === 0);
        assert.ok(g.body.le && g.body.le.form.length === 0 && BigInt(g.body.le.bound) < 0n);
        if (!matchesTag(elem, g.tag)) return false;
      }
    }
    return true;
  }
  if (f.element) {
    const seq = slots[f.element.array];
    const indexTerms = f.element.index.terms;
    assert.equal(indexTerms.length, 1);
    const first = must(indexTerms[0], "element index term");
    assert.equal(first[1], 1);
    assert.equal(typeof first[0].kind, "string");
    const idx = must(readTerm(String(first[0].kind), slots[first[0].slot]), "element index term") +
      Number(f.element.index.offset);
    const expected: unknown = Array.isArray(seq) ? seq[idx]
      : isTypedView(seq) ? seq[idx] : assert.fail("expected array or typed array");
    return Object.is(slots[f.element.value], expected);
  }
  assert.fail(`unexpected fact shape: ${JSON.stringify(f)}`);
}

/** Extract all normal-return `fact after 0` postconditions from a `CallEffect`. */
export function afterFacts(effect: CallEffect): IndexFact[] {
  const out: IndexFact[] = [];
  for (const formula of effect.exits.normal.ensures) {
    if (typeof formula !== "object" || formula.operation === undefined) continue;
    const post = formula.operation.post.fact;
    if (post === undefined) continue;
    if (post.phase === "after") {
      assert.equal(post.lift, 0);
      out.push(post.fact);
    }
  }
  return out;
}

/** Whether a `CallEffect` carries any `@requires` or `@ensures` `IndexFact`s. */
export function hasIndexFacts(effect: CallEffect): boolean {
  return effect.pre.length > 0 || afterFacts(effect).length > 0;
}

type ArraySnapshot = {
  readonly slot: number;
  readonly array: readonly unknown[];
  readonly length: number;
  readonly items: readonly unknown[];
};

function snapshotArrays(slots: readonly unknown[]): ArraySnapshot[] {
  const snaps: ArraySnapshot[] = [];
  for (let i = 0; i < slots.length; i++) {
    const v = slots[i];
    if (Array.isArray(v)) {
      snaps.push({ slot: i, array: v, length: v.length, items: [...v] });
    }
  }
  return snaps;
}

function regionCoversArray(region: Region, slot: number, kind: "spine" | "cells"): boolean {
  if (region === "all") return true;
  if (region === "allFields") return false;
  if (region.cls !== undefined) return region.cls.array;
  if (region.spine !== undefined) return region.spine.x === slot && region.spine.fields.length === 0;
  if (region.cells !== undefined) return region.cells.x === slot && kind === "cells";
  return false;
}

function checkArrayPreservation(name: string, exit: ExitSchema, snapshots: readonly ArraySnapshot[], context: string): void {
  for (const snap of snapshots) {
    let spineAllowed: "keep" | "extend" | "any" = "keep";
    let cellsAllowed: "keep" | "any" = "keep";
    for (const entry of exit.frame) {
      if (entry.change === "keep") continue;
      if (regionCoversArray(entry.region, snap.slot, "spine")) {
        if (entry.change === "extend" || entry.change === "grow") {
          if (spineAllowed === "keep") spineAllowed = "extend";
        } else if (entry.change === "any") {
          spineAllowed = "any";
        }
      }
      if (regionCoversArray(entry.region, snap.slot, "cells")) {
        cellsAllowed = "any";
      }
    }
    const lenNow = snap.array.length;
    if (spineAllowed === "keep") {
      assert.equal(lenNow, snap.length,
        `${name}: array at slot ${snap.slot} changed length from ${snap.length} to ${lenNow} on ${context}, violating frame`);
    } else if (spineAllowed === "extend") {
      assert.ok(lenNow >= snap.length,
        `${name}: array at slot ${snap.slot} shrank from ${snap.length} to ${lenNow} on ${context}, violating extend frame`);
    }
    if (cellsAllowed === "keep") {
      const checkLen = Math.min(snap.length, lenNow);
      for (let i = 0; i < checkLen; i++) {
        assert.ok(Object.is(snap.array[i], snap.items[i]),
          `${name}: array at slot ${snap.slot} mutated element [${i}] on ${context}, violating frame`);
      }
    }
  }
}

export type CheckEffectsOptions = {
  readonly hasReceiver?: boolean;
  readonly allowThrow?: boolean;
  readonly requireAllCovered?: boolean;
  readonly checkArrayFrames?: boolean;
};

/** Exercise `invoke` over `samples` and check every matched `CallEffect`'s
 * `@requires`, `@ensures`, and (optionally) array spine/cell frame preservation. */
export function checkEffects<T extends readonly unknown[]>(
    name: string,
    effects: readonly CallEffect[],
    samples: Iterable<T>,
    invoke: (inputs: T) => unknown,
    options?: CheckEffectsOptions): { checkedSamples: number; exercisedSignatures: number; totalSignatures: number } {
  const hasReceiver = options?.hasReceiver ?? true;
  const allowThrow = options?.allowThrow ?? false;
  const requireAllCovered = options?.requireAllCovered ?? true;
  const checkArrayFrames = options?.checkArrayFrames ?? false;
  const exercised = new Set<CallEffect>();
  let checkedSamples = 0;
  for (const inputs of samples) {
    checkedSamples++;
    const callSlots: unknown[] = hasReceiver ? [...inputs] : [undefined, ...inputs];
    const arraySnaps = checkArrayFrames ? snapshotArrays(callSlots) : [];
    const matching = effects.filter((e) => e.pre.every((f) => evaluateIndexFact(f, callSlots)));
    let result: unknown;
    try {
      result = invoke(inputs);
    } catch (e) {
      if (allowThrow) {
        if (checkArrayFrames) {
          for (const effect of matching) {
            checkArrayPreservation(name, effect.exits.exceptional, arraySnaps, `throw for ${JSON.stringify(inputs)}`);
          }
        }
        continue;
      }
      throw e;
    }
    let covered = false;
    for (const effect of matching) {
      covered = true;
      exercised.add(effect);
      if (checkArrayFrames) {
        checkArrayPreservation(name, effect.exits.normal, arraySnaps, `normal return for ${JSON.stringify(inputs)}`);
      }
      for (const fact of afterFacts(effect)) {
        assert.ok(evaluateIndexFact(fact, [result, ...callSlots]),
          `${name} on ${JSON.stringify(inputs)} returned ${JSON.stringify(result)}`);
      }
    }
    if (requireAllCovered) assert.ok(covered, name);
  }
  assert.equal(exercised.size, effects.length, `${name}: exercised ${exercised.size}/${effects.length} signatures`);
  return { checkedSamples, exercisedSignatures: exercised.size, totalSignatures: effects.length };
}

/** Identifies one callable inside a `.d.ts` contract file for `checkContract`. */
export type ContractTarget =
  | { readonly ambient: string }
  | { readonly module: string; readonly name: string; readonly member?: string }
  | { readonly global: string; readonly member?: string }
  | { readonly interface: string; readonly method: string }
  | { readonly arrayMethod: string }
  | { readonly primitive: "string" | "number" | "bigint" | "boolean"; readonly method: string };

const dummyRef = (): TypeTerm => ({ k: "atom", name: "unknown", span: [0, 0] });

const unrestrictedEffect: CallEffect = {
  exits: {
    normal: { frame: [{ region: "all", change: "any" }], ensures: [] },
    exceptional: { frame: [{ region: "all", change: "any" }], ensures: [] },
  },
  promise: null,
  requires: null,
  pre: [],
};

function describeTarget(target: ContractTarget): string {
  if ("ambient" in target) return `ambient ${target.ambient}`;
  if ("module" in target) return target.member ? `${target.module}:${target.name}.${target.member}` : `${target.module}:${target.name}`;
  if ("global" in target) return target.member ? `${target.global}.${target.member}` : target.global;
  if ("interface" in target) return `${target.interface}.prototype.${target.method}`;
  if ("arrayMethod" in target) return `Array.prototype.${target.arrayMethod}`;
  return `${target.primitive}.prototype.${target.method}`;
}

/** Load the `CallEffect[]` of a specific callable from a `.d.ts` contract file
 * using TScert's unified contract loader (`parseForeignContracts`). */
export function loadContractEffects(
    contractFile: string,
    target: ContractTarget,
    options?: { readonly enforceUserScope?: boolean }): { effects: CallEffect[]; hasReceiver: boolean } {
  const absolute = resolve(contractFile);
  const text = readFileSync(absolute, "utf8");
  const enforceUserScope = options?.enforceUserScope !== false;
  const parsed = parseForeignContracts(text, absolute, {
    definitions: typeRegistry,
    companions: typeCompanions,
    viewsUnion: views,
    recordMeta: true,
    userScope: enforceUserScope,
  });
  if (enforceUserScope) {
    assertUserContractScope(parsed, contractFile);
  }
  const effects: CallEffect[] = [];
  if ("ambient" in target) {
    const matched = parsed.globals.filter((g) => g.origin === "ambient" && g.global === target.ambient && g.member === undefined);
    for (const entry of matched) {
      const forms = entry.forms === undefined ? undefined
        : Array.isArray(entry.forms) ? entry.forms : entry.forms(dummyRef, dummyRef, dummyRef);
      if (forms) {
        for (const f of forms) effects.push(f.effect ?? entry.effect ?? unrestrictedEffect);
      } else {
        effects.push(entry.effect ?? unrestrictedEffect);
      }
    }
    if (effects.length === 0) throw Error(`${contractFile}: no @origin ambient contract for ${target.ambient}`);
    return { effects, hasReceiver: false };
  }
  if ("module" in target) {
    const matched = parsed.modules.filter((m) =>
      m.module === target.module && m.name === target.name && m.member === target.member);
    for (const entry of matched) {
      effects.push(entry.effect ?? unrestrictedEffect);
    }
    if (effects.length === 0) throw Error(`${contractFile}: no module callable contract for ${describeTarget(target)}`);
    return { effects, hasReceiver: false };
  }
  if ("global" in target) {
    const matched = parsed.globals.filter((g) => g.global === target.global && g.member === target.member);
    for (const entry of matched) {
      const forms = entry.forms === undefined ? undefined
        : Array.isArray(entry.forms) ? entry.forms : entry.forms(dummyRef, dummyRef, dummyRef);
      if (forms) {
        for (const f of forms) effects.push(f.effect ?? entry.effect ?? unrestrictedEffect);
      } else {
        effects.push(entry.effect ?? unrestrictedEffect);
      }
    }
    if (effects.length === 0) throw Error(`${contractFile}: no global contract for ${describeTarget(target)}`);
    return { effects, hasReceiver: false };
  }
  const ifaceName = "interface" in target ? target.interface
    : "arrayMethod" in target ? "Array"
    : target.primitive === "string" ? "String"
    : target.primitive === "number" ? "Number"
    : target.primitive === "bigint" ? "BigInt" : "Boolean";
  const methodName = "interface" in target ? target.method
    : "arrayMethod" in target ? target.arrayMethod : target.method;
  const entries = parsed.interfaces.get(ifaceName)?.filter((e) => e.name === methodName) ?? [];
  for (const entry of entries) {
    if (entry.stated) for (const s of entry.stated) effects.push(s.effect ?? entry.effect ?? unrestrictedEffect);
    else effects.push(entry.effect ?? unrestrictedEffect);
  }
  if (effects.length === 0) throw Error(`${contractFile}: no interface method contract for ${describeTarget(target)}`);
  return { effects, hasReceiver: true };
}

export type ContractCheckOptions = {
  readonly allowThrow?: boolean;
  readonly requireAllCovered?: boolean;
  readonly checkArrayFrames?: boolean;
  readonly enforceUserScope?: boolean;
};

export type ContractCheckSummary = {
  readonly target: string;
  readonly checkedSamples: number;
  readonly exercisedSignatures: number;
  readonly totalSignatures: number;
};

/** Load a `.d.ts` contract via TScert's unified loader and exercise a concrete
 * JS implementation against every `@requires`, `@ensures`, and array-frame
 * promise stated by the contract. */
export function checkContract<T extends readonly unknown[]>(
    contractFile: string,
    target: ContractTarget,
    samples: Iterable<T>,
    invoke: (inputs: T) => unknown,
    options?: ContractCheckOptions): ContractCheckSummary {
  const loaded = loadContractEffects(
    contractFile,
    target,
    options?.enforceUserScope === undefined ? undefined : { enforceUserScope: options.enforceUserScope },
  );
  const label = describeTarget(target);
  const summary = checkEffects(label, loaded.effects, samples, invoke, {
    hasReceiver: loaded.hasReceiver,
    allowThrow: options?.allowThrow ?? false,
    requireAllCovered: options?.requireAllCovered ?? true,
    checkArrayFrames: options?.checkArrayFrames ?? true,
  });
  return { target: label, ...summary };
}
