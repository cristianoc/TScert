// Enforced Node-test coverage for every native bound contract across the
// entire front end (`primitiveSpec`, `arraySpec`, `interfaceSpec`,
// `globalsSpec`, `modulesSpec`, and `intrinsics`), plus unit and refusal tests
// for the declarative `.d.ts` foreign contract loader (`tools/foreign-contracts.mts`).
//
// Mirrors `tests/builtin-trust.mts`: every native contract carrying any
// `IndexFact` (`pre` or normal-return `fact after 0` postcondition) MUST have
// a live Node check exercising every bounded signature, or an explicit
// `notInNode` exemption. Adding a new bound contract without a Node test
// fails this suite automatically.
import assert from "node:assert/strict";
import { cpSync, mkdirSync, symlinkSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { arraySpec, interfaceSpec, primitiveSpec } from "../tools/array-prototype.mts";
import { globalsSpec } from "../tools/library-globals.mts";
import { modulesSpec } from "../tools/library-modules.mts";
import {
  arrayFilledName, arrayLengthName, byteAtName, byteLengthName, byteSetName,
  byteSubarrayName, elementAtName, intrinsicTrust, intrinsics,
} from "../tools/intrinsics.mts";
import {
  combineHostFamily, parseForeignContracts, parseHostFamilyAudit, parseHostFamilyOverlay,
  parseOpenReadKeys,
} from "../tools/foreign-contracts.mts";
import {
  diffHostAudit, formatHostAudit, generateHostAudit, scaffoldOverlay, summarizeHostAudit,
} from "../dev/host-audit.mts";
import { runDirectory } from "../pipeline/run-directory.mts";
import { nativeBounds } from "../tools/named-record.mts";
import { signatureEffects } from "../tools/builtin-trust.mts";
import type { CallEffect, GuardTag, IndexFact, TypeTerm } from "../tools/declaration-types.mts";

function must<T>(value: T | null | undefined, message: string): T {
  assert.ok(value !== null && value !== undefined, message);
  return value;
}

function matchesTag(value: unknown, tag: GuardTag): boolean {
  if (tag === "null") return value === null;
  if (tag === "undefined") return value === undefined;
  if (tag === "true") return value === true;
  if (tag === "false") return value === false;
  if (tag === "notNull") return value !== null;
  if (tag === "notUndefined") return value !== undefined;
  if (tag === "notTrue") return value !== true;
  return value !== false;
}

type AnyTypedView = Uint8Array | Uint16Array | Int32Array | Float64Array;

function isTypedView(value: unknown): value is AnyTypedView {
  return value instanceof Uint8Array || value instanceof Uint16Array ||
    value instanceof Int32Array || value instanceof Float64Array;
}

function readTerm(kind: string, value: unknown): number | undefined {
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

// Evaluate emitted facts independently of annotation elaboration.
// Fail on an unexpected fact shape so a change cannot silently drop an obligation.
function holds(f: IndexFact, slots: readonly unknown[]): boolean {
  if (f.int) return Number.isSafeInteger(slots[f.int.slot]);
  if (f.pastSafe) return slots[f.pastSafe.slot] === 2 ** 53;
  if (f.ownKey) {
    const obj = slots[f.ownKey.object];
    const key = slots[f.ownKey.key];
    return typeof obj === "object" && obj !== null && (typeof key === "string" || typeof key === "number" || typeof key === "symbol")
      && Object.prototype.hasOwnProperty.call(obj, key);
  }
  if (f.either) return holds(f.either.left, slots) || holds(f.either.right, slots);
  if (f.bound) {
    const arr = slots[f.bound.array];
    const idx = slots[f.bound.index];
    if (!Array.isArray(arr) || typeof idx !== "number" || !Number.isSafeInteger(idx) || idx < 0) return false;
    return f.bound.strict ? idx < arr.length : idx <= arr.length;
  }
  if (f.guarded) {
    assert.equal(f.guarded.path.length, 0);
    if (matchesTag(slots[f.guarded.slot], f.guarded.tag)) return true;
    return holds(f.guarded.body, slots);
  }
  if (f.linear) {
    const comparison = must(f.linear.fact.le, "expected an integer upper bound");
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
    const idx = must(readTerm(String(first[0].kind), slots[first[0].slot]), "element index term") + Number(f.element.index.offset);
    const expected: unknown = Array.isArray(seq) ? seq[idx]
      : isTypedView(seq) ? seq[idx] : assert.fail("expected array or typed array");
    return Object.is(slots[f.element.value], expected);
  }
  assert.fail(`unexpected fact shape: ${JSON.stringify(f)}`);
}

function afterFacts(effect: CallEffect): IndexFact[] {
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

function hasIndexFacts(effect: CallEffect): boolean {
  return effect.pre.length > 0 || afterFacts(effect).length > 0;
}

function checkEffects<T extends readonly unknown[]>(
    name: string,
    effects: readonly CallEffect[],
    samples: Iterable<T>,
    invoke: (inputs: T) => unknown,
    options?: { hasReceiver?: boolean; allowThrow?: boolean; requireAllCovered?: boolean }): void {
  const hasReceiver = options?.hasReceiver ?? true;
  const allowThrow = options?.allowThrow ?? false;
  const requireAllCovered = options?.requireAllCovered ?? true;
  const exercised = new Set<CallEffect>();
  for (const inputs of samples) {
    let result: unknown;
    try {
      result = invoke(inputs);
    } catch (e) {
      if (allowThrow) continue;
      throw e;
    }
    const callSlots: unknown[] = hasReceiver ? [...inputs] : [undefined, ...inputs];
    let covered = false;
    for (const effect of effects) {
      if (!effect.pre.every(f => holds(f, callSlots))) continue;
      covered = true;
      exercised.add(effect);
      for (const fact of afterFacts(effect)) {
        assert.ok(holds(fact, [result, ...callSlots]),
          `${name} on ${JSON.stringify(inputs)} returned ${JSON.stringify(result)}`);
      }
    }
    if (requireAllCovered) assert.ok(covered, name);
  }
  assert.equal(exercised.size, effects.length, `${name}: exercised ${exercised.size}/${effects.length} signatures`);
}

// ---------------------------------------------------------------------------
// 1. Collect EVERY native contract carrying IndexFacts across all registries
// ---------------------------------------------------------------------------

const discovered = new Map<string, CallEffect[]>();
function recordBounded(name: string, effects: readonly (CallEffect | undefined)[]): void {
  const bounded = effects.filter((e): e is CallEffect => e !== undefined && hasIndexFacts(e));
  if (bounded.length === 0) return;
  const existing = discovered.get(name) ?? [];
  for (const eff of bounded) {
    if (!existing.includes(eff)) existing.push(eff);
  }
  discovered.set(name, existing);
}

for (const [kind, entries] of Object.entries(primitiveSpec)) {
  const label = kind === "string" ? "String" : kind === "number" ? "Number" : kind === "bigint" ? "BigInt" : "Boolean";
  for (const entry of entries) {
    const effects = entry.stated ? entry.stated.map(s => s.effect ?? entry.effect) : [entry.effect];
    recordBounded(`${label}.prototype.${entry.name}`, effects);
  }
}
for (const entry of arraySpec) {
  const effects = entry.stated ? entry.stated.map(s => s.effect ?? entry.effect) : [entry.effect];
  recordBounded(`Array.prototype.${entry.name}`, effects);
}
for (const [iface, entries] of interfaceSpec.entries()) {
  for (const entry of entries) {
    const effects = entry.stated ? entry.stated.map(s => s.effect ?? entry.effect) : [entry.effect];
    recordBounded(`${iface}.prototype.${entry.name}`, effects);
  }
}
const dummyRef = (): TypeTerm => ({ k: "atom", name: "unknown", span: [0, 0] });
for (const entry of globalsSpec) {
  const name = entry.member === undefined ? entry.global : `${entry.global}.${entry.member}`;
  const forms = entry.forms === undefined ? undefined
    : Array.isArray(entry.forms) ? entry.forms : entry.forms(dummyRef, dummyRef, dummyRef);
  const effects = forms ? forms.map(f => f.effect ?? entry.effect) : [entry.effect];
  recordBounded(name, effects);
}
for (const entry of modulesSpec) {
  const name = `${entry.module}.${entry.member ?? entry.name}`;
  recordBounded(name, [entry.effect]);
}
const dummyPromise = (arg: TypeTerm): TypeTerm => arg;
const dummyView = (): TypeTerm => ({ k: "atom", name: "unknown", span: [0, 0] });
for (const def of intrinsics(dummyPromise, new Set(intrinsicTrust.keys()), dummyView)) {
  recordBounded(def.name, signatureEffects(def.type));
}

// ---------------------------------------------------------------------------
// 2. Live Node checks for every discovered bound contract
// ---------------------------------------------------------------------------

const pieces = ["", "a", " ", "\n", "\u00a0", "\ufeff", "🌿", "\ud800", "\udc00"];
const strings = pieces.flatMap(a => pieces.map(b => a + b));
const indices = [-Infinity, -1, 0, 1, 1.5, 2, 3, 4, Infinity, NaN];
const arrays: number[][] = [[], [1], [1, 2], [1, 2, 1]];
const typedViews: AnyTypedView[] = [
  new Uint8Array([0, 255]),
  new Uint16Array([0, 65535]),
  new Int32Array([-2147483648, 0, 2147483647]),
  new Float64Array([-1.5, 0, NaN]),
];

const searches: [string, string, number | undefined][] = [];
for (const s of strings)
  for (const needle of pieces)
    for (const pos of [undefined, -Infinity, -1, 0, 1.5, s.length, Infinity, NaN])
      searches.push([s, needle, pos]);
const charReads: [string, number][] = [];
for (const s of strings) for (const i of indices) charReads.push([s, i]);
const slices: [string, number, number][] = [];
for (const s of pieces)
  for (const start of [-1, 0, 1, 1.5, s.length, s.length + 1, NaN])
    for (const end of [-1, 0, 1, 1.5, s.length, s.length + 1, NaN])
      slices.push([s, start, end]);

function checkTypedCtor(name: string, ctor: new (len: number) => AnyTypedView, effects: readonly CallEffect[]): void {
  // Exercise normal safe-integer lengths and 2^53 (which satisfies `pastSafe` and throws RangeError).
  checkEffects(name, effects, [[-1], [0], [1], [3], [1.5], [2 ** 53], [NaN]],
    ([n]) => new ctor(n), { hasReceiver: false, allowThrow: true, requireAllCovered: false });
}

const boundChecks: Readonly<Record<string, (effects: readonly CallEffect[]) => void>> = {
  "String.prototype.charCodeAt": effects =>
    checkEffects("String.prototype.charCodeAt", effects, charReads, ([s, i]) => s.charCodeAt(i), { requireAllCovered: false }),
  "String.prototype.indexOf": effects =>
    checkEffects("String.prototype.indexOf", effects, searches, ([s, needle, pos]) => s.indexOf(needle, pos)),
  "String.prototype.lastIndexOf": effects =>
    checkEffects("String.prototype.lastIndexOf", effects, searches, ([s, needle, pos]) => s.lastIndexOf(needle, pos)),
  "String.prototype.slice": effects =>
    checkEffects("String.prototype.slice", effects, slices, ([s, start, end]) => s.slice(start, end), { requireAllCovered: false }),
  "String.prototype.codePointAt": effects =>
    checkEffects("String.prototype.codePointAt", effects, charReads, ([s, i]) => s.codePointAt(i), { requireAllCovered: false }),
  "String.prototype.trim": effects =>
    checkEffects("String.prototype.trim", effects, strings.map((s): [string] => [s]), ([s]) => s.trim()),
  "String.prototype.trimStart": effects =>
    checkEffects("String.prototype.trimStart", effects, strings.map((s): [string] => [s]), ([s]) => s.trimStart()),
  "String.prototype.trimEnd": effects =>
    checkEffects("String.prototype.trimEnd", effects, strings.map((s): [string] => [s]), ([s]) => s.trimEnd()),
  "String.prototype.at": effects => {
    const samples: [string, number][] = [];
    for (const s of strings) for (const i of [-5, -2, -1.5, -1, -0.5, 0, 0.5, 1, 2, 5, NaN, Infinity, -Infinity]) samples.push([s, i]);
    checkEffects("String.prototype.at", effects, samples, ([s, i]) => s.at(i));
  },
  "Array.prototype.at": effects => {
    const dirtyEmpty: number[] = [];
    dirtyEmpty[-1] = 99;
    const dirtyOne: number[] = [10];
    dirtyOne[-1] = 99;
    const samples: [number[], number][] = [];
    for (const a of [...arrays, dirtyEmpty, dirtyOne])
      for (const i of [-5, -2, -1.5, -1, -0.5, 0, 0.5, 1, 2, 5, NaN, Infinity, -Infinity]) samples.push([a, i]);
    checkEffects("Array.prototype.at", effects, samples, ([a, i]) => a.at(i));
  },
  "Array.prototype.indexOf": effects => {
    const samples: [number[], number, number | undefined][] = [];
    for (const a of arrays) for (const x of [0, 1, 2]) for (const from of [undefined, -2, 0, 1, 5]) samples.push([a, x, from]);
    checkEffects("Array.prototype.indexOf", effects, samples, ([a, x, from]) => a.indexOf(x, from));
  },
  "Array.prototype.slice": effects =>
    checkEffects("Array.prototype.slice", effects, arrays.map((a): [number[]] => [a]), ([a]) => a.slice()),
  "Array.prototype.map": effects => {
    const keepEffects = effects.filter(e => afterFacts(e).length === 2);
    const growEffects = effects.filter(e => afterFacts(e).length === 1);
    assert.equal(keepEffects.length + growEffects.length, effects.length);
    checkEffects("Array.prototype.map(keep)", keepEffects, arrays.map((a): [number[]] => [a]), ([a]) => a.map(x => x + 1));
    checkEffects("Array.prototype.map(grow)", growEffects, arrays.map((a): [number[]] => [[...a]]), ([a]) => a.map(x => { a.push(x); return x; }));
  },
  "Array.from": effects => {
    const exactEffects = effects.filter(e => e.pre.length > 0);
    const exactPureEffects = exactEffects.filter(e => afterFacts(e).length > 0);
    const exactImpureEffects = exactEffects.filter(e => afterFacts(e).length === 0);
    const arrayEffects = effects.filter(e => e.pre.length === 0);
    assert.ok(exactPureEffects.length > 0 && exactImpureEffects.length > 0 && arrayEffects.length > 0,
      "Array.from exposes pure Exact (with length ensures), effectful Exact (without post-call length ensures), and Dense array bounded effects");
    const lengthInputs: [{ length: number }][] = [-Infinity, -1, -0, 0, 1, 1.5, 2, 5, NaN, Infinity, 2 ** 32].map(n => [{ length: n }]);
    checkEffects(
      "Array.from(exact-length-pure)",
      exactPureEffects,
      lengthInputs,
      ([o]) => Array.from(o, (_v, k) => k),
      { hasReceiver: false, requireAllCovered: false, allowThrow: true },
    );
    checkEffects(
      "Array.from(exact-length-mutating)",
      exactImpureEffects,
      [0, 1, 2].map((n): [{ length: number }] => [{ length: n }]),
      ([o]) => Array.from(o, (_v, k) => { o.length = 100; return k; }),
      { hasReceiver: false },
    );
    checkEffects(
      "Array.from(dense-array)",
      arrayEffects,
      arrays.map((a): [number[]] => [a]),
      ([a]) => Array.from(a, (v) => v + 1),
      { hasReceiver: false },
    );
  },
  "Number.isSafeInteger": effects => {
    const values: unknown[] = [-Infinity, -9007199254740992, -9007199254740991, -1, -0, 0, 1, 1.5, 9007199254740991, 9007199254740992, Infinity, NaN, "1", null, undefined, true, false, {}];
    checkEffects("Number.isSafeInteger", effects, values.map((v): [unknown] => [v]),
      ([v]) => Number.isSafeInteger(v), { hasReceiver: false });
  },
  "Math.min": effects => {
    const nums = [-Infinity, -9007199254740991, -1, -0, 0, 1, 1.5, 9007199254740991, Infinity, NaN];
    const samples: [number, number][] = [];
    for (const a of nums) for (const b of nums) samples.push([a, b]);
    checkEffects("Math.min", effects, samples, ([a, b]) => Math.min(a, b), { hasReceiver: false, requireAllCovered: false });
  },
  "Math.max": effects => {
    const nums = [-Infinity, -9007199254740991, -1, -0, 0, 1, 1.5, 9007199254740991, Infinity, NaN];
    const samples: [number, number][] = [];
    for (const a of nums) for (const b of nums) samples.push([a, b]);
    checkEffects("Math.max", effects, samples, ([a, b]) => Math.max(a, b), { hasReceiver: false, requireAllCovered: false });
  },
  "Math.floor": effects => {
    const nums = [-Infinity, -9007199254740992, -9007199254740991, -1.5, -1, -0.5, -0, 0, 0.5, 1, 1.5, 9007199254740991, 9007199254740992, Infinity, NaN];
    checkEffects("Math.floor", effects, nums.map((x): [number] => [x]), ([x]) => Math.floor(x), { hasReceiver: false, requireAllCovered: false });
  },
  "Math.ceil": effects => {
    const nums = [-Infinity, -9007199254740992, -9007199254740991, -1.5, -1, -0.5, -0, 0, 0.5, 1, 1.5, 9007199254740991, 9007199254740992, Infinity, NaN];
    checkEffects("Math.ceil", effects, nums.map((x): [number] => [x]), ([x]) => Math.ceil(x), { hasReceiver: false, requireAllCovered: false });
  },
  "Math.trunc": effects => {
    const nums = [-Infinity, -9007199254740992, -9007199254740991, -1.5, -1, -0.5, -0, 0, 0.5, 1, 1.5, 9007199254740991, 9007199254740992, Infinity, NaN];
    checkEffects("Math.trunc", effects, nums.map((x): [number] => [x]), ([x]) => Math.trunc(x), { hasReceiver: false, requireAllCovered: false });
  },
  "Object.hasOwn": effects => {
    const sym = Symbol("k");
    const dicts: Record<PropertyKey, unknown>[] = [{}, { a: 1, "0": 2, [sym]: 3 }, { toString: 42 }];
    const keys: PropertyKey[] = ["a", "b", "toString", "constructor", "0", 0, 1, sym, Symbol("missing")];
    const samples: [Record<PropertyKey, unknown>, PropertyKey][] = [];
    for (const d of dicts) for (const k of keys) samples.push([d, k]);
    checkEffects("Object.hasOwn", effects, samples, ([d, k]) => Object.hasOwn(d, k), { hasReceiver: false });
  },
  "Uint8Array": effects => checkTypedCtor("Uint8Array", Uint8Array, effects),
  "Uint16Array": effects => checkTypedCtor("Uint16Array", Uint16Array, effects),
  "Int32Array": effects => checkTypedCtor("Int32Array", Int32Array, effects),
  "Float64Array": effects => checkTypedCtor("Float64Array", Float64Array, effects),
  [arrayLengthName]: effects =>
    checkEffects(arrayLengthName, effects,
      [[-1], [0], [1], [1.5], [7], [0xffffffff], [0x100000000], [NaN]],
      ([n]) => new Array(n).length, { hasReceiver: false, allowThrow: true }),
  [arrayFilledName]: effects => {
    const fillSamples: [number, unknown][] = [];
    for (const n of [0, 1, 3]) for (const v of [null, undefined, true, false, 0, "a"]) fillSamples.push([n, v]);
    checkEffects(arrayFilledName, effects, fillSamples, ([n, v]) => new Array(n).fill(v), { hasReceiver: false });
  },
  [byteLengthName]: effects =>
    checkEffects(byteLengthName, effects, typedViews.map((v): [AnyTypedView] => [v]), ([v]) => v.length, { hasReceiver: false }),
  [byteAtName]: effects => {
    const unbounded = must(effects[0], "%ByteAt% unbounded");
    const samples: [AnyTypedView, number][] = [];
    for (const v of typedViews) for (const i of [-1, 0, 1, 1.5, v.length, NaN]) samples.push([v, i]);
    checkEffects(`${byteAtName}(unbounded)`, [unbounded], samples, ([v, i]) => v[i], { hasReceiver: false });
    const bounded = effects.slice(1);
    assert.equal(bounded.length, 4);
    for (let k = 0; k < typedViews.length; k++) {
      const view = must(typedViews[k], "view");
      const eff = must(bounded[k], "bounded byteAt effect");
      checkEffects(`${byteAtName}(view#${k})`, [eff],
        [-1, 0, 1, view.length, NaN].map((i): [AnyTypedView, number] => [view, i]),
        ([v, i]) => v[i], { hasReceiver: false, requireAllCovered: false });
    }
  },
  [byteSetName]: effects => {
    assert.equal(effects.length, 4);
    const writes: [AnyTypedView, number[]][] = [
      [new Uint8Array(2), [-1, 0, 255, 256]],
      [new Uint16Array(2), [-1, 0, 65535, 65536]],
      [new Int32Array(2), [-2147483649, -2147483648, 0, 2147483647, 2147483648]],
      [new Float64Array(2), [-1, 0, 42]],
    ];
    for (let k = 0; k < writes.length; k++) {
      const [view, vals] = must(writes[k], "write view");
      const eff = must(effects[k], "byteSet effect");
      const samples: [AnyTypedView, number, number][] = [];
      for (const i of [-1, 0, 1, view.length]) for (const val of vals) samples.push([view, i, val]);
      checkEffects(`${byteSetName}(view#${k})`, [eff], samples,
        ([v, i, val]) => {
          v[i] = val;
          if (eff.pre.every(f => holds(f, [undefined, v, i, val]))) assert.equal(v[i], val);
          return val;
        },
        { hasReceiver: false, requireAllCovered: false });
    }
  },
  [byteSubarrayName]: effects => {
    const samples: [AnyTypedView, number, number][] = [];
    for (const v of typedViews)
      for (const begin of [-1, 0, 1, v.length])
        for (const end of [-1, 0, 1, v.length, v.length + 1])
          samples.push([v, begin, end]);
    checkEffects(byteSubarrayName, effects, samples,
      ([v, begin, end]) => v.subarray(begin, end), { hasReceiver: false, requireAllCovered: false });
  },
  [elementAtName]: effects => {
    const samples: [number[], number][] = [];
    for (const a of arrays) for (const i of [-1, 0, 1, 1.5, a.length, NaN]) samples.push([a, i]);
    checkEffects(elementAtName, effects, samples, ([a, i]) => a[i], { hasReceiver: false, requireAllCovered: false });
  },
};

/** Bound contracts that Node does not provide (e.g. browser-only DOM APIs),
 * each with the specification section showing why it cannot run under Node. */
const notInNode: Readonly<Record<string, string>> = {};

// Completeness enforcement: every discovered bound contract MUST be checked
// under Node (or explicitly exempted in `notInNode`), and no stale checks exist.
for (const [name, effects] of discovered.entries()) {
  const check = boundChecks[name];
  if (check === undefined) {
    assert.ok(notInNode[name] !== undefined && notInNode[name].trim().length > 0,
      `native bound contract ${name} has no Node check in tests/native-contracts.mts (and no notInNode exemption)`);
    continue;
  }
  check(effects);
}
for (const name of Object.keys(boundChecks)) {
  assert.ok(discovered.has(name), `stale Node bound check in tests/native-contracts.mts: ${name} has no bound contract`);
}
for (const name of Object.keys(notInNode)) {
  assert.ok(discovered.has(name), `stale notInNode exemption in tests/native-contracts.mts: ${name} has no bound contract`);
}

// ---------------------------------------------------------------------------
// 3. Declarative `.d.ts` foreign contract loader tests & load-time refusals
// ---------------------------------------------------------------------------

{
  // Positive: interface, namespace, and module declarations with Effects, Fresh,
  // Dense, SafeInt, @requires, @ensures, @onThrow, and local type aliases.
  const loaded = parseForeignContracts(`
    export {};
    type TagList = string | Dense<readonly string[]>;
    interface String {
      /**
       * @spec ECMA-262 sec-string.prototype.slice
       * @reviewed slice(start?: number, end?: number): string;
       * @requires safeInteger(start) && safeInteger(end) && 0 <= start && start <= end && end <= this.length
       * @ensures result.length === end - start
       */
      slice(start: number, end: number): Effects<{}, string>;
      slice(start?: number, end?: number): string;
    }
    declare namespace Math {
      /**
       * @spec ECMA-262 sec-math.abs
       * @reviewed abs(x: number): number;
       * @requires safeInteger(x) && 0 <= x
       * @ensures safeInteger(result) && result === x
       */
      function abs(x: number): Effects<{}, number>;
    }
    declare module "node:path" {
      /**
       * @spec Node.js path.basename
       * @onThrow footprint
       * @reviewed export function basename(path: string, suffix?: string): string;
       * @ensures result.length <= path.length
       */
      export function basename(path: string, suffix?: string): Effects<{ onThrow: true }, string>;
    }
  `, "fixture.d.ts");
  assert.equal(loaded.interfaces.get("String")?.length, 1);
  assert.equal(loaded.globals.length, 1);
  assert.equal(loaded.modules.length, 1);
  const pathEntry = must(loaded.modules[0], "node:path module entry");
  assert.equal(pathEntry.module, "path");
  assert.equal(pathEntry.name, "basename");
  assert.equal(pathEntry.trust.onThrow, "footprint");
  assert.equal(afterFacts(must(pathEntry.effect, "basename effect")).length, 1);

  // Refusals: missing @spec, typo tag, @onThrow mismatch, bad clause, duplicate binding.
  assert.throws(() => parseForeignContracts(`interface String { toString(): string; }`, "bad.d.ts"),
    /states no spec/);
  assert.throws(() => parseForeignContracts(`interface String { /** @spec s\n * @ensure result.length <= this.length */ trim(): Effects<{}, string>; }`, "bad.d.ts"),
    /unknown foreign-contract tag @ensure/);
  assert.throws(() => parseForeignContracts(`interface String { /** @spec s\n * @onThrow footprint */ trim(): Effects<{}, string>; }`, "bad.d.ts"),
    /states onThrow footprint, its effects top/);
  assert.throws(() => parseForeignContracts(`interface String { /** @spec s */ trim(): Effects<{ onThrow: true }, string>; }`, "bad.d.ts"),
    /states onThrow top, its effects footprint/);
  assert.throws(() => parseForeignContracts(`interface String { /** @spec s\n * @requires 0 < nope.length */ trim(): Effects<{}, string>; }`, "bad.d.ts"),
    /no parameter/);
  assert.throws(() => parseForeignContracts(`interface String { /** @spec s */ trim(): string; /** @spec s2 */ trim(): string; }`, "bad.d.ts"),
    /first overload only/);

  const num: TypeTerm = { k: "atom", name: "number", span: [0, 0] };
  assert.throws(() => nativeBounds({ params: [["x", num]], requires: ["0 < missing.length"] }), /no parameter/);
  assert.throws(() => nativeBounds({ params: [["x", num]], requires: ["0 < x.length"] }), /no record type/);
  assert.throws(() => nativeBounds({ params: [["x", num], ["x", num]], requires: ["safeInteger(x)"] }), /duplicate/);
  assert.throws(() => nativeBounds({ params: [["this", num]], requires: ["safeInteger(this)"] }), /duplicate/);
  assert.throws(() => nativeBounds({ params: [["x", num]], ensures: ["safeInteger(result)"] }), /result type/);
  // Positive: AtMost footprint polymorphism, quoted receiver frames, @typeModule
  // with host get/set accessors, @constructs + @lowering, merged default+namespace
  // modules, and Intrinsics namespace overloads.
  const extended = parseForeignContracts(`
    export {};
    /**
     * @typeModule tscert/test-dom
     * @hostTag dom:box
     * @reviewed [library] interface Box
     */
    interface Box {
      readonly width: number;
      /**
       * @spec Test Box.title get
       * @intrinsic %BoxGet:title%
       */
      get title(): string;
      /**
       * @spec Test Box.title set
       * @intrinsic %BoxSet:title%
       */
      set title(value: string);
    }
    interface Bag<T> {
      /**
       * @spec Test Bag.forEach
       * @from Bag
       * @reviewed forEach(fn: (v: T) => void): void;
       * @minSpine grow
       */
      forEach<E extends AtMost<{ values: "any"; spines: "any" }>>(
        fn: (v: T) => Effects<E, void>
      ): Effects<E, void>;
      /**
       * @spec Test Bag.add
       * @from Bag
       * @reviewed add(v: T): this;
       */
      add(v: T): Effects<{ "this.size": "scalar" }, this>;
    }
    /**
     * @spec Test Box constructor
     * @constructs
     * @reviewed new (): Box;
     */
    declare const Box: { new (): Effects<{}, FreshObject<Box>>; };
    declare module "node:demo" {
      /**
       * @spec Test demo default
       * @lowering test
       * @reviewed function demo(v: unknown): asserts v;
       */
      function demo(v: unknown): void;
      namespace demo {
        /**
         * @spec Test demo.ok
         * @reviewed function ok(v: unknown): asserts v;
         */
        function ok(v: unknown): void;
      }
      export default demo;
    }
    declare namespace Intrinsics {
      /**
       * @intrinsic %Demo%
       * @spec Test %Demo%
       * @onThrow top
       */
      function demo(x: string): Effects<{}, number>;
      function demo(x: number): Effects<{}, string>;
    }
  `, "extended.d.ts");
  assert.equal(extended.types.length, 1);
  assert.equal(extended.hostGetters.length, 1);
  assert.equal(extended.hostSetters.length, 1);
  assert.equal(extended.hostGetters[0]?.intrinsic, "%BoxGet:title%");
  assert.equal(extended.hostSetters[0]?.intrinsic, "%BoxSet:title%");
  assert.equal(extended.interfaces.get("Bag")?.length, 2);
  assert.equal(extended.globals.length, 1);
  assert.equal(extended.globals[0]?.constructs, true);
  assert.equal(extended.modules.length, 2);
  assert.equal(extended.modules[0]?.name, "default");
  assert.equal(extended.modules[0]?.lowering, "test");
  assert.equal(extended.modules[1]?.member, "ok");
  assert.equal(extended.intrinsics.length, 1);
  const builtDemo = must(extended.intrinsics[0], "demo intrinsic").build(t => t, () => num);
  assert.equal(builtDemo.k, "intersection");
  assert.equal(builtDemo.parts.length, 2);

  // `E extends Footprint` and named footprint aliases desugar identically to inline literals.
  const aliased = parseForeignContracts(`
    type KeepSpines = { values: "any"; spines: "keep" };
    interface Bag<T> {
      /**
       * @spec Test Bag.forEach
       * @from Bag
       * @reviewed forEach(fn: (v: T) => void): void;
       * @minSpine grow
       */
      forEach<E extends Footprint>(
        fn: (v: T) => Effects<E, void>
      ): Effects<E, void>;
      /**
       * @spec Test Bag.map
       * @from Bag
       * @reviewed map(fn: (v: T) => T): T[];
       */
      map<E extends AtMost<KeepSpines>>(
        fn: (v: T) => Effects<E, T>
      ): Effects<KeepSpines, T[]>;
    }
  `, "aliased.d.ts");
  const inline = parseForeignContracts(`
    interface Bag<T> {
      /**
       * @spec Test Bag.forEach
       * @from Bag
       * @reviewed forEach(fn: (v: T) => void): void;
       * @minSpine grow
       */
      forEach<E extends AtMost<{ values: "any"; spines: "any" }>>(
        fn: (v: T) => Effects<E, void>
      ): Effects<E, void>;
      /**
       * @spec Test Bag.map
       * @from Bag
       * @reviewed map(fn: (v: T) => T): T[];
       */
      map<E extends AtMost<{ values: "any"; spines: "keep" }>>(
        fn: (v: T) => Effects<E, T>
      ): Effects<{ values: "any"; spines: "keep" }, T[]>;
    }
  `, "inline.d.ts");
  assert.deepEqual(aliased.interfaces.get("Bag"), inline.interfaces.get("Bag"));

  assert.throws(
    () => parseForeignContracts(`
      type NotAFootprint = string;
      interface Bad {
        /** @spec Test bad alias @reviewed f(): void; */
        f<E extends AtMost<NotAFootprint>>(): Effects<E, void>;
      }
    `, "bad-alias.d.ts"),
    /must be an object literal type/,
  );
  assert.throws(
    () => parseForeignContracts(`
      type BadKey = { values: "bogus" };
      interface Bad {
        /** @spec Test bad key @reviewed f(): void; */
        f(): Effects<BadKey, void>;
      }
    `, "bad-key.d.ts"),
    /invalid change for values/,
  );

  // Generic `@symbolMark`, `@typeModule` template with computed symbol keys, and `@absentHook`.
  const templated = parseForeignContracts(`
    /** @symbolMark acme/brand */
    declare const AcmeMark: unique symbol;

    /** @typeModule acme/brand */
    export type AcmeCursor<T> = IterableIterator<T> & {
      readonly [AcmeMark]: undefined;
    };

    /** @typeModule acme/brand */
    export interface AcmeView<T> {
      readonly [Symbol.toStringTag]: string;
      [Symbol.iterator](): Effects<{}, AcmeCursor<T>>;
    }

    interface Array<T> {
      /**
       * @spec Test absent hook
       * @absentHook toPrimitive
       * @requiredBy join
       */
      readonly [Symbol.toPrimitive]?: undefined;
    }
  `, "acme.d.ts");
  assert.deepEqual(templated.symbolMarks.get("AcmeMark"), { module: "acme/brand", name: "AcmeMark", span: [0, 0] });
  const cursorTmpl = must(templated.templates.get("AcmeCursor"), "AcmeCursor template");
  const cursorDef = cursorTmpl.build({
    symbol: key => key === "AcmeMark" ? 7 : -1,
    reference: (name, args) => name === "IterableIterator" && args[0] ? { k: "array", presence: "readable", readonly: true, element: args[0], span: [0, 0] } : undefined,
  });
  assert.equal(cursorDef.parameters.length, 1);
  assert.equal(cursorDef.expression?.k, "intersection");
  const viewTmpl = must(templated.templates.get("AcmeView"), "AcmeView template");
  const viewDef = viewTmpl.build({
    symbol: key => key === "Symbol.toStringTag" ? 1 : 2,
  });
  assert.equal(viewDef.expression?.k, "object");
  const hooks = must(templated.prototypeHooks.get("Array"), "Array prototype hooks");
  assert.equal(hooks.length, 1);
  assert.equal(hooks[0]?.symbol, "toPrimitive");
  assert.deepEqual(hooks[0]?.requiredBy, ["join"]);

  // `@openRead` and `@openReadReceiver` allowlist extraction (explicit list and bare member).
  const openKeys = parseOpenReadKeys(`
    /**
     * @openRead alpha, beta
     * @openReadReceiver gamma
     */
    export {};
    interface Box {
      /** @openRead */
      readonly delta: string;
    }
  `, "open.d.ts");
  assert.deepEqual([...openKeys.audited].sort(), ["alpha", "beta", "delta"]);
  assert.deepEqual([...openKeys.receiver].sort(), ["gamma"]);

  // Generic host-family overlay (.d.ts) + audit lockfile (.audit.json) parsing
  // and strict fail-closed combination (non-TypeScript library).
  const acmeOverlay = parseHostFamilyOverlay(`
    /**
     * @hostPackage acme@1.0.0
     * @installation tools
     * @marker AcmeNode
     * @tag kind:string:Kind
     * @tableRules literal, base(AstNode)
     * @undefinedInputs node
     * @hostTypeRoots AstNode
     * @hostNodeList AstList
     * @guardsEntry ./ast
     */
    export {};

    /** @hostEnum kind */
    type _Kind = lib.Kind;

    /** @familyRoot inheritance */
    interface AstNode {
      /** @omit allocates */
      readonly meta?: unknown;
    }

    /** @hostView Program */
    type ProgramView = Pick<lib.Program, "files"> & HostRequests<Pick<lib.Program, "close">>;
  `, "acme.d.ts");
  assert.deepEqual(acmeOverlay.hostPackage, { name: "acme", version: "1.0.0" });
  assert.equal(acmeOverlay.hostEnums[0]?.name, "Kind");
  assert.equal(acmeOverlay.omitted.length, 1);
  assert.equal(acmeOverlay.hostViews[0]?.members.length, 2);
  assert.equal(acmeOverlay.hostViews[0]?.members[1]?.request, true);

  const acmeAudit = parseHostFamilyAudit(JSON.stringify({
    package: { name: "acme", version: "1.0.0" },
    installation: { from: "tools", digest: "cafebabe" },
    guards: {
      entryPoint: "./ast",
      conditions: ["node", "default"],
      entryModule: "dist/index.js",
      closure: { files: { "dist/index.js": "deadbeef" }, edges: [["dist/index.js", "Kind", "dist/kind.js", "Kind", [], "import"]] },
      helpers: [["dist/index.js#isIdentKind", "function isIdentKind(k) { return k === Kind.Ident; }"]],
      guards: [{
        name: "isIdent", kind: "node", domain: "AstNode", tags: ["Ident"],
        onUndefined: "throws", module: "dist/index.js", helpers: ["dist/index.js#isIdentKind"],
        edges: [["dist/index.js", "Kind", "dist/kind.js", "Kind"]],
        text: "export function isIdent(n) { return isIdentKind(n.kind); }",
      }],
      excluded: [["isComplex", "body outside contract"]],
    },
    reviewed: {
      familyRoot: "export interface AstNode {",
      branded: {},
      omitted: { "AstNode.meta": "readonly meta?: unknown;" },
      nodeMethods: {},
      stableExcluded: {},
      auditedShapes: {},
      corrections: {},
      nodeListMembers: {},
      hostViews: { "Program.files": "readonly files: readonly string[];", "Program.close": "close(): void;" },
      statedGuards: {},
      auditedSyncMethods: {},
    },
  }), "acme.audit.json");
  const acmeFamily = combineHostFamily(acmeOverlay, acmeAudit, "acme.d.ts");
  assert.deepEqual(acmeFamily.hostPackage, { name: "acme", version: "1.0.0" });
  assert.equal(acmeFamily.family.omitted.length, 1);
  assert.equal(acmeFamily.family.guards.guards.length, 1);
  assert.equal(acmeFamily.hostViews[0]?.members[0]?.text, "readonly files: readonly string[];");
  assert.equal(acmeFamily.hostViews[0]?.members[1]?.request, true);

  assert.throws(
    () => parseHostFamilyOverlay(`/** @bogusFamily foo */\nexport {};`, "bad-family.d.ts"),
    /unknown contract tag @bogusFamily/,
  );
  assert.throws(
    () => parseHostFamilyAudit(`{"package": {}}`, "bad-audit.json"),
    /missing field/,
  );
  assert.throws(
    () => combineHostFamily(acmeOverlay, {
      ...acmeAudit,
      reviewed: { ...acmeAudit.reviewed, omitted: {} },
    }, "acme.d.ts"),
    /missing audit lockfile entry reviewed\.omitted\["AstNode\.meta"\]/,
  );
  assert.throws(
    () => combineHostFamily(acmeOverlay, {
      ...acmeAudit,
      reviewed: { ...acmeAudit.reviewed, branded: { Extra: "export type Extra = string;" } },
    }, "acme.d.ts"),
    /stale audit lockfile entry reviewed\.branded\["Extra"\]/,
  );

  // End-to-end host-library auditing workflow (`dev/host-audit.mts`) on a
  // non-TypeScript package (`pipeline/string-family-fixture`):
  //   scaffold -> edit manual overlay -> generate lockfile -> validate & diff.
  const fixtureDir = runDirectory("tscert-host-audit-e2e-");
  const pkgCopy = join(fixtureDir, "pkg");
  cpSync(resolve(import.meta.dirname, "../pipeline/string-family-fixture"), pkgCopy, { recursive: true });
  mkdirSync(join(fixtureDir, "node_modules"), { recursive: true });
  symlinkSync(pkgCopy, join(fixtureDir, "node_modules", "string-family-fixture"));

  const scaffolded = await scaffoldOverlay({
    pkg: "string-family-fixture",
    from: fixtureDir,
    entry: "./ast",
    root: "Unit",
    tag: "type:string:UnitType",
    marker: "StringFixture",
  });
  assert.ok(scaffolded.includes("@hostPackage string-family-fixture@1.0.0"));
  assert.ok(scaffolded.includes("@familyRoot inheritance"));

  const manualOverlayText = [
    `import type * as lib from "string-family-fixture/ast";`,
    `/**`,
    ` * @hostPackage string-family-fixture@1.0.0`,
    ` * @installation .`,
    ` * @marker StringFixture`,
    ` * @tag type:string:UnitType`,
    ` * @tableRules literal`,
    ` * @undefinedInputs node`,
    ` * @hostTypeRoots Unit`,
    ` * @guardsEntry ./ast`,
    ` */`,
    `export {};`,
    `/** @familyRoot inheritance */`,
    `interface Unit {`,
    `  /** @omit allocates */`,
    `  readonly notes: readonly string[];`,
    `}`,
    `/** @hostView Program */`,
    `type ProgramView = Pick<lib.Program, "files">;`,
    ``,
  ].join("\n");
  const overlayFile = join(fixtureDir, "string-family.d.ts");
  writeFileSync(overlayFile, manualOverlayText);
  const parsedOverlay = parseHostFamilyOverlay(manualOverlayText, overlayFile);
  const generatedAudit = await generateHostAudit(parsedOverlay, overlayFile);
  const roundTripped = parseHostFamilyAudit(formatHostAudit(generatedAudit), "string-family.audit.json");
  assert.deepEqual(diffHostAudit(roundTripped, generatedAudit), []);
  const combined = combineHostFamily(parsedOverlay, roundTripped, overlayFile);
  assert.equal(combined.family.root.text, "export interface Unit {");
  assert.equal(combined.family.omitted[0]?.text, "readonly notes: readonly string[];");
  assert.equal(combined.hostViews[0]?.members[0]?.text, "readonly files: readonly string[];");
  assert.ok(combined.family.guards.guards.some(g => g.name === "isName" && g.tags.includes("Name")));
  const summary = summarizeHostAudit(parsedOverlay, roundTripped);
  assert.ok(summary.includes("StringFixture (string-family-fixture@1.0.0)"));
}

process.stdout.write(`native contracts: ${discovered.size} bound contracts discovered, ${discovered.size - Object.keys(notInNode).length} checked under Node, ${Object.keys(notInNode).length} exempted; declarative .d.ts loader verified\n`);
