#!/usr/bin/env node
/**
 * Generated sections (docs/GENERATED-SECTIONS.md): text in the documents
 * that a producer computes from the code, between markers, and one path that
 * rewrites it or checks it.
 *
 *   node dev/generated-sections.mts            rewrite every section
 *   node dev/generated-sections.mts --check    write nothing; fail with the difference
 *   node dev/generated-sections.mts --page F   write the step rules' page to F
 *
 * A destination holds each section registered for it once, between
 * `<!-- generated: ID -->` and `<!-- end generated: ID -->` in Markdown, and
 * `% generated: ID` and `% end generated: ID` in LaTeX, each marker a line of
 * its own; a missing, duplicate, nested, unmatched or unregistered marker
 * fails. The text around the markers is left as it is.
 *
 * The step rules' producer is the verifier's export of
 * `ArithmeticRules.rules` (`verifier --export rules arithmetic`); one
 * renderer sets the rules of each of the paper's displays in three
 * notations: the paper's rule rows, the `math` blocks of the implementation's
 * documents, each preceded by a comment carrying the rule's declaration and
 * evidence, and a page drawn as dev/record-render.mts draws records.
 */
import { readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { CSS, rules as ruleBlocks } from "./record-render.mts";
import { FACES } from "./style-tokens.mts";
import {
  loadRuleCatalog,
  pairedCertificatesFor,
  type CatalogField,
  type CatalogInductiveRule,
  type CatalogOverloadHelper,
  type CatalogOverloadRule,
  type RuleCatalog,
} from "../tools/rule-catalog.mts";

const root: string = resolve(import.meta.dirname, "..");

/* ---- The rules' document, as the verifier exports it ---- */

export type Base = "left" | "right" | "third" | "result";
/** A fact's term: a variable's value, or its length `|x|` where `len`. */
export type Term = { var: Base; len: boolean };
export type Normalisation = "identity" | "shiftCount";
export type Coef = { lit: number; byConstant: number; byPower: number };
export type RuleFact = { terms: { term: Term; coef: Coef }[]; bound: Coef };
export type Constant = { lower: number | null; upper: number | null; normalisation: Normalisation };
export type Sort = "Num" | "SafeInt" | "String" | "Array" | "TypedArray" | "Value";
export type Role = "operand" | "index" | "written" | "argument" | "constant" | "result";
export type RuleVariable = { var: Base; role: Role; sort: Sort; kind: Normalisation | null };
export type Display = "arithmetic" | "strings" | "views" | "library";
export type Atom =
  | { kind: "elem"; coll: Term; index: Term; value: Term; converted: boolean }
  | { kind: "kept"; coll: Term; index: Term }
  | { kind: "implies"; hyp: RuleFact; concl: RuleFact };
export type Region = { kind: "st" | "vw" | "val" } | { kind: "spine" | "cells" | "fields"; of: Term } | { kind: "field"; of: Term; field: string };
export type Change = "keep" | "init" | "scalar" | "extend" | "grow" | "any";
export type Evidence = { kind: "proved"; proof: string } | { kind: "assumed"; contracts: string[] };
export type Rule = {
  name: string; declaration: string; evidence: Evidence; lemmas: string[]; op: string; display: Display;
  variables: RuleVariable[]; constant: Constant | null; premises: RuleFact[]; conclusion: RuleFact[]; atoms: Atom[];
  effect: { region: Region; change: Change }[]; allocates: boolean;
};
export type RulesDocument = { statement: string; soundness: string; rules: Rule[] };

/** A reading failure: the line and what it is not. */
function refuse(line: number, what: string): never {
  throw new Error(`the rules' document, line ${line}: ${what}`);
}

function integer(text: string, line: number): number {
  const n = Number(text);
  return /^-?\d+$/.test(text) && Number.isSafeInteger(n) ? n : refuse(line, `${text} is no safe integer`);
}

/** A coefficient: monomials `n`, `n·k`, `n·2^k`, a factor 1 written as its
 * sign, joined by ` + ` and ` - `. */
function coef(text: string, line: number): Coef {
  const c: Coef = { lit: 0, byConstant: 0, byPower: 0 };
  if (text === "0") return c;
  for (const m of text.replace(/ - /g, " + -").split(" + ")) {
    const unit = /^(-?)(?:(\d+)·)?(2\^k|k)$/.exec(m);
    if (unit !== null) {
      const n = (unit[1] === "-" ? -1 : 1) * (unit[2] === undefined ? 1 : integer(unit[2], line));
      if (unit[3] === "k") c.byConstant += n;
      else c.byPower += n;
    } else c.lit += integer(m, line);
  }
  return c;
}

function base(text: string, line: number): Base {
  return text === "left" || text === "right" || text === "third" || text === "result" ? text
    : refuse(line, `${text} is no variable`);
}

/** A term: a variable, or its length `|variable|`. */
function term(text: string, line: number): Term {
  const m = /^\|(\w+)\|$/.exec(text);
  return m !== null && m[1] !== undefined ? { var: base(m[1], line), len: true } : { var: base(text, line), len: false };
}

const TERM = "\\w+|\\|\\w+\\|";

/** A fact line, `` - `(a)·t + … ≤ b` ``. */
function fact(text: string, line: number): RuleFact {
  const m = /^- `(.*)`$/.exec(text);
  return m === null || m[1] === undefined ? refuse(line, "no fact") : factBody(m[1], line);
}

/** A fact, `(a)·t + … ≤ b`. */
function factBody(text: string, line: number): RuleFact {
  const m = /^(.*) ≤ (.*)$/.exec(text);
  if (m === null || m[1] === undefined || m[2] === undefined) return refuse(line, "no fact");
  const terms = m[1].split(/ \+ (?=\()/).map((piece) => {
    const tm = new RegExp(`^\\((.*)\\)·(${TERM})$`).exec(piece);
    if (tm === null || tm[1] === undefined || tm[2] === undefined) return refuse(line, `${piece} is no term`);
    return { term: term(tm[2], line), coef: coef(tm[1], line) };
  });
  return { terms, bound: coef(m[2], line) };
}

/** An atom line: `` - `x[i] ≐ y` ``, `` - `x[i] ≐ conv(v)` `` or `` - `kept x ≠ i` ``. */
function atom(text: string, line: number): Atom {
  const e = new RegExp(`^- \`(${TERM})\\[(${TERM})\\] ≐ (?:conv\\((${TERM})\\)|(${TERM}))\`$`).exec(text);
  if (e !== null && e[1] !== undefined && e[2] !== undefined) {
    const value = e[3] ?? e[4] ?? refuse(line, "no atom's value");
    return { kind: "elem", coll: term(e[1], line), index: term(e[2], line), value: term(value, line), converted: e[3] !== undefined };
  }
  const k = new RegExp(`^- \`kept (${TERM}) ≠ (${TERM})\`$`).exec(text);
  if (k !== null && k[1] !== undefined && k[2] !== undefined) return { kind: "kept", coll: term(k[1], line), index: term(k[2], line) };
  const i = /^- `(.*) ⇒ (.*)`$/.exec(text);
  if (i !== null && i[1] !== undefined && i[2] !== undefined) return { kind: "implies", hyp: factBody(i[1], line), concl: factBody(i[2], line) };
  return refuse(line, "no atom");
}

const CHANGES: readonly Change[] = ["keep", "init", "scalar", "extend", "grow", "any"];

/** An effect's entry, `` - `region: change` ``. */
function effect(text: string, line: number): { region: Region; change: Change } {
  const m = /^- `(.+): (\w+)`$/.exec(text);
  if (m === null || m[1] === undefined || m[2] === undefined) return refuse(line, "no effect's entry");
  const change = CHANGES.find((c) => c === m[2]) ?? refuse(line, `${m[2]} is no change`);
  const g = m[1];
  if (g === "st" || g === "vw" || g === "val") return { region: { kind: g }, change };
  const p = new RegExp(`^(${TERM})\\.(\\w+)$`).exec(g);
  if (p === null || p[1] === undefined || p[2] === undefined) return refuse(line, `${g} is no region`);
  const of = term(p[1], line);
  const kind = p[2];
  return { region: kind === "spine" || kind === "cells" || kind === "fields" ? { kind, of } : { kind: "field", of, field: kind }, change };
}

const SORTS: readonly Sort[] = ["Num", "SafeInt", "String", "Array", "TypedArray", "Value"];

/** A variable's row of a rule's table. */
function variable(text: string, line: number): RuleVariable {
  const m = /^\| `(\w+)` \| ([^|]+) \| `(\w+)` \|$/.exec(text);
  if (m === null || m[1] === undefined || m[2] === undefined || m[3] === undefined) return refuse(line, "no variable row");
  const roles: { [r: string]: [Role, Normalisation | null] } = {
    "operand": ["operand", null], "index": ["index", null], "written": ["written", null], "argument": ["argument", null],
    "result": ["result", null],
    "constant, a shift count": ["constant", "shiftCount"], "constant, read as itself": ["constant", "identity"],
  };
  const role = roles[m[2]];
  if (role === undefined) return refuse(line, `${m[2]} is no role`);
  const sort = SORTS.find((s) => s === m[3]) ?? refuse(line, `${m[3]} is no sort`);
  return { var: base(m[1], line), role: role[0], sort, kind: role[1] };
}

/** The constant's sentence. */
function constant(text: string, line: number): Constant {
  const m = /^The constant: (no lower bound|at least (-?\d+)); (no upper bound|at most (-?\d+)); (read as itself|read as a shift count, modulo 32)\.$/.exec(text);
  if (m === null) return refuse(line, "no constant's sentence");
  return { lower: m[2] === undefined ? null : integer(m[2], line), upper: m[4] === undefined ? null : integer(m[4], line),
    normalisation: m[5] === "read as itself" ? "identity" : "shiftCount" };
}

/** The evidence's sentence: `proved by `p`` or `assumed of `c`, `d``. */
function evidence(text: string, line: number): Evidence {
  const p = /^proved by `([\w.]+)`$/.exec(text);
  if (p !== null && p[1] !== undefined) return { kind: "proved", proof: p[1] };
  const a = /^assumed of (`[^`]+`(?:, `[^`]+`)*)$/.exec(text);
  if (a !== null && a[1] !== undefined) return { kind: "assumed", contracts: a[1].split(", ").map((c) => c.slice(1, -1)) };
  return refuse(line, "no evidence");
}

const DISPLAYS: readonly Display[] = ["arithmetic", "strings", "views", "library"];

/** **The rules' document from the verifier's Markdown**, line by line in the
 * form `RuleExport.rulesMarkdown` writes; any other line is refused. */
export function decodeRules(source: string): RulesDocument {
  const lines = source.split("\n");
  let at = 0;
  const peek = (): string => lines[at] ?? "";
  const next = (): string => lines[at++] ?? refuse(at, "the document ends early");
  const expect = (re: RegExp, what: string): RegExpExecArray => re.exec(next()) ?? refuse(at, `expected ${what}`);
  const blank = (): void => { if (next() !== "") refuse(at, "expected a blank line"); };
  expect(/^# Step rules$/, "the title"); blank();
  const intro = expect(/^The rules of `[\w.]+`, in the paper's order\. A proved rule is sound by `([\w.]+)`, which `([\w.]+)` proves of every proved rule; an assumed rule names the native contracts it rests on\.$/, "the soundness sentence");
  blank();
  expect(/^A fact is `Σ \(coefficient\)·term ≤ bound`, a term a variable or its length `\|variable\|`; `k` is the rule's constant as the rule reads it\.$/, "the facts' sentence");
  const rules: Rule[] = [];
  const list = <T,>(title: string, item: (text: string, line: number) => T): T[] => {
    const head = next();
    if (head === `${title}: none.`) return [];
    if (head !== `${title}:`) refuse(at, `expected ${title}`);
    blank();
    const out: T[] = [];
    while (peek().startsWith("- ")) out.push(item(next(), at));
    return out;
  };
  while (at < lines.length - 1) {
    blank();
    const name = expect(/^## (.+)$/, "a rule's heading")[1] ?? "";
    blank();
    const decl = expect(/^Operation `([^`]+)`, in the display `(\w+)`\. Stated by `([\w.]+)`, (.+)\.$/, "the rule's operation and declaration");
    const display = DISPLAYS.find((d) => d === decl[2]) ?? refuse(at, `${decl[2]} is no display`);
    const ev = evidence(decl[4] ?? "", at);
    blank();
    let lemmas: string[] = [];
    if (peek().startsWith("The Lean model proves ")) {
      const m = expect(/^The Lean model proves (`[\w.]+`(?:, `[\w.]+`)*)\.$/, "the model's lemmas");
      lemmas = (m[1] ?? "").split(", ").map((x) => x.slice(1, -1));
      blank();
    }
    expect(/^\| Variable \| Role \| Sort \|$/, "the variables' table"); expect(/^\| --- \| --- \| --- \|$/, "the table's rule");
    const variables: RuleVariable[] = [];
    while (peek().startsWith("| ")) variables.push(variable(next(), at));
    blank();
    let c: Constant | null = null;
    if (peek().startsWith("The constant:")) { c = constant(next(), at); blank(); }
    const premises = list("Premises", fact);
    blank();
    const conclusion = list("Conclusion", fact);
    blank();
    const atoms = list("Atoms", atom);
    blank();
    const effects = list("Effect", effect);
    let allocates = false;
    if (peek() === "" && lines[at + 1] === "The result is allocated.") { blank(); next(); allocates = true; }
    rules.push({ name, declaration: decl[3] ?? "", evidence: ev, lemmas, op: decl[1] ?? "", display, variables, constant: c,
      premises, conclusion, atoms, effect: effects, allocates });
  }
  if (lines[at] !== "" || at !== lines.length - 1) refuse(at + 1, "text after the last rule");
  return { statement: intro[1] ?? "", soundness: intro[2] ?? "", rules };
}

/** The verifier's export of the step rules, decoded from the single catalog spawn. */
function exportedRules(): RulesDocument {
  return decodeRules(ruleCatalog().arithmeticMarkdown);
}

/* ---- One renderer, three notations ---- */

/** How a notation sets the pieces of a rule. */
type Notation = {
  /** The name of a rule's result. */
  result: string;
  /** The name of the largest safe integer, `2^53 − 1`, and of the largest
   * array length, `2^32 − 1`, where the notation has one. */
  max: string | null;
  maxLength: string | null;
  le: string; lt: string; eq: string; and: string; minus: string; times: string;
  power: (exponent: string) => string;
  /** The second operand of a sort named by a letter: `s'`. */
  prime: (name: string) => string;
  /** An array's name. */
  array: string;
  /** The length of a variable of a sort. */
  length: (sort: Sort, name: string) => string;
  /** The element atom `x[i] ≐ y`, the value converted to the format where `converted`. */
  element: (coll: string, index: string, value: string, converted: boolean) => string;
  /** Every other index of `coll` reads what it read: `Q_{≠i}`. */
  kept: (coll: string, index: string) => string;
  /** An effect: empty, or entries `region: change`. */
  effect: (entries: { region: Region; change: Change }[], name: (t: Term) => string) => string;
  /** The normalised constant's name: a shift count `d` reads `d'`. */
  bound: (c: Constant) => string;
  /** A literal in hexadecimal, `0x10FFFF`. */
  hex: (digits: string) => string;
  /** The implication between two facts. */
  implies: string;
};

/** The operators' symbols, keyed by the calculus's operator names. */
const OPERATORS: { [op: string]: { latex: string; markdown: string; text: string } } = {
  shr: { latex: "\\gg", markdown: "\\mathbin{\\texttt{>>}}", text: ">>" },
  shl: { latex: "\\ll", markdown: "\\mathbin{\\texttt{<<}}", text: "<<" },
  ushr: { latex: "\\ggg", markdown: "\\mathbin{\\texttt{>>>}}", text: ">>>" },
  bitAnd: { latex: "\\mathbin{\\&}", markdown: "\\mathbin{\\&}", text: "&" },
  bitOr: { latex: "\\mathbin{|}", markdown: "\\mathbin{|}", text: "|" },
  xor: { latex: "\\mathbin{\\hat{}}", markdown: "\\mathbin{\\hat{}}", text: "^" },
  add: { latex: "+", markdown: "+", text: "+" },
  sub: { latex: "-", markdown: "-", text: "-" },
  mul: { latex: "\\cdot", markdown: "\\cdot", text: "*" },
};

function operator(op: string, notation: "latex" | "markdown" | "text"): string {
  const symbol = OPERATORS[op];
  if (symbol === undefined) throw new Error(`the rules' document: no symbol for the operator ${op}`);
  return symbol[notation];
}

/** A constant's letter by its kind, `d` for a shift count and `c` otherwise. */
const constantLetter = (c: Constant): string => (c.normalisation === "shiftCount" ? "d" : "c");
const boundName = (c: Constant, prime: string): string => (c.normalisation === "shiftCount" ? `d${prime}` : "c");

/** An effect's region and change in a notation's words. */
function effectEntries(entries: { region: Region; change: Change }[], name: (t: Term) => string,
    word: (w: string) => string, words: { [w: string]: string }): string[] {
  const w = (x: string): string => words[x] ?? word(x);
  return entries.map(({ region, change }) => {
    const g = "of" in region
      ? `${name(region.of)}.${region.kind === "field" ? region.field : word(region.kind)}` : w(region.kind);
    return `${g}:${w(change)}`;
  });
}

const LATEX: Notation = {
  result: "y", max: "M", maxLength: "N", le: "\\le ", lt: "<", eq: "=", and: "\\wedge ", minus: "-", times: "\\,",
  power: (e) => `2^{${e}}`, prime: (n) => `${n}'`, array: "\\mathit{xs}",
  length: (_s, n) => (/^[a-z]$/.test(n) ? `\\len ${n}` : `\\len{${n}}`),
  element: (c, i, v, conv) => `${c}[${i}]\\doteq${conv ? `\\mathit{conv}_t(${v})` : ` ${v}`}`,
  kept: (_c, i) => `Q_{\\ne ${i}}`,
  effect: (entries, name) => entries.length === 0 ? "\\emptyset"
    : `\\{${effectEntries(entries, name, (x) => `\\kw{${x}}`, { st: "\\st", vw: "\\vw", val: "\\val", keep: "\\keep", init: "\\init", extend: "\\extend", grow: "\\grow", any: "\\any" }).join(",")}\\}`,
  bound: (c) => boundName(c, "'"), hex: (h) => `\\code{0x${h}}`, implies: "\\Rightarrow ",
};
const MARKDOWN: Notation = {
  result: "r", max: "M", maxLength: null, le: "\\le ", lt: "<", eq: "=", and: ",\\ ", minus: "-", times: "\\,",
  power: (e) => `2^{${e}}`, prime: (n) => `${n}'`, array: "\\mathit{xs}",
  length: (s, n) => (s === "String" ? `\\mathrm{strLength}(${n})` : s === "TypedArray" ? `\\mathrm{view}(${n})` : `|${n}|`),
  element: (c, i, v, conv) => `${c}[${i}]\\doteq${conv ? `\\mathrm{conv}_t(${v})` : ` ${v}`}`,
  kept: (_c, i) => `Q_{\\ne ${i}}`,
  effect: (entries, name) => entries.length === 0 ? "\\emptyset"
    : `\\{${effectEntries(entries, name, (x) => `\\mathsf{${x}}`, { st: "\\mathsf{spines}", vw: "\\mathsf{views}", val: "\\mathsf{values}" }).join(",\\ ")}\\}`,
  bound: (c) => boundName(c, "'"), hex: (h) => `\\mathtt{0x${h}}`, implies: "\\Rightarrow ",
};
const TEXT: Notation = {
  result: "y", max: "M", maxLength: "N", le: " ≤ ", lt: " < ", eq: " = ", and: ", ", minus: "−", times: "·",
  power: (e) => `2^{${e}}`, prime: (n) => `${n}′`, array: "xs",
  length: (_s, n) => `|${n}|`,
  element: (c, i, v, conv) => `${c}[${i}] ≐ ${conv ? `conv_t(${v})` : v}`,
  kept: (_c, i) => `Q≠${i}`,
  effect: (entries, name) => entries.length === 0 ? "∅"
    : `{${effectEntries(entries, name, (x) => x, { st: "spines", vw: "views", val: "values" }).join(", ")}}`,
  bound: (c) => boundName(c, "′"), hex: (h) => `0x${h}`, implies: " ⇒ ",
};

/** A signed summand of a side: its magnitude's text and its sign. */
type Summand = { negative: boolean; text: string };

/** The text of a literal: the largest safe integer and the largest array
 * length by their names where the notation has them, a power of two `2^p`
 * with `p ≥ 8`, or `2^p − 1`; another from `2^16` in hexadecimal, as code
 * points are written; any other in decimal. */
function literal(n: number, notation: Notation): string {
  if (n === Number.MAX_SAFE_INTEGER && notation.max !== null) return notation.max;
  if (n === 2 ** 32 - 1 && notation.maxLength !== null) return notation.maxLength;
  for (let p = 8; p <= 53; p++) {
    if (n === 2 ** p) return notation.power(String(p));
    if (n === 2 ** p - 1) return `${notation.power(String(p))}${notation.minus}1`;
  }
  return n >= 2 ** 16 ? notation.hex(n.toString(16).toUpperCase()) : String(n);
}

/** A coefficient's summands: its literal part, its multiple of the bound
 * constant and its multiple of `2^bound`. */
function coefSummands(c: Coef, k: string, notation: Notation): Summand[] {
  const parts: Summand[] = [];
  const add = (n: number, unit: string): void => {
    if (n === 0) return;
    const magnitude = Math.abs(n);
    const body = unit === "" ? literal(magnitude, notation) : magnitude === 1 ? unit : `${magnitude}${notation.times}${unit}`;
    parts.push({ negative: n < 0, text: body });
  };
  add(c.byPower, notation.power(k));
  add(c.byConstant, k);
  add(c.lit, "");
  return parts;
}

/** A sum of summands; `0` when empty. A negated summand of several parts
 * is parenthesised. */
function sum(parts: Summand[], notation: Notation): string {
  if (parts.length === 0) return "0";
  const text = (p: Summand): string => (p.negative && /[-+−]/.test(p.text.slice(1)) ? `(${p.text})` : p.text);
  return parts.map((p, i) => (i === 0 ? (p.negative ? notation.minus : "") + text(p)
    : `${p.negative ? notation.minus : "+"}${text(p)}`)).join("");
}

/** One side of a fact: a relation's operands. */
type Inequality = { left: string; strict: boolean; right: string };

/** A term `a·t` as a summand, its sign that of its coefficient, flipped where
 * `negate`. */
function termSummand(t: { term: Term; coef: Coef }, name: (t: Term) => string, k: string,
    notation: Notation, negate: boolean): Summand {
  const c = coefSummands(t.coef, k, notation);
  const single = c.length === 1 ? c[0] : undefined;
  const magnitude = single !== undefined ? single.text : `(${sum(c, notation)})`;
  const text = magnitude === "1" ? name(t.term)
    : `${magnitude}${/(^[a-z]|[0-9)])$/.test(magnitude) || notation === TEXT ? notation.times : ""}${name(t.term)}`;
  return { negative: (single !== undefined && single.negative) !== negate, text };
}

const negated = (parts: Summand[]): Summand[] => parts.map((p) => ({ negative: !p.negative, text: p.text }));

const plain = (c: Coef): boolean => c.byConstant === 0 && c.byPower === 0;

/** A fact `Σ aᵢ·tᵢ ≤ b`, set as the paper reads it, over the integers: a
 * fact with the result's value or length at coefficient ±1 bounds that term
 * by the other terms (`y ≤ E`, `E ≤ y`), strictly at the bound `−1`
 * (`y < E`, `E < y`); a fact with no result's term, positive and negative
 * terms and a bound `−c ≤ 0` is its positive terms below its negative ones
 * (`P ≤ N` at `c = 0`, `P < N` at `c = 1`, `P + c ≤ N` otherwise); any other with no result's
 * term is its terms in order bounded
 * by `b`, read as `-b ≤ −Σ` where its first term is negative, and `Σ < B`
 * for a bound `B − 1` the notation names or writes as a power of two, `M`
 * excepted; any other fact has its positive terms bounded by its negative
 * terms and the bound. */
function inequality(f: RuleFact, name: (t: Term) => string, k: string, notation: Notation): Inequality {
  const bound = coefSummands(f.bound, k, notation);
  const unit = (c: Coef): number => (plain(c) && Math.abs(c.lit) === 1 ? c.lit : 0);
  const result = f.terms.find((t) => t.term.var === "result" && unit(t.coef) !== 0);
  if (result !== undefined) {
    const others = f.terms.filter((t) => t !== result);
    const subject = name(result.term);
    if (plain(f.bound) && f.bound.lit === -1 && others.length > 0) {
      return unit(result.coef) > 0
        ? { left: subject, strict: true, right: sum(others.map((t) => termSummand(t, name, k, notation, true)), notation) }
        : { left: sum(others.map((t) => termSummand(t, name, k, notation, false)), notation), strict: true, right: subject };
    }
    return unit(result.coef) > 0
      ? { left: subject, strict: false, right: sum([...others.map((t) => termSummand(t, name, k, notation, true)), ...bound], notation) }
      : { left: sum([...others.map((t) => termSummand(t, name, k, notation, false)), ...negated(bound)], notation), strict: false, right: subject };
  }
  const positive: Summand[] = [];
  const negative: Summand[] = [];
  for (const t of f.terms) {
    const s = termSummand(t, name, k, notation, false);
    (s.negative ? negative : positive).push({ negative: false, text: s.text });
  }
  if (!f.terms.some((t) => t.term.var === "result")) {
    if (plain(f.bound) && f.bound.lit <= 0 && positive.length > 0 && negative.length > 0) {
      const c = -f.bound.lit;
      return c === 1 ? { left: sum(positive, notation), strict: true, right: sum(negative, notation) }
        : { left: sum(c === 0 ? positive : [...positive, { negative: false, text: literal(c, notation) }], notation),
          strict: false, right: sum(negative, notation) };
    }
    const first = f.terms[0];
    const flip = first !== undefined && termSummand(first, name, k, notation, false).negative;
    const expr = sum(f.terms.map((t) => termSummand(t, name, k, notation, flip)), notation);
    if (flip) return { left: sum(negated(bound), notation), strict: false, right: expr };
    const only = bound.length === 1 ? bound[0] : undefined;
    const strict = only !== undefined && !only.negative && plain(f.bound) &&
      f.bound.lit !== Number.MAX_SAFE_INTEGER && literal(f.bound.lit + 1, notation) !== String(f.bound.lit + 1);
    return { left: expr, strict, right: strict ? literal(f.bound.lit + 1, notation) : sum(bound, notation) };
  }
  return { left: sum(positive, notation), strict: false, right: sum([...negative, ...bound], notation) };
}

/** Facts set as a conjunction: an equality where two facts bound each
 * other, and a chain `A ≤ X ≤ … ≤ B` where each fact's right side is the
 * next one's left and no other fact bounds that side from below. */
function conjunction(facts: RuleFact[], name: (t: Term) => string, k: string, notation: Notation): string[] {
  const parts = facts.map((f) => inequality(f, name, k, notation));
  const out: string[] = [];
  const below = (side: string, i: number): boolean => parts.some((p, j) => j !== i && p.right === side);
  const rel = (x: Inequality): string => (x.strict ? notation.lt : notation.le);
  for (let i = 0; i < parts.length; i++) {
    const a = parts[i];
    if (a === undefined) continue;
    const b = parts[i + 1];
    if (b !== undefined && !a.strict && !b.strict && a.left === b.right && a.right === b.left) {
      out.push(`${a.left}${notation.eq}${a.right}`);
      i++;
      continue;
    }
    let text = `${a.left}${rel(a)}${a.right}`;
    let last = a;
    for (let next = parts[i + 1]; next !== undefined && last.right === next.left && !below(last.right, i); next = parts[i + 1]) {
      text += `${rel(next)}${next.right}`;
      last = next;
      i++;
    }
    out.push(text);
  }
  return out;
}

const constantOf = (r: Rule): Constant | undefined => r.constant ?? undefined;

/** A rule's variable, as the export states it. */
function variableOf(r: Rule, x: Base): RuleVariable {
  const v = r.variables.find((w) => w.var === x);
  if (v === undefined) throw new Error(`the rules' document: rule ${r.name} states no variable ${x}`);
  return v;
}

/** The letter of a variable by its role and sort, one convention for every
 * rule: an operand of `SafeInt` is `a` as the first operand and `b` as the
 * second, an operand of `Num` is `x`, a `String` `s` and `s'`, a
 * `TypedArray` `b`, an `Array` `xs`, any value `v`, an index `i`, a written
 * value `v`, a library function's argument of `SafeInt` `a` and `b`, of
 * `Num` `n` and of `String` `u`, a constant `d` as a shift count and `c`
 * otherwise, and the result the notation's. */
function letter(v: RuleVariable, notation: Notation): string {
  switch (v.role) {
    case "result": return notation.result;
    case "constant": return v.kind === "shiftCount" ? "d" : "c";
    case "index": return "i";
    case "written": return "v";
    case "argument":
      switch (v.sort) {
        case "Num": return "n";
        case "SafeInt": return v.var === "third" ? "b" : "a";
        case "String": return "u";
        case "TypedArray": return "b";
        case "Array": return notation.array;
        case "Value": return "v";
      }
    // falls through
    case "operand":
      switch (v.sort) {
        case "Num": return "x";
        case "SafeInt": return v.var === "left" ? "a" : "b";
        case "String": return v.var === "left" ? "s" : notation.prime("s");
        case "TypedArray": return "b";
        case "Array": return notation.array;
        case "Value": return "v";
      }
  }
}

/** A notation for a rule: the result `r` in the library functions' display,
 * as a call's result is named there. */
const forRule = (r: Rule, notation: Notation): Notation => (r.display === "library" ? { ...notation, result: "r" } : notation);

/** The slot of a rule's right operand: its letter as an operand of its sort. */
function slotOf(r: Rule): string {
  const v = variableOf(r, "right");
  return v.role === "constant" ? (v.sort === "Num" ? "x" : "b") : letter(v, MARKDOWN);
}

/** The names of a rule's terms: a variable's letter, a length the
 * notation's length of the variable's sort. */
function names(r: Rule, notation: Notation): (t: Term) => string {
  return (t) => {
    const v = variableOf(r, t.var);
    const n = letter(v, notation);
    return t.len ? notation.length(v.sort, n) : n;
  };
}

/** The sorts of a rule's operands and constant, as the export states them;
 * those of one sort grouped, in the order of the variables. */
function sorts(r: Rule, sort: (s: Sort) => string, of: string, sep: string, notation: Notation): string {
  const groups: { names: string[]; sort: Sort }[] = [];
  for (const v of r.variables.filter((w) => w.role !== "result")) {
    const last = groups[groups.length - 1];
    const name = letter(v, notation);
    if (last !== undefined && last.sort === v.sort) last.names.push(name);
    else groups.push({ names: [name], sort: v.sort });
  }
  return groups.map((g) => `${g.names.join(",")}${of}${sort(g.sort)}`).join(sep);
}

/** The facts `int(v)` of a rule's variables of `SafeInt` with one of the roles. */
function ints(r: Rule, roles: Role[], name: (v: RuleVariable) => string, int: (n: string) => string): string[] {
  return r.variables.filter((v) => roles.includes(v.role) && v.sort === "SafeInt").map((v) => int(name(v)));
}

/** A rule's conclusion: its facts, then its atoms. */
function postcondition(r: Rule, name: (t: Term) => string, k: string, notation: Notation): string[] {
  return [...conjunction(r.conclusion, name, k, notation),
    ...r.atoms.map((a) => {
      switch (a.kind) {
        case "elem": return notation.element(name(a.coll), name(a.index), name(a.value), a.converted);
        case "kept": return notation.kept(name(a.coll), name(a.index));
        case "implies": {
          const [h, c] = [a.hyp, a.concl].map((f) => conjunction([f], name, k, notation).join(""));
          return `${h}${notation.implies}${c}`;
        }
      }
    })];
}

/** A library function's call or construction: the methods a call is of
 * (the rule holds of each), or none for a construction. */
function libraryOp(r: Rule): { methods: string[] } | "construct" | null {
  if (r.op === "construct") return "construct";
  const m = /^call ([\w,]+)(?: \(indexed\))?$/.exec(r.op);
  return m === null || m[1] === undefined ? null : { methods: m[1].split(",") };
}

/** A library function's call in source form, each method its own:
 * `r = s.indexOf(u)`, `s.lastIndexOf(u)`; `r = new C(n)`. */
function librarySteps(r: Rule, name: (t: Term) => string, result: string): string[] {
  const op = libraryOp(r);
  const v = (b: Base): string => name({ var: b, len: false });
  const args = r.variables.filter((w) => w.role !== "result" && (op === "construct" || w.var !== "left")).map((w) => v(w.var));
  if (op === null) throw new Error(`the rules' document: rule ${r.name}'s operation ${r.op} is no library function's`);
  if (op === "construct") return [`${result} = new C(${args.join(", ")})`];
  return op.methods.map((m, i) => `${i === 0 ? `${result} = ` : ""}${v("left")}.${m}(${args.join(", ")})`);
}

/** A step in source form, `y = s.length`, `y = b[i]`, `b[i] = v`, `y = s + s'`. */
function sourceStep(r: Rule, name: (t: Term) => string, result: string): string {
  if (r.display === "library") return librarySteps(r, name, result).join(", ");
  const l = name({ var: "left", len: false });
  const at = (): string => `${l}[${name({ var: "right", len: false })}]`;
  switch (r.op) {
    case "strLength": case "viewLength": return `${result} = ${l}.length`;
    case "strRead": case "viewRead": return `${result} = ${at()}`;
    case "viewWrite": return `${at()} = ${name({ var: "third", len: false })}`;
    default: return `${result} = ${l} ${operator(r.op, "text")} ${name({ var: "right", len: false })}`;
  }
}

/** The step of a rule in the paper: a binary operator of the arithmetic
 * display in mathematics, `y=a+b`, any other in code. */
function paperStep(r: Rule, name: (t: Term) => string): string {
  if (r.display === "library") return "\\cdot";
  if (r.display === "arithmetic") {
    const symbol = operator(r.op, "latex");
    return `y=${name({ var: "left", len: false })}${symbol}${/[A-Za-z]$/.test(symbol) ? " " : ""}${name({ var: "right", len: false })}`;
  }
  return `\\code{${sourceStep(r, name, "y").replace(/&/g, "\\&")}}`;
}

/** Whether a display's rows carry an effect column; a display without one
 * holds rules of the empty effect alone, which its text states. */
const effectColumn = (d: Display): boolean => d === "views";

function checkEffect(r: Rule): void {
  if (!effectColumn(r.display) && r.effect.length > 0) {
    throw new Error(`the rules' document: rule ${r.name} has an effect, which the display ${r.display} does not show`);
  }
}

/** The rule's triple in the paper's notation, `{P} y = x op c {Q}`. */
function paperTriple(r: Rule): string {
  const c = constantOf(r);
  const latex = forRule(r, LATEX);
  const k = c === undefined ? "" : latex.bound(c);
  const n = names(r, latex);
  const pre = conjunction(r.premises, n, k, latex);
  const post = postcondition(r, n, k, latex);
  const set = (xs: string[]): string => (xs.length === 0 ? "\\kw{true}" : xs.join(LATEX.and));
  return `\\hoare{${set(pre)}}{${paperStep(r, n)}}{${set(post)}}`;
}

/** The rules of a display, in the export's order. */
const ofDisplay = (doc: RulesDocument, d: Display): Rule[] => doc.rules.filter((r) => r.display === d);

/** The paper's rule rows of a display: one row per triple, its operands'
 * sorts, then the triple; the rule's name on its first triple's row. Where
 * the display has an effect column, the sorts take a row of their own,
 * above the triple and its effect, so that the row fits the page. A
 * library function's row is headed by its call, `r = s.charCodeAt(i)`, a
 * construction's with its class's sort, several methods one below the
 * other, where a rule's row is headed by its name; its triple's step is
 * `·`. */
export function paperRows(doc: RulesDocument, display: Display): string {
  const rules = ofDisplay(doc, display);
  const head = (r: Rule): string => {
    if (r.display !== "library") return `\\textsc{${r.name}}`;
    const calls = librarySteps(r, names(r, { ...forRule(r, LATEX), array: "xs" }), "r").map((c) => `\\code{${c}}`);
    if (libraryOp(r) === "construct") return `${calls.join("")},\\ C\\text{ a ${sortWords[variableOf(r, "result").sort]}}`;
    // Several methods stand one below the other, so that the column stays narrow.
    return calls.length === 1 ? calls.join("") : `\\begin{array}[t]{@{}l@{}}${calls.join(",\\\\ ")}\\end{array}`;
  };
  return rules.map((r, i) => {
    checkEffect(r);
    const name = i > 0 && rules[i - 1]?.name === r.name ? "" : head(r);
    const sorted = sorts(r, (s) => `\\mathit{${s}}`, ":", ",\\ ", LATEX);
    return effectColumn(display)
      ? `${name} & ${sorted} & \\\\\n & ${paperTriple(r)} & :${LATEX.effect(r.effect, names(r, LATEX))}`
      : `${name} & ${sorted} & ${paperTriple(r)}`;
  }).join("\\\\[3pt]\n") + "\n";
}

/** A sort in words, as a construction's class is named. */
const sortWords: { [s in Sort]: string } = {
  Num: "number", SafeInt: "safe integer", String: "string", Array: "array", TypedArray: "typed array", Value: "value",
};

/** A constant's side condition and normalisation, as premises. */
function constantPremises(c: Constant, notation: Notation): string[] {
  const bounds = [c.lower === null ? "" : `${literal(c.lower, notation)}${notation.le}`, constantLetter(c),
    c.upper === null ? "" : `${notation.lt}${literal(c.upper + 1, notation)}`].join("");
  const side = c.lower === null && c.upper === null ? [] : [bounds];
  return c.normalisation === "shiftCount" ? [...side, `${boundName(c, notation === TEXT ? "′" : "'")}${notation.eq}${constantLetter(c)}${notation === TEXT ? " mod " : "\\bmod "}32`] : side;
}

/** The step of a rule in the notation of the implementation's documents:
 * `r ← a op b` for a binary operator of the arithmetic display, the source
 * form otherwise. */
function markdownStep(r: Rule, name: (t: Term) => string): string {
  if (r.display === "arithmetic") {
    const symbol = operator(r.op, "markdown");
    return `r\\leftarrow ${name({ var: "left", len: false })}${symbol}${/[A-Za-z]$/.test(symbol) ? " " : ""}${slotOf(r)}`;
  }
  if (r.display === "library") {
    const calls = librarySteps(r, name, "r").map((c) => c.replace(/^r = /, "").replace(/\.(\w+)\(/, ".\\mathtt{$1}(")
      .replace(/^new /, "\\mathtt{new}\\ "));
    return `r\\leftarrow ${calls.join(",\\ ")}`;
  }
  const l = name({ var: "left", len: false });
  const at = (): string => `${l}[${name({ var: "right", len: false })}]`;
  switch (r.op) {
    case "strLength": case "viewLength": return `r\\leftarrow ${l}.\\mathtt{length}`;
    case "strRead": case "viewRead": return `r\\leftarrow ${at()}`;
    case "viewWrite": return `${at()}\\leftarrow ${name({ var: "third", len: false })}`;
    default: return `r\\leftarrow ${l}${operator(r.op, "markdown")}${name({ var: "right", len: false })}`;
  }
}

/** A rule as an inference in the notation of the implementation's
 * documents: `int(a)`, `K ⊢ b = d`, the premises, over
 * `K ⊢ r ← a op b ⊣ int(r), …`, then the name, the sorts and, where the
 * display has one, the effect. */
function markdownRule(r: Rule): string {
  checkEffect(r);
  const c = constantOf(r);
  const k = c === undefined ? "" : MARKDOWN.bound(c);
  const n = names(r, MARKDOWN);
  const indexed: Role[] = r.display === "library" ? ["operand", "index", "argument"] : ["operand", "index"];
  const above = [
    ...ints(r, indexed, (v) => (v.var === "right" ? slotOf(r) : letter(v, MARKDOWN)), (x) => `\\mathrm{int}(${x})`),
    ...(r.constant === null ? []
      : [`K\\vdash ${slotOf(r)}=${n({ var: "right", len: false })}`, ...constantPremises(r.constant, MARKDOWN)]),
    ...conjunction(r.premises, n, k, MARKDOWN).map((p) => `K\\vdash ${p}`),
  ];
  const below = [...ints(r, ["result"], (v) => letter(v, MARKDOWN), (x) => `\\mathrm{int}(${x})`), ...postcondition(r, n, k, MARKDOWN)];
  const sorted = sorts(r, (s) => `\\mathit{${s}}`, ":", ",\\ ", MARKDOWN);
  const effect = effectColumn(r.display) ? `\\quad :${MARKDOWN.effect(r.effect, n)}` : "";
  return `\\frac{${above.join("\\quad ")}}\n     {K\\vdash ${markdownStep(r, n)}${below.length === 0 ? "" : `\\dashv ${below.join(",\\ ")}`}}\n     \\ \\textsf{${r.name}}\\quad ${sorted}${effect}`;
}

/** The evidence in words: `proved by p`, `assumed of c, d`, with the
 * model's lemmas where the entry names any. */
const evidenceWords = (r: Rule): string => (r.evidence.kind === "proved" ? `proved by ${r.evidence.proof}`
  : `assumed of ${r.evidence.contracts.join(", ")}`) + (r.lemmas.length === 0 ? "" : `; the Lean model proves ${r.lemmas.join(", ")}`);

/** A display's rules in the implementation's documents: each a comment
 * naming the rule's declaration and evidence, then its `math` block. */
export function markdownRules(doc: RulesDocument, display: Display): string {
  return ofDisplay(doc, display).map((r) => `<!-- ${r.declaration}, ${evidenceWords(r)} -->\n\n\`\`\`math\n${markdownRule(r)}\n\`\`\`\n`).join("\n");
}

/** A rule in the record notation dev/record-render.mts draws: premises,
 * a bar with the rule's name, the conclusion. */
function textRule(r: Rule): string[] {
  const c = constantOf(r);
  const text = forRule(r, TEXT);
  const k = c === undefined ? "" : text.bound(c);
  const n = names(r, text);
  const above = [
    sorts(r, (s) => s, " : ", ", ", text),
    ...ints(r, ["operand", "index", "argument"], (v) => letter(v, text), (x) => `int(${x})`),
    ...(r.constant === null ? [] : constantPremises(r.constant, TEXT)),
    ...conjunction(r.premises, n, k, TEXT),
  ];
  const below = [...ints(r, ["result"], (v) => letter(v, text), (x) => `int(${x})`), ...postcondition(r, n, k, text)];
  const step = `\`${sourceStep(r, n, text.result)}\``;
  const effect = effectColumn(r.display) ? `   : ${TEXT.effect(r.effect, n)}` : "";
  return [above.length === 0 ? "true" : above.join("   "), `──────── (${r.name})`,
    `${step}${below.length === 0 ? "" : ` ⊣ ${below.join(", ")}`}${effect}`];
}

const esc = (s: string): string => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

/** The rules' page: each rule drawn as a record's rule, with its declaration and evidence. */
export function rulesPage(doc: RulesDocument): string {
  const cards = doc.rules.map((r) => {
    const ev = r.evidence.kind === "proved" ? `<dt>Proof</dt><dd><code>${esc(r.evidence.proof)}</code></dd>`
      : `<dt>Assumed of</dt><dd>${r.evidence.contracts.map((c) => `<code>${esc(c)}</code>`).join(", ")}</dd>` +
        (r.lemmas.length === 0 ? "" : `<dt>Model</dt><dd>${r.lemmas.map((m) => `<code>${esc(m)}</code>`).join(", ")}</dd>`);
    return `<section class="card"><h3>${esc(r.name)}</h3>${ruleBlocks(textRule(r))}
<dl class="facts"><dt>Rule</dt><dd><code>${esc(r.declaration)}</code></dd>${ev}</dl></section>`;
  });
  return `<!doctype html>
<html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Step Rules</title>
${Object.values(FACES).map((f) => `<link rel="stylesheet" href="${f.href}">`).join("")}
<style>${CSS}</style></head><body><main><header><h1>Step Rules</h1>
<p class="lede">The rules of <code>ArithmeticRules.rules</code>: a proved rule sound by <code>${esc(doc.soundness)}</code> (the statement <code>${esc(doc.statement)}</code>), an assumed rule with the native contracts it rests on.</p></header>
${cards.join("\n")}
</main></body></html>
`;
}

/* ---- The registry and the markers ---- */

export type Format = "markdown" | "latex";
export type Section = { id: string; destination: string; format: Format; produce: () => string };

/** Each producer's document, computed once per run. */
let rulesDocument: RulesDocument | undefined;
function arithmeticRules(): RulesDocument {
  rulesDocument ??= exportedRules();
  return rulesDocument;
}

let cachedCatalog: RuleCatalog | undefined;
function ruleCatalog(): RuleCatalog {
  cachedCatalog ??= loadRuleCatalog(join(root, "lean/.lake/build/bin/verifier"));
  return cachedCatalog;
}

function formatFieldsInline(fields: readonly CatalogField[]): string {
  if (fields.length === 0) return "none";
  return fields.map((f) => `\`${f.name}: ${f.type}\``).join(", ");
}

function escapeTableCell(s: string): string {
  return s.replace(/\|/g, "\\|");
}

function rulesOverviewMarkdown(cat: RuleCatalog): string {
  const rows: readonly [string, number, string, string, string][] = [
    ["[Expression typing](#expression-typing-rules)", cat.typing.length, "`Verification.ProgramTyping.HasTyWith`", "`HasTyUsing.sound`", "`--rules typing`"],
    ["[Derivation certificates](#derivation-certificate-rules)", cat.evidence.length, "`Verification.ProgramCertificates.Rule`", "`checkTreeUsing_sound`", "`--rules evidence`"],
    ["[Arrow subtyping](#arrow-subtyping-rules)", cat.arrow.length, "`Verification.PositiveRules.CallArrow`", "`checkArrowWith_sound`", "`--rules arrow`"],
    ["[Arrow certificates](#arrow-subtyping-rules)", cat.arrowCert.length, "`Verification.PositiveCertificates.ArrowCert`", "`checkArrowWith_sound`", "`--rules arrowcert`"],
    ["[Heap step evidence](#heap-step-evidence-rules)", cat.step.length, "`Verification.HeapExpressionRules.StepEvidence`", "`Checker.sound`", "`--rules step`"],
    ["[Arithmetic, string, view & library steps](#step-rules-arithmetic-strings-views-library)", cat.arithmetic.length, "`Verification.ArithmeticRules.rules`", "`rules_sound` / audited native contracts", "`--rules arithmetic`"],
    ["[Overload selection & binder inference](#overload-selection-and-binder-inference)", cat.overload.length, "`Synthesis.*` / `SourceElaboration.{ArityBucket,SignaturePreference}`", "Untrusted proposal / lowering selection (checked by `SinglePass`)", "`--rules overload`"],
  ];
  const total = rows.reduce((n, r) => n + r[1], 0);
  const out = [
    "| Family | Count | Lean declaration | Soundness / trust | CLI filter |",
    "| --- | ---: | --- | --- | --- |",
    ...rows.map(([fam, n, decl, sound, cli]) => `| ${fam} | ${n} | ${decl} | ${sound} | ${cli} |`),
    `| **Total** | **${total}** | | | \`--rules\` / \`--rule <name>\` |`,
  ];
  return out.join("\n");
}

function inductiveMathRulesMarkdown(
  cat: RuleCatalog,
  rules: readonly CatalogInductiveRule[],
): string {
  const sections: string[] = [];
  for (const r of rules) {
    const lines: string[] = [`### \`${r.name}\``, ""];
    if (r.doc !== "") {
      lines.push(r.doc, "");
    }
    lines.push("```math", renderRuleMathBlock(r), "```", "");
    const certs = pairedCertificatesFor(cat, r);
    const certNote =
      certs.length === 0
        ? ""
        : " Certificate: " +
          certs
            .map(({ cert, note }) => {
              const fields = formatFieldsInline(cert.fields);
              const extra = note !== undefined && note !== "" ? `, ${note}` : "";
              return `\`${cert.declaration}\` (fields: ${fields}${extra})`;
            })
            .join("; ") +
          ".";
    lines.push(`Declared by \`${r.declaration}\`; proved by \`${r.soundness}\`.${certNote}`);
    sections.push(lines.join("\n"));
  }
  return sections.join("\n\n");
}

function evidenceTableMarkdown(cat: RuleCatalog): string {
  const typingNames = new Set(cat.typing.map((t) => t.name));
  const linksByEv = new Map<string, typeof cat.certLinks>();
  for (const l of cat.certLinks) {
    const list = linksByEv.get(l.evidence) ?? [];
    list.push(l);
    linksByEv.set(l.evidence, list);
  }
  const lines = [
    "| Certificate (`Rule`) | Fields | Typing rule / justification |",
    "| --- | --- | --- |",
  ];
  for (const e of cat.evidence) {
    const fields = e.fields.length === 0 ? "—" : escapeTableCell(e.fields.map((f) => `\`${f.name}: ${f.type}\``).join(", "));
    const targets: string[] = [];
    if (typingNames.has(e.name)) {
      targets.push(`[\`${e.name}\`](#${e.name.toLowerCase()})`);
    }
    for (const l of linksByEv.get(e.name) ?? []) {
      if (l.typing !== undefined) {
        targets.push(`[\`${l.typing}\`](#${l.typing.toLowerCase()}) (${l.note})`);
      } else if (l.derived !== undefined) {
        targets.push(`\`${l.derived}\` (${l.note})`);
      }
    }
    const target = targets.length > 0 ? targets.join("; ") : `\`${e.soundness}\``;
    lines.push(`| \`${e.name}\` | ${fields} | ${target} |`);
  }
  return lines.join("\n");
}

function stepEvidenceRulesMarkdown(cat: RuleCatalog): string {
  const sections: string[] = [];
  for (const r of cat.step) {
    const lines: string[] = [`### \`${r.name}\``, ""];
    if (r.doc !== "") {
      lines.push(r.doc, "");
    }
    lines.push(`- **Declaration:** \`${r.declaration}\``);
    lines.push(`- **Fields:** ${formatFieldsInline(r.fields)}`);
    lines.push(`- **Soundness:** \`${r.soundness}\``);
    sections.push(lines.join("\n"));
  }
  return sections.join("\n\n");
}

function allArithmeticRulesMarkdown(doc: RulesDocument): string {
  const displays: readonly [Display, string][] = [
    ["arithmetic", "Arithmetic"],
    ["strings", "Strings"],
    ["views", "Typed-array views"],
    ["library", "Library functions"],
  ];
  return displays.map(([d, title]) => `### ${title}\n\n${markdownRules(doc, d)}`).join("\n\n");
}

function shortLeanDecl(full: string): string {
  const parts = full.split(".");
  if (parts.length <= 2) return full;
  return parts.slice(-2).join(".");
}

function groupOverloadRules(cat: RuleCatalog): {
  group: string;
  groupTitle: string;
  inductive: string;
  orderDef: string;
  dispatcher: string;
  trust: string;
  items: CatalogOverloadRule[];
  helpers: CatalogOverloadHelper[];
}[] {
  const out: {
    group: string;
    groupTitle: string;
    inductive: string;
    orderDef: string;
    dispatcher: string;
    trust: string;
    items: CatalogOverloadRule[];
    helpers: CatalogOverloadHelper[];
  }[] = [];
  const byGroup = new Map<string, (typeof out)[number]>();
  for (const r of cat.overload) {
    let entry = byGroup.get(r.group);
    if (entry === undefined) {
      entry = {
        group: r.group,
        groupTitle: r.groupTitle,
        inductive: r.inductive,
        orderDef: r.orderDef,
        dispatcher: r.dispatcher,
        trust: r.trust,
        items: [],
        helpers: [],
      };
      byGroup.set(r.group, entry);
      out.push(entry);
    }
    entry.items.push(r);
  }
  for (const entry of out) {
    const uniqueDisps = new Set(entry.items.map((r) => r.dispatcher).filter((d) => d !== ""));
    entry.dispatcher = uniqueDisps.size === 1 && entry.items.every((r) => r.dispatcher !== "") ? [...uniqueDisps][0] ?? "" : "";
  }
  for (const h of cat.overloadHelpers) {
    const entry = byGroup.get(h.group);
    if (entry !== undefined) entry.helpers.push(h);
  }
  return out;
}

function overloadRulesMarkdown(cat: RuleCatalog): string {
  const groups = groupOverloadRules(cat);
  const blocks: string[] = [];
  for (const g of groups) {
    const hasFormalRules = g.items.some((r) => r.conclusion !== "");
    const dispNote = g.dispatcher !== "" ? ` via \`${g.dispatcher}\`` : "";
    const lines: string[] = [
      `### ${g.groupTitle}`,
      "",
      `Executed in \`${g.orderDef}\` order over \`${g.inductive}\`${dispNote} — **${g.trust}**.`,
      "",
    ];
    if (hasFormalRules) {
      for (const r of g.items) {
        lines.push(`#### #${r.rank} \`${r.name}\``, "");
        if (r.doc !== "") lines.push(r.doc, "");
        lines.push("```math", renderOverloadRuleMathBlock(r, 88), "```", "");
        const impls = r.implementations.map((i) => `\`${shortLeanDecl(i)}\``).join(", ");
        lines.push(`Declared by \`${r.declaration}\`; implemented by ${impls}.`, "");
      }
    } else {
      lines.push(
        "| # | Stage / Rule | Behavior | Implementation |",
        "| ---: | --- | --- | --- |",
      );
      for (const r of g.items) {
        const desc = escapeTableCell(r.doc.replace(/\s+/g, " ").trim());
        const impls = escapeTableCell(r.implementations.map((i) => `\`${shortLeanDecl(i)}\``).join(", "));
        lines.push(`| ${r.rank} | \`${r.name}\` | ${desc} | ${impls} |`);
      }
      lines.push("");
    }
    if (g.helpers.length > 0) {
      lines.push("**Defining equations & constants** (extracted from Lean):", "");
      for (const h of g.helpers) {
        if (h.doc !== "") lines.push(`- \`${h.name}\` (\`${shortLeanDecl(h.declaration)}\`): ${h.doc.replace(/\s+/g, " ").trim()}`);
        else lines.push(`- \`${h.name}\` (\`${shortLeanDecl(h.declaration)}\`)`);
        lines.push("", "```math", renderHelperMathBlock(h, 84), "```", "");
      }
    }
    blocks.push(lines.join("\n").trimEnd());
  }
  return blocks.join("\n\n");
}

function protocolRuleListMarkdown(cat: RuleCatalog): string {
  const names = cat.evidence.map((e) => `\`${e.name}\``);
  if (names.length === 0) throw new Error("rule catalog has no ProgramCertificates.Rule constructors");
  const last = names[names.length - 1] ?? "";
  const listed = names.length === 1 ? last : `${names.slice(0, -1).join(", ")} or ${last}`;
  return `A derivation node names the\n[typing rule](RULES.md#expression-typing-rules) it applies:\n${listed}.`;
}

/** The generated sections, each with its destination, format and producer. */
export const registry: readonly Section[] = [
  { id: "paper-arithmetic-rules", destination: "docs/drafts/tolerant-frames-note/note.tex", format: "latex",
    produce: (): string => paperRows(arithmeticRules(), "arithmetic") },
  { id: "paper-string-rules", destination: "docs/drafts/tolerant-frames-note/note.tex", format: "latex",
    produce: (): string => paperRows(arithmeticRules(), "strings") },
  { id: "paper-view-rules", destination: "docs/drafts/tolerant-frames-note/note.tex", format: "latex",
    produce: (): string => paperRows(arithmeticRules(), "views") },
  { id: "paper-library-rules", destination: "docs/drafts/tolerant-frames-note/note.tex", format: "latex",
    produce: (): string => paperRows(arithmeticRules(), "library") },
  { id: "arithmetic-rules", destination: "docs/ARITHMETIC.md", format: "markdown",
    produce: (): string => markdownRules(arithmeticRules(), "arithmetic") },
  { id: "string-rules", destination: "docs/ARITHMETIC.md", format: "markdown",
    produce: (): string => markdownRules(arithmeticRules(), "strings") },
  { id: "view-rules", destination: "docs/SOURCE-CONTRACTS.md", format: "markdown",
    produce: (): string => markdownRules(arithmeticRules(), "views") },
  { id: "library-rules", destination: "docs/SOURCE-CONTRACTS.md", format: "markdown",
    produce: (): string => markdownRules(arithmeticRules(), "library") },
  { id: "protocol-rule-list", destination: "docs/REQUEST-PROTOCOL.md", format: "markdown",
    produce: (): string => protocolRuleListMarkdown(ruleCatalog()) },
  { id: "rules-overview", destination: "docs/RULES.md", format: "markdown",
    produce: (): string => rulesOverviewMarkdown(ruleCatalog()) },
  { id: "typing-rules", destination: "docs/RULES.md", format: "markdown",
    produce: (): string => inductiveMathRulesMarkdown(ruleCatalog(), ruleCatalog().typing) },
  { id: "evidence-rules", destination: "docs/RULES.md", format: "markdown",
    produce: (): string => evidenceTableMarkdown(ruleCatalog()) },
  { id: "arrow-rules", destination: "docs/RULES.md", format: "markdown",
    produce: (): string => inductiveMathRulesMarkdown(ruleCatalog(), ruleCatalog().arrow) },
  { id: "step-evidence-rules", destination: "docs/RULES.md", format: "markdown",
    produce: (): string => stepEvidenceRulesMarkdown(ruleCatalog()) },
  { id: "arithmetic-rules-all", destination: "docs/RULES.md", format: "markdown",
    produce: (): string => allArithmeticRulesMarkdown(arithmeticRules()) },
  { id: "overload-rules", destination: "docs/RULES.md", format: "markdown",
    produce: (): string => overloadRulesMarkdown(ruleCatalog()) },
  { id: "front-overload-selection", destination: "docs/SINGLE-PASS-FRONT.md", format: "markdown",
    produce: (): string => overloadRulesMarkdown(ruleCatalog()) },
];

/** A marker line of a format: its kind and its section's identity. */
function marker(line: string, format: Format): { end: boolean; id: string } | null {
  const m = format === "latex" ? /^% (end )?generated: (\S+)$/.exec(line.trim())
    : /^<!-- (end )?generated: (\S+) -->$/.exec(line.trim());
  return m === null || m[2] === undefined ? null : { end: m[1] !== undefined, id: m[2] };
}

/** The spans of a destination's sections: each section's first and last
 * line inside its markers, by identity. */
export function spans(source: string, format: Format, file: string): Map<string, { start: number; end: number }> {
  const lines = source.split("\n");
  const found = new Map<string, { start: number; end: number }>();
  let open: { id: string; line: number } | null = null;
  lines.forEach((line, i) => {
    const m = marker(line, format);
    if (m === null) return;
    if (!m.end) {
      if (open !== null) throw new Error(`${file}:${i + 1}: section ${m.id} begins inside section ${open.id}`);
      if (found.has(m.id)) throw new Error(`${file}:${i + 1}: section ${m.id} appears twice`);
      open = { id: m.id, line: i };
    } else {
      if (open === null || open.id !== m.id) throw new Error(`${file}:${i + 1}: the end of section ${m.id} closes no such section`);
      found.set(m.id, { start: open.line + 1, end: i });
      open = null;
    }
  });
  if (open !== null) {
    const unclosed: { id: string; line: number } = open;
    throw new Error(`${file}:${unclosed.line + 1}: section ${unclosed.id} is not closed`);
  }
  return found;
}

/** A destination with its sections' text replaced by what their producers give. */
export function rewrite(source: string, format: Format, file: string, sections: readonly Section[]): string {
  const found = spans(source, format, file);
  for (const [id, span] of found) {
    if (!sections.some((s) => s.id === id)) throw new Error(`${file}:${span.start}: section ${id} is registered for no producer here`);
  }
  let lines = source.split("\n");
  for (const s of sections) {
    const span = spans(lines.join("\n"), format, file).get(s.id);
    if (span === undefined) throw new Error(`${file}: section ${s.id} has no markers`);
    const produced = s.produce().replace(/\n$/, "").split("\n");
    lines = [...lines.slice(0, span.start), ...produced, ...lines.slice(span.end)];
  }
  return lines.join("\n");
}

/** The first lines where two texts differ, as a short difference. */
function difference(file: string, was: string, now: string): string {
  const a = was.split("\n");
  const b = now.split("\n");
  let i = 0;
  while (i < a.length && i < b.length && a[i] === b[i]) i++;
  const shown = (xs: string[], sign: string): string[] => xs.slice(i, i + 6).map((l) => `${sign} ${l}`);
  return [`${file}:${i + 1}: the generated text differs`, ...shown(a, "-"), ...shown(b, "+")].join("\n");
}

/** Rewrite or check every destination: the differences found. */
export function run(check: boolean): string[] {
  const destinations = [...new Set(registry.map((s) => s.destination))];
  const differences: string[] = [];
  for (const destination of destinations) {
    const sections = registry.filter((s) => s.destination === destination);
    const formats = [...new Set(sections.map((s) => s.format))];
    const format = formats[0];
    if (format === undefined || formats.length > 1) {
      throw new Error(`${destination}: its sections are registered in the formats ${formats.join(", ")}; a destination has one format`);
    }
    const path = join(root, destination);
    const source = readFileSync(path, "utf8");
    const now = rewrite(source, format, destination, sections);
    if (now === source) continue;
    if (check) differences.push(difference(destination, source, now));
    else writeFileSync(path, now);
  }
  return differences;
}

/* ---- Unified Unicode-to-LaTeX / KaTeX math and standalone PDF export ---- */

/** Single Unicode-to-LaTeX symbol map shared by KaTeX math blocks (`docs/RULES.md`),
 * pdflatex math blocks, and LaTeX prose/code escaping. */
const MATH_UNICODE: Readonly<Record<string, { tex: string; atom?: boolean }>> = {
  "Γ": { tex: "\\Gamma", atom: true },
  "Δ": { tex: "\\Delta", atom: true },
  "ι": { tex: "\\iota", atom: true },
  "η": { tex: "\\eta", atom: true },
  "α": { tex: "\\alpha", atom: true },
  "β": { tex: "\\beta", atom: true },
  "σ": { tex: "\\sigma", atom: true },
  "τ": { tex: "\\tau", atom: true },
  "ρ": { tex: "\\rho", atom: true },
  "λ": { tex: "\\lambda", atom: true },
  "′": { tex: "'", atom: true },
  "−": { tex: "-" },
  "⊆": { tex: "\\subseteq" },
  "⊑": { tex: "\\sqsubseteq" },
  "⊥": { tex: "\\bot", atom: true },
  "⊤": { tex: "\\top", atom: true },
  "⊢": { tex: "\\vdash" },
  "⊣": { tex: "\\dashv" },
  "≡": { tex: "\\equiv" },
  "∀": { tex: "\\forall" },
  "∃": { tex: "\\exists" },
  "∈": { tex: "\\in" },
  "∉": { tex: "\\notin" },
  "→": { tex: "\\to" },
  "⇒": { tex: "\\Rightarrow" },
  "↦": { tex: "\\mapsto" },
  "∨": { tex: "\\lor" },
  "∧": { tex: "\\land" },
  "≠": { tex: "\\ne" },
  "≤": { tex: "\\le" },
  "≥": { tex: "\\ge" },
  "×": { tex: "\\times" },
  "⟨": { tex: "\\langle", atom: true },
  "⟩": { tex: "\\rangle", atom: true },
  "⟦": { tex: "[\\![", atom: true },
  "⟧": { tex: "]\\!]", atom: true },
  "·": { tex: "\\cdot" },
  "∅": { tex: "\\varnothing", atom: true },
  "≐": { tex: "\\doteq" },
  "…": { tex: "\\ldots", atom: true },
  "¬": { tex: "\\neg" },
  "≜": { tex: "\\triangleq" },
  "⇓": { tex: "\\Downarrow" },
  "⇝": { tex: "\\leadsto" },
  "▹": { tex: "\\triangleright" },
  "⊓": { tex: "\\sqcap" },
  "⊔": { tex: "\\sqcup" },
  "|": { tex: "\\mid" },
  "₀": { tex: "{}_0", atom: true },
  "₁": { tex: "{}_1", atom: true },
  "₂": { tex: "{}_2", atom: true },
  "₃": { tex: "{}_3", atom: true },
  "₄": { tex: "{}_4", atom: true },
  "₅": { tex: "{}_5", atom: true },
  "₆": { tex: "{}_6", atom: true },
  "₇": { tex: "{}_7", atom: true },
  "₈": { tex: "{}_8", atom: true },
  "₉": { tex: "{}_9", atom: true },
};

const TEXT_UNICODE: Readonly<Record<string, string>> = {
  "—": "---",
  "–": "--",
};

function escapeKatexText(word: string): string {
  return word.replace(/([_{}%#&$])/g, "\\$1");
}

/** Parse a subscript at `pos` (`_{balanced}` or `_X` for a single alphanumeric
 * subscript char not continuing an identifier), returning its LaTeX suffix and
 * end offset. */
function readSubscript(readable: string, pos: number): { tex: string; next: number } | null {
  if (readable[pos] !== "_") return null;
  const nextCh = readable[pos + 1] ?? "";
  if (nextCh === "{") {
    let depth = 0;
    let k = pos + 1;
    while (k < readable.length) {
      if (readable[k] === "{") depth++;
      else if (readable[k] === "}") {
        depth--;
        if (depth === 0) break;
      }
      k++;
    }
    if (depth === 0 && k < readable.length) {
      const inner = readable.slice(pos + 2, k);
      return { tex: `_{${leanPropToKatex(inner)}}`, next: k + 1 };
    }
    return null;
  }
  if (/^[A-Za-z0-9]$/.test(nextCh) && !/[A-Za-z0-9_']/.test(readable[pos + 2] ?? "")) {
    return { tex: `_${nextCh}`, next: pos + 2 };
  }
  return null;
}

/** Convert a structurally formatted calculus proposition into strict KaTeX- and
 * pdflatex-valid math mode LaTeX. */
export function leanPropToKatex(readable: string): string {
  const tokens: { text: string; kind: "atom" | "op" | "space" }[] = [];
  let i = 0;
  while (i < readable.length) {
    if (readable[i] === "≡" || readable[i] === "⊢") {
      const baseTex = readable[i] === "≡" ? "\\equiv" : "\\vdash";
      const sub = readSubscript(readable, i + 1);
      if (sub !== null) {
        tokens.push({ text: `${baseTex}${sub.tex}`, kind: "op" });
        i = sub.next;
      } else {
        tokens.push({ text: baseTex, kind: "op" });
        i++;
      }
      continue;
    }
    if (readable.startsWith("<:", i)) {
      const sub = readSubscript(readable, i + 2);
      if (sub !== null) {
        tokens.push({ text: `\\mathrel{<:${sub.tex}}`, kind: "op" });
        i = sub.next;
      } else {
        tokens.push({ text: "\\mathrel{<:}", kind: "op" });
        i += 2;
      }
      continue;
    }
    if (readable.startsWith("<|>", i)) {
      tokens.push({ text: "\\mathbin{<\\!\\mid\\!>}", kind: "op" });
      i += 3;
      continue;
    }
    if (readable.startsWith("++", i)) {
      tokens.push({ text: "\\mathbin{+\\!+}", kind: "op" });
      i += 2;
      continue;
    }
    if (readable.startsWith(":=", i)) {
      tokens.push({ text: "\\mathrel{:=}", kind: "op" });
      i += 2;
      continue;
    }
    if (readable.startsWith("::", i)) {
      tokens.push({ text: "\\mathbin{::}", kind: "op" });
      i += 2;
      continue;
    }
    if (readable.startsWith("=>", i)) {
      tokens.push({ text: "\\Rightarrow", kind: "op" });
      i += 2;
      continue;
    }
    if (readable.startsWith("...", i)) {
      tokens.push({ text: "\\ldots", kind: "atom" });
      i += 3;
      continue;
    }
    if (readable[i] === "\"") {
      let j = i + 1;
      while (j < readable.length && readable[j] !== "\"") {
        if (readable[j] === "\\") j++;
        j++;
      }
      if (j < readable.length && readable[j] === "\"") {
        const inner = readable.slice(i + 1, j);
        const escaped = inner.replace(/[\\_{}%#&$]/g, (c) => (c === "\\" ? "\\textbackslash{}" : `\\${c}`));
        tokens.push({ text: `\\mathtt{"${escaped}"}`, kind: "atom" });
        i = j + 1;
        continue;
      }
    }
    const ch = readable[i] ?? "";
    const sym = MATH_UNICODE[ch];
    if (sym !== undefined) {
      tokens.push({ text: sym.tex, kind: sym.atom === true ? "atom" : "op" });
      i++;
      continue;
    }
    if (ch === " ") {
      while (i < readable.length && readable[i] === " ") i++;
      tokens.push({ text: " ", kind: "space" });
      continue;
    }
    if (ch === "{" || ch === "}") {
      tokens.push({ text: `\\${ch}`, kind: "atom" });
      i++;
      continue;
    }
    if (/[()\[\],.:;=<>+\-*?!'"]/.test(ch)) {
      const isOp = ch === "=" || ch === "<" || ch === ">" || ch === "+" || ch === "-" || ch === ":";
      tokens.push({ text: ch === ":" ? "\\mathrel{:}" : ch, kind: isOp ? "op" : "atom" });
      i++;
      continue;
    }
    if (/[A-Za-z_]/.test(ch)) {
      let j = i;
      while (j < readable.length && /[A-Za-z0-9_']/.test(readable[j] ?? "")) j++;
      const word = readable.slice(i, j);
      i = j;
      // Compound subscript `Ident_{...}` (e.g. `CodeOffers_{reassign(G, ...)}`)
      if (word.length > 1 && word.endsWith("_")) {
        const sub = readSubscript(readable, i - 1);
        if (sub !== null) {
          i = sub.next;
          const base = word.slice(0, -1);
          tokens.push({ text: `\\mathrm{${escapeKatexText(base)}}${sub.tex}`, kind: "atom" });
          continue;
        }
      }
      // Single-letter index subscript on an identifier (`Answers_G`, `Pred_H`, `Call_R`)
      const singleSub = /^([A-Za-z][A-Za-z0-9_']*)_([A-Z])$/.exec(word);
      if (word === "_") {
        tokens.push({ text: "\\_", kind: "atom" });
      } else if (singleSub !== null && singleSub[1] !== undefined && singleSub[2] !== undefined) {
        tokens.push({ text: `\\mathrm{${escapeKatexText(singleSub[1])}}_${singleSub[2]}`, kind: "atom" });
      } else if (word.length === 1 || /^[A-Za-z][0-9']+$/.test(word)) {
        tokens.push({ text: word, kind: "atom" });
      } else {
        tokens.push({ text: `\\mathrm{${escapeKatexText(word)}}`, kind: "atom" });
      }
      continue;
    }
    if (/[0-9]/.test(ch)) {
      let j = i;
      while (j < readable.length && /[0-9]/.test(readable[j] ?? "")) j++;
      tokens.push({ text: readable.slice(i, j), kind: "atom" });
      i = j;
      continue;
    }
    tokens.push({ text: escapeKatexText(ch), kind: "atom" });
    i++;
  }

  const keywordAtoms = new Set([
    "\\mathrm{if}",
    "\\mathrm{then}",
    "\\mathrm{else}",
    "\\mathrm{let}",
    "\\mathrm{in}",
    "\\mathrm{match}",
    "\\mathrm{with}",
    "\\mathrm{fun}",
  ]);
  let out = "";
  for (let k = 0; k < tokens.length; k++) {
    const cur = tokens[k];
    if (cur === undefined) continue;
    if (cur.kind === "space") {
      const prev = tokens[k - 1];
      const next = tokens[k + 1];
      const needsExplicitSpace =
        prev !== undefined &&
        next !== undefined &&
        ((prev.kind === "atom" && (next.kind === "atom" || next.text === "\\forall" || next.text === "\\exists")) ||
          keywordAtoms.has(prev.text));
      out += needsExplicitSpace ? "\\ " : " ";
    } else {
      if (/\\[A-Za-z]+$/.test(out) && /^[A-Za-z]/.test(cur.text)) {
        out += " ";
      }
      out += cur.text;
    }
  }
  return out.trim();
}

/** Pack premise rows cleanly: pair typing judgments with an immediately
 * following representation/answer premise, then binary-search the tightest
 * row width keeping the minimal row count (even when one wide premise exceeds
 * `maxRowChars`, still balancing the shorter rows). */
function packBalancedRows(readablePrems: readonly string[], katexPrems: readonly string[], maxRowChars: number): string[] {
  if (katexPrems.length === 0) return [];
  const units: { katex: string; len: number }[] = [];
  for (let i = 0; i < katexPrems.length; i++) {
    const curR = readablePrems[i] ?? "";
    const curK = katexPrems[i] ?? "";
    const nextR = readablePrems[i + 1];
    const nextK = katexPrems[i + 1];
    if (
      nextR !== undefined &&
      nextK !== undefined &&
      curR.includes("⊢") &&
      (nextR.includes("≡_G") || nextR.startsWith("Answers_G(")) &&
      curR.length + 4 + nextR.length <= maxRowChars
    ) {
      units.push({ katex: `${curK} \\quad ${nextK}`, len: curR.length + 4 + nextR.length });
      i++;
    } else {
      units.push({ katex: curK, len: curR.length });
    }
  }

  const packWith = (limit: number): string[] => {
    const out: string[] = [];
    let items: string[] = [];
    let len = 0;
    for (const u of units) {
      if (items.length > 0 && len + 4 + u.len > limit) {
        out.push(items.join(" \\qquad "));
        items = [u.katex];
        len = u.len;
      } else {
        items.push(u.katex);
        len = items.length === 1 ? u.len : len + 4 + u.len;
      }
    }
    if (items.length > 0) out.push(items.join(" \\qquad "));
    return out;
  };

  const greedy = packWith(maxRowChars);
  const minRows = greedy.length;
  const fittingLens = units.map((u) => u.len).filter((l) => l <= maxRowChars);
  let lo = fittingLens.length > 0 ? Math.max(...fittingLens) : maxRowChars;
  let hi = maxRowChars;
  let best = greedy;
  while (lo <= hi) {
    const mid = Math.floor((lo + hi) / 2);
    const attempt = packWith(mid);
    if (attempt.length <= minRows) {
      best = attempt;
      hi = mid - 1;
    } else {
      lo = mid + 1;
    }
  }
  return best;
}

/** Render an inductive inference rule (`HasTyWith` or `CallArrow`) as a KaTeX /
 * LaTeX `\frac{...}{...}` math expression. */
export function renderRuleMathBlock(rule: CatalogInductiveRule, maxRowChars: number = 88): string {
  const katexPrems = rule.premises.map(leanPropToKatex);
  const concl = leanPropToKatex(rule.conclusion);
  const rows = packBalancedRows(rule.premises, katexPrems, maxRowChars);
  const num =
    rows.length === 0
      ? ""
      : rows.length === 1
        ? rows[0] ?? ""
        : `\\begin{gathered} ${rows.join(" \\\\ ")} \\end{gathered}`;
  return `\\frac{${num}}{${concl}}\\ (\\textsf{${escapeKatexText(rule.name)}})`;
}

/** Render an ordered overload-policy inference rule extracted from its Lean
 * dispatcher as a KaTeX / LaTeX `\frac{...}{...}\ (\textsf{name},\ \#rank)`
 * expression. */
export function renderOverloadRuleMathBlock(rule: CatalogOverloadRule, maxRowChars: number = 88): string {
  const katexPrems = rule.premises.map(leanPropToKatex);
  const concl = leanPropToKatex(rule.conclusion);
  const rows = packBalancedRows(rule.premises, katexPrems, maxRowChars);
  const num =
    rows.length === 0
      ? ""
      : rows.length === 1
        ? rows[0] ?? ""
        : `\\begin{gathered} ${rows.join(" \\\\ ")} \\end{gathered}`;
  return `\\frac{${num}}{${concl}}\\ (\\textsf{${escapeKatexText(rule.name)}},\\ \\#${rule.rank})`;
}

/** Split a long readable expression into balanced lines at top-level (depth 0)
 * connectives (`∧`, `∨`, `|`, `else`, `in`) or top-level list commas so wide
 * helper equations stay legible without extreme horizontal scaling. */
function wrapReadableRhs(rhs: string, maxChars: number): string[] {
  if (rhs.length <= maxChars) return [rhs];
  // Wrap top-level list literals `[a, b, c, ...]` cleanly at commas.
  if (rhs.startsWith("[") && rhs.endsWith("]")) {
    const inner = rhs.slice(1, -1);
    const items: string[] = [];
    let cur = "";
    let depth = 0;
    let inStr = false;
    for (let i = 0; i < inner.length; i++) {
      const ch = inner[i] ?? "";
      if (ch === "\"" && inner[i - 1] !== "\\") inStr = !inStr;
      if (!inStr) {
        if (ch === "(" || ch === "[" || ch === "{") depth++;
        else if (ch === ")" || ch === "]" || ch === "}") depth = Math.max(0, depth - 1);
        else if (ch === "," && depth === 0) {
          items.push(cur.trim());
          cur = "";
          continue;
        }
      }
      cur += ch;
    }
    if (cur.trim() !== "") items.push(cur.trim());
    if (items.length > 4) {
      const rows: string[] = [];
      let row = "[";
      for (let idx = 0; idx < items.length; idx++) {
        const piece = items[idx] ?? "";
        const suffix = idx + 1 < items.length ? "," : "]";
        const candidate = row === "[" || row === "" ? `${row}${piece}${suffix}` : `${row} ${piece}${suffix}`;
        if (row !== "[" && row !== "" && candidate.length > maxChars) {
          rows.push(row);
          row = `${piece}${suffix}`;
        } else {
          row = candidate;
        }
      }
      if (row !== "") rows.push(row);
      return rows;
    }
  }
  const splitAtDepth = (text: string, maxDepth: number, breaks: readonly string[]): string[] => {
    const parts: string[] = [];
    let start = 0;
    let depth = 0;
    let inStr = false;
    for (let i = 0; i < text.length; i++) {
      const ch = text[i] ?? "";
      if (ch === "\"" && text[i - 1] !== "\\") inStr = !inStr;
      if (!inStr) {
        if (ch === "(" || ch === "[" || ch === "{") depth++;
        else if (ch === ")" || ch === "]" || ch === "}") depth = Math.max(0, depth - 1);
        else if (depth <= maxDepth) {
          const hit = breaks.find((b) => text.startsWith(b, i));
          if (hit !== undefined && i - start >= 20) {
            if (hit.startsWith(",")) {
              parts.push(text.slice(start, i + 1).trimEnd());
              start = i + 2;
            } else {
              parts.push(text.slice(start, i).trimEnd());
              start = i + 1;
            }
          }
        }
      }
    }
    parts.push(text.slice(start).trim());
    if (parts.length <= 1) return [text];
    const packed: string[] = [];
    let cur = parts[0] ?? "";
    for (let k = 1; k < parts.length; k++) {
      const nxt = parts[k] ?? "";
      if (cur.length + 1 + nxt.length <= maxChars) {
        cur = `${cur} ${nxt}`;
      } else {
        packed.push(cur);
        cur = nxt;
      }
    }
    if (cur !== "") packed.push(cur);
    return packed;
  };
  const topBreaks = [" ∧ ", " ∨ ", " | ", " else ", " in ", " <|> "];
  const innerBreaks = [" ∧ ", " ∨ ", " | ", " else ", " then ", " in ", " <|> ", ", let "];
  const firstPass = splitAtDepth(rhs, 0, topBreaks);
  const finalLines: string[] = [];
  for (const line of firstPass) {
    if (line.length <= maxChars + 10) {
      finalLines.push(line);
      continue;
    }
    let split = splitAtDepth(line, 1, innerBreaks);
    if (split.some((l) => l.length > maxChars + 14)) {
      split = split.flatMap((l) => (l.length > maxChars + 14 ? splitAtDepth(l, 2, innerBreaks) : [l]));
    }
    finalLines.push(...split);
  }
  return finalLines;
}

/** Render a kernel-extracted helper equation `lhs ≜ rhs` (or constant
 * `name = value`) as KaTeX / LaTeX math, wrapping long RHS lines cleanly. */
export function renderHelperMathBlock(helper: CatalogOverloadHelper, maxLineChars: number = 84): string {
  const op = helper.isConst ? "=" : "\\triangleq";
  const lhsTex = leanPropToKatex(helper.lhs);
  if (helper.lhs.length + 3 + helper.rhs.length <= maxLineChars) {
    return `${lhsTex} ${op} ${leanPropToKatex(helper.rhs)}`;
  }
  const lines = wrapReadableRhs(helper.rhs, Math.max(56, maxLineChars - 8));
  if (lines.length === 1) {
    return `${lhsTex} ${op} ${leanPropToKatex(lines[0] ?? helper.rhs)}`;
  }
  const rendered = lines.map((line, idx) =>
    idx === 0 ? `${lhsTex} &${op} ${leanPropToKatex(line)}` : `&\\quad ${leanPropToKatex(line)}`,
  );
  return `\\begin{aligned}\n${rendered.join(" \\\\\n")}\n\\end{aligned}`;
}

function escapeLatexPlainChar(ch: string, next: string | undefined, isCode: boolean): string {
  const textUni = TEXT_UNICODE[ch];
  if (textUni !== undefined) return textUni;
  if (ch === "\\") return "\\textbackslash{}";
  if (ch === "{") return "\\{";
  if (ch === "}") return "\\}";
  if (ch === "_") return isCode ? "\\_\\allowbreak{}" : "\\_";
  if (ch === "$" || ch === "&" || ch === "%" || ch === "#") return "\\" + ch;
  if (ch === "^") return "\\textasciicircum{}";
  if (ch === "~") return "\\textasciitilde{}";
  if (ch === "-" && isCode && next === "-") return "-{}";
  if (ch === "." && isCode) return ".\\allowbreak{}";
  return ch;
}

function escapeLatexProse(text: string): string {
  let out = "";
  for (let i = 0; i < text.length; i++) {
    const ch = text[i] ?? "";
    const mathUni = MATH_UNICODE[ch];
    if (mathUni !== undefined && ch !== "|") {
      out += ch === "…" ? "\\ldots{}" : `$${mathUni.tex}$`;
    } else {
      out += escapeLatexPlainChar(ch, text[i + 1], false);
    }
  }
  return out;
}

/** Escape inline code for pdflatex, keeping math-mode `$...$` strictly outside
 * `\texttt{...}` so font commands never nest around math symbols. */
function escapeLatexCode(code: string): string {
  let out = "";
  let buf = "";
  const flush = (): void => {
    if (buf !== "") {
      out += `\\texttt{${buf}}`;
      buf = "";
    }
  };
  for (let i = 0; i < code.length; i++) {
    const ch = code[i] ?? "";
    const mathUni = MATH_UNICODE[ch];
    if (mathUni !== undefined && ch !== "|") {
      flush();
      out += ch === "…" ? "\\ldots{}" : `$${mathUni.tex}$`;
    } else {
      buf += escapeLatexPlainChar(ch, code[i + 1], true);
    }
  }
  flush();
  return out === "" ? "\\texttt{}" : out;
}

/** Convert Lean Markdown docstring prose (`**bold**`, `` `code` ``, Unicode math)
 * into clean pdflatex text. */
function markdownProseToLatex(text: string): string {
  const paras = text.split(/\n\n+/);
  return paras
    .map((para) => {
      let out = "";
      let i = 0;
      while (i < para.length) {
        if (para[i] === "`") {
          const end = para.indexOf("`", i + 1);
          if (end !== -1) {
            out += escapeLatexCode(para.slice(i + 1, end));
            i = end + 1;
            continue;
          }
        }
        if (para.startsWith("**", i)) {
          const end = para.indexOf("**", i + 2);
          if (end !== -1) {
            out += `\\textbf{${markdownProseToLatex(para.slice(i + 2, end))}}`;
            i = end + 2;
            continue;
          }
        }
        let next = i + 1;
        while (next < para.length && para[next] !== "`" && !para.startsWith("**", next)) next++;
        out += escapeLatexProse(para.slice(i, next));
        i = next;
      }
      return out;
    })
    .join("\n\n");
}

function fitMathLatex(tex: string): string {
  return `\\[\n\\fitmath{${tex}}\n\\]`;
}

function latexInductiveSection(
  cat: RuleCatalog,
  rules: readonly CatalogInductiveRule[],
): string {
  const blocks: string[] = [];
  for (const r of rules) {
    const lines: string[] = [
      `\\needspace{5\\baselineskip}`,
      `\\subsection*{${escapeLatexCode(r.name)}}\\label{rule:${r.family}:${r.name}}`,
    ];
    if (r.doc !== "") {
      lines.push(markdownProseToLatex(r.doc));
    }
    lines.push(fitMathLatex(renderRuleMathBlock(r, 84)));
    const certs = pairedCertificatesFor(cat, r);
    const certNote =
      certs.length === 0
        ? ""
        : " \\textbf{Certificate:} " +
          certs
            .map(({ cert, note }) => {
              const fields =
                cert.fields.length === 0
                  ? "no fields"
                  : cert.fields.map((f) => escapeLatexCode(`${f.name}: ${f.type}`)).join(", ");
              const extra = note !== undefined && note !== "" ? `, ${escapeLatexProse(note)}` : "";
              return `${escapeLatexCode(cert.declaration)} (${fields}${extra})`;
            })
            .join("; ") +
          ".";
    lines.push(
      `{\\footnotesize\\raggedright\\noindent\\textbf{Declared:} ${escapeLatexCode(r.declaration)}; \\textbf{proved by:} ${escapeLatexCode(r.soundness)}.${certNote}\\par}\\medskip`,
    );
    blocks.push(lines.join("\n"));
  }
  return blocks.join("\n\n");
}

/** Standalone pdflatex-ready LaTeX document of every verifier rule across all
 * seven catalog families (`HasTyWith`, `Rule`, `CallArrow`, `ArrowCert`,
 * `StepEvidence`, `ArithmeticRules`, and overload-selection / binder-matching
 * policies). */
export function rulesLatex(cat: RuleCatalog, doc: RulesDocument): string {
  const total =
    cat.typing.length +
    cat.evidence.length +
    cat.arrow.length +
    cat.arrowCert.length +
    cat.step.length +
    cat.arithmetic.length +
    cat.overload.length;
  const typingNames = new Set(cat.typing.map((t) => t.name));
  const linksByEv = new Map<string, typeof cat.certLinks>();
  for (const l of cat.certLinks) {
    const list = linksByEv.get(l.evidence) ?? [];
    list.push(l);
    linksByEv.set(l.evidence, list);
  }

  const evidenceRows = cat.evidence
    .map((e) => {
      const fields = e.fields.length === 0 ? "---" : e.fields.map((f) => escapeLatexCode(`${f.name}: ${f.type}`)).join(", ");
      const targets: string[] = [];
      if (typingNames.has(e.name)) {
        targets.push(`\\hyperref[rule:typing:${e.name}]{${escapeLatexCode(e.name)}}`);
      }
      for (const l of linksByEv.get(e.name) ?? []) {
        if (l.typing !== undefined) {
          targets.push(`\\hyperref[rule:typing:${l.typing}]{${escapeLatexCode(l.typing)}} (${escapeLatexProse(l.note)})`);
        } else if (l.derived !== undefined) {
          targets.push(`${escapeLatexCode(l.derived)} (${escapeLatexProse(l.note)})`);
        }
      }
      const target = targets.length > 0 ? targets.join("; ") : escapeLatexCode(e.soundness);
      return `${escapeLatexCode(e.name)} & ${fields} & ${target} \\\\`;
    })
    .join("\n");

  const stepBlocks = cat.step
    .map((r) => {
      const lines = [
        `\\needspace{4\\baselineskip}`,
        `\\subsection*{${escapeLatexCode(r.name)}}\\label{rule:step:${r.name}}`,
      ];
      if (r.doc !== "") lines.push(markdownProseToLatex(r.doc));
      const fields = r.fields.length === 0 ? "none" : r.fields.map((f) => escapeLatexCode(`${f.name}: ${f.type}`)).join(", ");
      lines.push(
        `{\\footnotesize\\raggedright\\noindent\\textbf{Declared:} ${escapeLatexCode(r.declaration)}; \\textbf{fields:} ${fields}; \\textbf{proved by:} ${escapeLatexCode(r.soundness)}.\\par}\\medskip`,
      );
      return lines.join("\n");
    })
    .join("\n\n");

  const arithDisplays: readonly [Display, string][] = [
    ["arithmetic", "Arithmetic"],
    ["strings", "Strings"],
    ["views", "Typed-array views"],
    ["library", "Library functions"],
  ];
  const arithBlocks = arithDisplays
    .map(([d, title]) => {
      const items = ofDisplay(doc, d)
        .map((r) => {
          const ev =
            r.evidence.kind === "proved"
              ? `\\textbf{proved by:} ${escapeLatexCode(r.evidence.proof)}`
              : `\\textbf{assumed of:} ${r.evidence.contracts.map(escapeLatexCode).join(", ")}`;
          const lemmas =
            r.lemmas.length === 0
              ? ""
              : `; \\textbf{model lemmas:} ${r.lemmas.map(escapeLatexCode).join(", ")}`;
          return [
            `\\needspace{4\\baselineskip}`,
            fitMathLatex(markdownRule(r)),
            `{\\footnotesize\\raggedright\\noindent\\textbf{Declared:} ${escapeLatexCode(r.declaration)}; ${ev}${lemmas}.\\par}\\smallskip`,
          ].join("\n");
        })
        .join("\n\n");
      return `\\subsection{${title}}\n\n${items}`;
    })
    .join("\n\n");

  const overloadBlocks = groupOverloadRules(cat)
    .map((g) => {
      const hasFormalRules = g.items.some((r) => r.conclusion !== "");
      const dispNote = g.dispatcher !== "" ? ` via ${escapeLatexCode(g.dispatcher)}` : "";
      const parts: string[] = [
        `\\needspace{15\\baselineskip}`,
        `\\subsection{${escapeLatexProse(g.groupTitle)}}`,
        `{\\raggedright\\noindent Executed in ${escapeLatexCode(g.orderDef)} order over ${escapeLatexCode(g.inductive)}${dispNote} --- \\textbf{${escapeLatexProse(g.trust)}}.\\par}\\smallskip`,
      ];
      if (hasFormalRules) {
        for (const r of g.items) {
          const impls = r.implementations.map((i) => escapeLatexCode(shortLeanDecl(i))).join(", ");
          const rLines: string[] = [
            `\\needspace{5\\baselineskip}`,
            `\\subsubsection*{${r.rank}.\\ ${escapeLatexCode(r.name)}}\\label{rule:overload:${r.name}}`,
          ];
          if (r.doc !== "") rLines.push(markdownProseToLatex(r.doc));
          rLines.push(fitMathLatex(renderOverloadRuleMathBlock(r, 84)));
          rLines.push(
            `{\\footnotesize\\raggedright\\noindent\\textbf{Declared:} ${escapeLatexCode(r.declaration)}; \\textbf{implemented by:} ${impls}.\\par}\\smallskip`,
          );
          parts.push(rLines.join("\n"));
        }
      } else {
        const rows = g.items
          .map((r) => {
            const impls = r.implementations.map((i) => escapeLatexCode(shortLeanDecl(i))).join(", ");
            return `${r.rank} & ${escapeLatexCode(r.name)} & ${markdownProseToLatex(r.doc)} & ${impls} \\\\`;
          })
          .join("\n");
        if (g.items.length <= 12) {
          parts.push(
            [
              `{\\footnotesize\\noindent`,
              `\\begin{tabular}{@{}r >{\\raggedright\\arraybackslash}p{0.25\\linewidth} >{\\raggedright\\arraybackslash}p{0.43\\linewidth} >{\\raggedright\\arraybackslash}p{0.23\\linewidth}@{}}`,
              `\\toprule`,
              `\\textbf{\\#} & \\textbf{Stage / Rule} & \\textbf{Behavior} & \\textbf{Implementation} \\\\`,
              `\\midrule`,
              rows,
              `\\bottomrule`,
              `\\end{tabular}\\par}\\medskip`,
            ].join("\n"),
          );
        } else {
          parts.push(
            [
              `{\\footnotesize`,
              `\\begin{longtable}{@{}r >{\\raggedright\\arraybackslash}p{0.25\\linewidth} >{\\raggedright\\arraybackslash}p{0.43\\linewidth} >{\\raggedright\\arraybackslash}p{0.23\\linewidth}@{}}`,
              `\\toprule`,
              `\\textbf{\\#} & \\textbf{Stage / Rule} & \\textbf{Behavior} & \\textbf{Implementation} \\\\`,
              `\\midrule`,
              `\\endfirsthead`,
              `\\toprule`,
              `\\textbf{\\#} & \\textbf{Stage / Rule} & \\textbf{Behavior} & \\textbf{Implementation} \\\\`,
              `\\midrule`,
              `\\endhead`,
              `\\bottomrule`,
              `\\endfoot`,
              `\\bottomrule`,
              `\\endlastfoot`,
              rows,
              `\\end{longtable}`,
              `}`,
            ].join("\n"),
          );
        }
      }
      if (g.helpers.length > 0) {
        parts.push(`\\needspace{5\\baselineskip}\n\\paragraph*{Defining equations \\& constants} (extracted from Lean):`);
        for (const h of g.helpers) {
          const hLines: string[] = [
            `\\needspace{4\\baselineskip}`,
            `{\\footnotesize\\raggedright\\noindent ${escapeLatexCode(h.name)} (${escapeLatexCode(shortLeanDecl(h.declaration))})${h.doc !== "" ? `: ${markdownProseToLatex(h.doc)}` : ""}\\par}`,
            fitMathLatex(renderHelperMathBlock(h, 82)),
          ];
          parts.push(hLines.join("\n"));
        }
      }
      return parts.join("\n\n");
    })
    .join("\n\n");

  return `\\documentclass[10pt,a4paper]{article}
\\usepackage[margin=2.0cm]{geometry}
\\usepackage[T1]{fontenc}
\\usepackage[utf8]{inputenc}
\\usepackage{amsmath,amssymb,amsthm}
\\usepackage{newtxtext,newtxmath}
\\usepackage{graphicx,booktabs,longtable,array,microtype,needspace,xcolor}
\\usepackage[colorlinks,linkcolor=blue!50!black,citecolor=black,urlcolor=blue!50!black]{hyperref}

\\newcommand{\\fitmath}[1]{\\resizebox{\\ifdim\\width>\\linewidth\\linewidth\\else\\width\\fi}{!}{$\\displaystyle #1$}}
\\emergencystretch=3em

\\title{TScert Verifier Rules Reference\\\\[2pt]\\large Programmatically exported from the Lean~4 kernel declarations}
\\author{Generated by ${escapeLatexCode("dev/generated-sections.mts --tex")}}
\\date{}

\\begin{document}
\\maketitle

\\noindent
This document is generated programmatically from ${escapeLatexCode("verifier --export rules catalog")}. Every rule, premise, conclusion, certificate field, soundness theorem, and executable overload-selection policy below comes directly from TScert's Lean~4 declarations (${total} declarations across seven families).

\\section{Overview}

\\begin{center}
\\begin{tabular}{@{}l r l l@{}}
\\toprule
\\textbf{Family} & \\textbf{Count} & \\textbf{Lean declaration} & \\textbf{Soundness / trust} \\\\
\\midrule
\\hyperref[sec:typing]{Expression typing} & ${cat.typing.length} & ${escapeLatexCode("ProgramTyping.HasTyWith")} & ${escapeLatexCode("HasTyUsing.sound")} \\\\
\\hyperref[sec:evidence]{Derivation certificates} & ${cat.evidence.length} & ${escapeLatexCode("ProgramCertificates.Rule")} & ${escapeLatexCode("checkTreeUsing_sound")} \\\\
\\hyperref[sec:arrow]{Arrow subtyping} & ${cat.arrow.length} & ${escapeLatexCode("PositiveRules.CallArrow")} & ${escapeLatexCode("checkArrowWith_sound")} \\\\
\\hyperref[sec:arrow]{Arrow certificates} & ${cat.arrowCert.length} & ${escapeLatexCode("PositiveCertificates.ArrowCert")} & ${escapeLatexCode("checkArrowWith_sound")} \\\\
\\hyperref[sec:step]{Heap step evidence} & ${cat.step.length} & ${escapeLatexCode("HeapExpressionRules.StepEvidence")} & ${escapeLatexCode("Checker.sound")} \\\\
\\hyperref[sec:arithmetic]{Arithmetic, strings, views, library} & ${cat.arithmetic.length} & ${escapeLatexCode("ArithmeticRules.rules")} & ${escapeLatexCode("rules_sound")} / audited \\\\
\\hyperref[sec:overload]{Overload selection \\& binder inference} & ${cat.overload.length} & ${escapeLatexCode("Synthesis.*")} / ${escapeLatexCode("SourceElaboration.*")} & Untrusted / lowering (checked) \\\\
\\midrule
\\textbf{Total} & \\textbf{${total}} & & \\\\
\\bottomrule
\\end{tabular}
\\end{center}

\\tableofcontents
\\newpage

\\section{Expression typing rules}\\label{sec:typing}

All ${cat.typing.length} constructors of ${escapeLatexCode("Verification.ProgramTyping.HasTyWith")}, in declaration order. Write $\\Gamma \\vdash_G t : A$ for ${escapeLatexCode("HasTyWith G images subtyping Γ t A")}, $T \\equiv_G c$ for ${escapeLatexCode("Represents G T c")}, and $A \\mathrel{<:_G} B$ for subtyping in $G$.

${latexInductiveSection(cat, cat.typing)}

\\newpage
\\section{Derivation certificate rules}\\label{sec:evidence}

All ${cat.evidence.length} constructors of ${escapeLatexCode("Verification.ProgramCertificates.Rule")} accepted in derivation trees (${escapeLatexCode("checkTreeUsing_sound")}).

{\\footnotesize
\\begin{longtable}{@{}>{\\raggedright\\arraybackslash}p{0.18\\linewidth} >{\\raggedright\\arraybackslash}p{0.50\\linewidth} >{\\raggedright\\arraybackslash}p{0.26\\linewidth}@{}}
\\toprule
\\textbf{Certificate} & \\textbf{Fields} & \\textbf{Typing rule / proof} \\\\
\\midrule
\\endhead
\\bottomrule
\\endfoot
${evidenceRows}
\\end{longtable}
}

\\newpage
\\section{Arrow subtyping rules}\\label{sec:arrow}

All ${cat.arrow.length} constructors of ${escapeLatexCode("Verification.PositiveRules.CallArrow")}, paired with their ${cat.arrowCert.length} executable certificates in ${escapeLatexCode("Verification.PositiveCertificates.ArrowCert")}. Write $L; S \\vdash_R q$ for ${escapeLatexCode("CallArrow compat elem R L S q")}.

${latexInductiveSection(cat, cat.arrow)}

\\newpage
\\section{Heap step evidence rules}\\label{sec:step}

All ${cat.step.length} constructors of ${escapeLatexCode("Verification.HeapExpressionRules.StepEvidence")}, checked by ${escapeLatexCode("HeapExpressionRules.Checker")} (${escapeLatexCode("Checker.sound")}).

${stepBlocks}

\\newpage
\\section{Step rules (arithmetic, strings, views, library)}\\label{sec:arithmetic}

All ${cat.arithmetic.length} rules of ${escapeLatexCode("Verification.ArithmeticRules.rules")}.

${arithBlocks}

\\newpage
\\section{Overload selection and binder inference (untrusted proposals \\& lowering)}\\label{sec:overload}

All ${cat.overload.length} executable policy rules governing call overload selection, binder matching, result refinement, misfit retry, and lowering signature preference. None of these rules is trusted: ${escapeLatexCode("SinglePass")} independently verifies every selected signature and instantiation (${escapeLatexCode("unitAccepted_sound")}).

${overloadBlocks}

\\end{document}
`;
}

if (import.meta.main) {
  const args = process.argv.slice(2);
  const pageAt = args.indexOf("--page");
  const texAt = args.indexOf("--tex");
  if (pageAt >= 0) {
    const out = args[pageAt + 1];
    if (out === undefined) throw new Error("usage: --page <file.html>");
    writeFileSync(out, rulesPage(arithmeticRules()));
    console.log(out);
  } else if (texAt >= 0) {
    const out = args[texAt + 1];
    if (out === undefined) throw new Error("usage: --tex <file.tex>");
    writeFileSync(out, rulesLatex(ruleCatalog(), arithmeticRules()));
    console.log(out);
  } else {
    const check = args.includes("--check");
    const differences = run(check);
    for (const d of differences) process.stderr.write(`${d}\n`);
    if (differences.length > 0) process.exit(1);
    console.log(check ? "generated sections: as their producers give them" : "generated sections: rewritten");
  }
}
