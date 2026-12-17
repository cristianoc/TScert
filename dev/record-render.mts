/* Commit records, parsed from a commit message and drawn as HTML. Pure: no
 * file system and no git; commit-records.mts reads git and calls it. A record's format is the `review`
 * skill's: a subject, sections ("Why:", "Rule added (name):", indented
 * blocks) and trailers. */

import { cssVariables, DARK, FONTS, LIGHT, SYNTAX } from "./style-tokens.mts";

const esc = (s: string): string =>
  s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");

const inline = (s: string): string => esc(s).replace(/`([^`]+)`/g, "<code>$1</code>");

export type Section = { name: string; text: string[]; block: string[] };
export type CommitRecord = {
  sha: string; author: string; subject: string; sections: Section[];
  trailers: Map<string, string>; coauthors: string[]; stat: string[];
  examples: Map<string, Example>;
};
/** A pipeline case an Effect line names: its program at the commit, its kind
 * in `pipeline/cases.mts`, and the source span its expected diagnostic names. */
export type Example = { source: string; kind?: string | undefined; span?: [number, number] };

export type Group = { name: string; range?: string; records: CommitRecord[]; files: string[] };

const OUTCOMES = new Map<string, string>([
  ["verified", "ok"], ["refused", "principled"], ["gap", "gap"], ["no-behaviour-change", "neutral"],
]);
/** A verdict's colour: an acceptance as a verified unit's, a refusal as a refused one's. */
const VERDICTS = new Map<string, string>([["verified", "ok"], ["accepted", "ok"], ["refused", "principled"], ["gap", "gap"]]);
const FACTS = ["Parts", "Lean", "Wire", "Trust", "Depends", "Measured", "Tests"];

/** The trailers of a message: its last paragraph, when every line of it is
 * `Key: value` or a continuation line starting with a space, as
 * `git interpret-trailers --parse` reads it. A repeated key's values join. */
function parseTrailers(text: string): Map<string, string> {
  const trailers = new Map<string, string>();
  const paragraphs = text.trimEnd().split(/\n\s*\n/);
  const last = paragraphs.length > 1 ? paragraphs[paragraphs.length - 1].split("\n") : [];
  if (!last.length || !last.every(l => /^[A-Za-z0-9-]+: /.test(l) || /^\s/.test(l)) || /^\s/.test(last[0])) return trailers;
  const entries: [string, string][] = [];
  for (const l of last) {
    if (/^\s/.test(l)) entries[entries.length - 1][1] += ` ${l.trim()}`;
    else { const i = l.indexOf(":"); entries.push([l.slice(0, i).trim(), l.slice(i + 1).trim()]); }
  }
  for (const [key, value] of entries) trailers.set(key, trailers.has(key) ? `${trailers.get(key)} ${value}` : value);
  return trailers;
}

/** A commit's record from its text, with what git says of the commit. */
export function parseRecord(text: string, commit: { sha: string; author: string; stat: string[]; message: string;
    examples?: Map<string, Example> }): CommitRecord {
  const trailers = parseTrailers(text);
  const lines = text.trimEnd().split("\n");
  let end = lines.length;
  while (end > 1 && (/^[A-Za-z-]+: /.test(lines[end - 1]) || lines[end - 1].startsWith(" "))) end--;
  const sections: Section[] = [];
  let current: Section | undefined;
  for (const line of lines.slice(1, end)) {
    const head = /^([A-Z][A-Za-z]*(?: [a-z][A-Za-z]*){0,3}(?: \((?:[^()]|\([^()]*\))*\))?):\s*(.*)$/.exec(line);
    if (head) {
      current = { name: head[1], text: head[2] ? [head[2]] : [], block: [] };
      sections.push(current);
    } else if (/^ {2,}\S/.test(line)) {
      (current ??= pushProse(sections)).block.push(line);
    } else if (line.trim()) {
      if (!current || current.block.length) current = pushProse(sections);
      current.text.push(line.trim());
    } else if (current?.block.length) current.block.push("");
    else if (current && !current.name) current = undefined;
  }
  return {
    sha: commit.sha, author: commit.author, subject: lines[0], sections, trailers,
    coauthors: commit.message.split("\n").filter(l => l.startsWith("Co-Authored-By:"))
      .map(l => l.replace("Co-Authored-By:", "with").replace(/<[^>]*>/, "").trim()),
    stat: commit.stat, examples: commit.examples ?? new Map<string, Example>(),
  };
}


function pushProse(sections: Section[]): Section {
  const s: Section = { name: "", text: [], block: [] };
  sections.push(s);
  return s;
}

const words = (r: CommitRecord, key: string): string[] => (r.trailers.get(key) ?? "").split(/\s+/).filter(Boolean);

function tests(value: string): string {
  return value.split(/\s+(?=[+-]|forged:|forced:)/).map(t => {
    const kind = t.startsWith("+") ? "pos" : t.startsWith("-") ? "neg" : t.startsWith("forged:") ? "forged"
      : t.startsWith("forced:") ? "forced" : "plain";
    return `<span class="test ${kind}">${esc(t.replace(/^[+-]|^forged:|^forced:/, ""))}</span>`;
  }).join(" ");
}

/** Mathematics set as type theory sets it: one-letter names (variables,
 * metavariables) italic; a name applied to arguments, `sig(g)`, an upright
 * operator; a capitalised name an upright constructor; binders and relations
 * coloured; `code` in backticks highlighted TypeScript; a run of two or more
 * words, `g read, not called`, a side condition in text. `_x`, `_{…}` and
 * `^{…}` are sub- and superscripts. A name's letters are Latin, Greek and
 * letterlike symbols (`ℓ`). The input is the record's; nothing is
 * added to it. */
const KEYWORDS = new Set(["if", "then", "else", "let", "in", "tag"]);
const CONNECTIVES = new Set(["or", "and", "not"]);
/** JavaScript's literal values, drawn as code wherever they appear. */
const LITERALS = new Set(["null", "undefined", "true", "false", "NaN"]);
const BINDERS = new Set("∀∃λΛμ");
const RELATIONS = new Set("⊢⊨≤≥⊑⊒∈∉⊆⊂=≠≡:⇝↦≜≔");
const TEXT_WORD = /^(?:a|an|A|An|[A-Za-z][A-Za-z'-]*[a-z][A-Za-z'-]*)$/;
export type MathToken = { kind: "code" | "str" | "intr" | "script" | "word" | "num" | "space" | "sym"; text: string };
export function mathTokens(text: string): MathToken[] {
  const token = /(`[^`]+`)|("[^"\n]*"|%[A-Za-z][^%\s]*%)|(_\{[^{}]*\}|\^\{[^{}]*\}|_[A-Za-z0-9\u0370-\u03ff\u2100-\u214f\u2200-\u22ff]+\u20d7?)|([A-Za-z\u0370-\u03ff\u2100-\u214f][A-Za-z0-9\u0370-\u03ff\u2100-\u214f'′-]*\u20d7?)|(\d+)|(\s+)|([\s\S])/g;
  return [...text.matchAll(token)].map(([t, code, str, script, word, num, space]) => ({
    kind: code ? "code" : str ? (str.startsWith("%") ? "intr" : "str") : script ? "script" : word ? "word" : num ? "num" : space ? "space" : "sym", text: t }));
}
/** What each token of a formula is: a word of a side condition (`text`),
 * code, a quoted string, a sub- or superscript, `refused`, a keyword, an
 * operator applied to arguments, a one-letter variable, a capitalised
 * constructor, a binder, a relation, or other symbols and spaces (`plain`). */
export type MathRole = "text" | "code" | "str" | "intr" | "lit" | "script" | "refused" | "kw" | "op" | "var" | "con" | "bind" | "rel" | "plain";
export function mathRoles(ts: MathToken[]): MathRole[] {
  // Side conditions in words: two or more words, or one lowercase word of
  // three letters or more, not applied to arguments; a run continues across
  // spaces, punctuation, quoted strings and code.
  const prose = new Set<number>();
  // A lone word just after a relation (`: bool`, `= number`) names a type.
  const afterRelation = (k: number): boolean => {
    let j = k - 1;
    while (ts[j]?.kind === "space") j--;
    const before = ts[j];
    return before !== undefined && RELATIONS.has(before.text);
  };
  const textWord = (k: number): boolean => {
    const t = ts[k];
    return t !== undefined && t.kind === "word" && TEXT_WORD.test(t.text) && !KEYWORDS.has(t.text) && !LITERALS.has(t.text)
      && ts[k + 1]?.text !== "(" && ts[k + 1]?.kind !== "script";
  };
  // Inside a run a keyword is an ordinary word ("in double brackets").
  const joins = (k: number): boolean => {
    const t = ts[k];
    return t !== undefined && (["space", "code", "str"].includes(t.kind) || ",;()".includes(t.text)
      || (t.kind === "word" && KEYWORDS.has(t.text)));
  };
  for (let i = 0; i < ts.length; i++) {
    const word = ts[i];
    if (word === undefined || !textWord(i)) continue;
    let count = 1, last = i;
    for (let k = i + 1; k < ts.length && (joins(k) || textWord(k)); k++) if (textWord(k)) { count++; last = k; }
    if (count >= 2 || (/^[a-z]{3,}$/.test(word.text) && !afterRelation(i))) {
      // A trailing closing parenthesis or string belongs to the run when the run holds its start.
      // An opening parenthesis just before the run belongs to it too.
      const start = ts[i - 1]?.text === "(" ? i - 1 : i;
      let end = last;
      let after = ts[end + 1];
      while (after !== undefined && (after.kind === "str" || (after.text === ")" && ts.slice(start, end + 1).some(t => t.text === "(")))) {
        end++;
        after = ts[end + 1];
      }
      for (let k = start; k <= end; k++) prose.add(k);
      i = end;
    }
  }
  return ts.map((t, i): MathRole => {
    if (t.kind === "code" || t.kind === "str" || t.kind === "intr" || t.kind === "script") return t.kind;
    if (t.text === "refused") return "refused";
    if (prose.has(i)) return "text";
    if (t.kind === "word") {
      const w = t.text;
      // A keyword ending a sentence ("beginning with") is a word of it.
      if (KEYWORDS.has(w)) return prose.has(i - 1 - Number(ts[i - 1]?.kind === "space")) ? "text" : "kw";
      if (LITERALS.has(w)) return "lit";
      if (CONNECTIVES.has(w)) return "text";
      if (/^[a-z]{3,}$/.test(w) && afterRelation(i)) return "con";
      if ((ts[i + 1]?.text === "(" || ts[i + 1]?.kind === "script") && w.length > 1) return "op";
      if (/^[A-Za-zͰ-Ͽℓ][0-9'′]*⃗?$/.test(w)) return "var";
      return /^[A-Z]/.test(w) ? "con" : "op";
    }
    if (t.kind === "sym") return BINDERS.has(t.text) ? "bind" : RELATIONS.has(t.text) ? "rel" : "plain";
    return "plain";
  });
}

function math(text: string): string {
  const ts = mathTokens(text), roles = mathRoles(ts);
  const prose = (i: number) => roles[i] === "text" || ((roles[i] === "code" || roles[i] === "str") && (roles[i - 1] === "text" || roles[i + 1] === "text"));
  const CLASS: { [R in MathRole]: string } = {
    text: "m-text", code: "", str: "", intr: "m-intr", lit: "m-lit", script: "", refused: "refused", kw: "m-kw", op: "m-op", var: "", con: "m-con", bind: "m-bind", rel: "m-rel", plain: "" };
  return ts.map((t, i) => {
    // `roles` has one role per token.
    const e = esc(t.text), r = roles[i] ?? "plain";
    const piece = r === "code" ? `<code class="m-code">${highlight(t.text.slice(1, -1))}</code>`
      : r === "str" ? `<code class="m-code"><span class="tk-s">${e}</span></code>`
      : r === "script" ? (() => {
          const sup = t.text.startsWith("^"), inner = t.text.replace(/^[_^]\{?|\}$/g, "");
          return `<${sup ? "sup" : "sub"}>${math(inner)}</${sup ? "sup" : "sub"}>`;
        })()
      : r === "var" ? `<var>${e}</var>`
      : CLASS[r] && r !== "text" ? `<span class="${CLASS[r]}">${e}</span>` : e;
    if (!prose(i)) return piece;
    return `${prose(i - 1) ? "" : '<span class="m-text">'}${piece}${prose(i + 1) ? "" : "</span>"}`;
  }).join("");
}

/** A line's parts: runs of three or more spaces separate side-by-side formulas. */
export const parts = (line: string): string[] => line.trim().split(/\s{3,}/).filter(Boolean);

/** Formulas, one row per line, an indented line continuing the one above. */
const formulas = (lines: string[]): string =>
  `<div class="formulas">${lines.map(l => `<div class="row${/^\s{2,}/.test(l) ? " cont" : ""}">${parts(l).map(p => `<span>${math(p)}</span>`).join("")}</div>`).join("")}</div>`;

/** A `Rule:` block: groups separated by blank lines; a group with a line of
 * `─` is an inference rule (premises above, conclusion below, the name after
 * the bar); any other group is a list of formulas. The text is the record's. */
export function rules(block: string[], kind: string = ""): string {
  let current: string[] = [];
  const groups: string[][] = [current];
  for (const line of block) {
    if (line.trim()) current.push(line);
    else if (current.length) {
      current = [];
      groups.push(current);
    }
  }
  return `<div class="rules">${groups.filter(g => g.length).map(g => {
    const barLine = g.find(l => /^\s*─{3,}/.test(l));
    if (barLine === undefined) return g.some(l => l.includes("⇝")) ? lowering(g, kind === "Typing") : formulas(g);
    const bar = g.indexOf(barLine);
    const name = /\(([^()]+)\)\s*$/.exec(barLine)?.[1] ?? "";
    // A definition ending in `=`, with its continuation, stays a formula above the rule.
    const ends = g.slice(0, bar).map((l, i) => (/=\s*$/.test(l) ? i + 2 : 0));
    const first = Math.min(Math.max(0, ...ends), bar);
    const above = g.slice(0, first);
    const premises = g.slice(first, bar).flatMap(parts);
    const conclusion = g.slice(bar + 1);
    return (above.length ? formulas(above) : "") +
      `<div class="infer"><div class="frac"><div class="premises">${premises.map(p => `<span>${math(p)}</span>`).join("")}</div>` +
      `<div class="bar"></div><div class="conclusion">${conclusion.map(l => `<div>${math(l.trim())}</div>`).join("")}</div></div>` +
      (name ? `<span class="rule-name">(${esc(name)})</span>` : "") + `</div>`;
  }).join("")}</div>`;
}

/** Lines without their common indentation. */
export function dedent(lines: string[]): string[] {
  const indents = lines.filter(l => l.trim()).map(l => /^ */.exec(l)?.[0].length ?? 0);
  const cut = indents.length ? Math.min(...indents) : 0;
  const out = lines.map(l => l.slice(cut));
  while (out.length && !out[out.length - 1].trim()) out.pop();
  return out;
}

const TS_KEYWORDS = new Set(("abstract as async await break case catch class const constructor continue declare default delete do else " +
  "enum export extends false finally for from function get if implements import in instanceof interface keyof let new null of " +
  "private protected public readonly return set static super switch this throw true try type typeof undefined unique var void while yield").split(" "));

/** A token of TypeScript or JavaScript source: a comment (`c`), a string
 * (`s`), a number (`n`), a keyword (`k`), a capitalised name, read as a type
 * (`t`), or other text (`""`). */
export type CodeToken = { kind: "c" | "s" | "n" | "k" | "t" | ""; text: string };
export function codeTokens(code: string): CodeToken[] {
  const token = /(\/\/[^\n]*|\/\*[\s\S]*?\*\/)|("(?:[^"\\\n]|\\.)*"|'(?:[^'\\\n]|\\.)*'|`(?:[^`\\]|\\.)*`)|(\b\d[\d_.]*n?\b)|([A-Za-z_$][\w$]*)/g;
  const out: CodeToken[] = [];
  let last = 0;
  for (const m of code.matchAll(token)) {
    if ((m.index ?? 0) > last) out.push({ kind: "", text: code.slice(last, m.index) });
    const [t, comment, str, num, id] = m;
    out.push({ text: t, kind: comment !== undefined ? "c" : str !== undefined ? "s" : num !== undefined ? "n"
      : id !== undefined && TS_KEYWORDS.has(id) ? "k" : id !== undefined && /^[A-Z]/.test(id) ? "t" : "" });
    last = (m.index ?? 0) + t.length;
  }
  if (last < code.length) out.push({ kind: "", text: code.slice(last) });
  return out;
}

/** TypeScript or JavaScript source, highlighted by token. */
function highlight(code: string): string {
  return codeTokens(code).map(({ kind, text }) => (kind ? `<span class="tk-${kind}">${esc(text)}</span>` : esc(text))).join("");
}

/** Code lines; `mark` names the lines the other version lacks. */
const codeBlock = (lines: string[], mark: "add" | "del" | "" = "", other: string[] = []): string =>
  `<pre class="code">${lines.map(l => `<span class="ln${mark && !other.includes(l) ? ` ${mark}` : ""}">${highlight(l) || " "}</span>`).join("")}</pre>`;

/** A change to a named object: `<Kind> <action> (<target>)`, the kind deciding
 * how its content is drawn (mathematics or code), Before/After shown side by side. */
const MATH_KINDS: ReadonlySet<string> = new Set(["Rule", "Semantics", "Definition", "Typing", "Theorem"]);
/** `Code` is no kind of the review skill; a record of the history uses it,
 * drawn as an `Example`'s code. */
const CODE_KINDS: ReadonlySet<string> = new Set(["Example", "Counterexample", "Code"]);
/** Kinds whose lines are drawn as written: commands, layouts, aligned columns. */
const PLAIN_KINDS: ReadonlySet<string> = new Set(["Tooling"]);

/** A lowering: each `source ⇝ target` line is the TypeScript form (highlighted)
 * mapped to its term in the calculus (operations coloured); `label: …` lines
 * are side conditions; a trailing parenthesized remark is a note. A proposal's
 * lines are drawn the same way with `⇒`, the target the type or effect proposed. */
function lowering(lines: string[], typing: boolean = false, to: "⇝" | "⇒" = "⇝"): string {
  const term = (t: string): string =>
    math(t);
  const note = (t: string): [string, string] => {
    const m = /^(.*?)\s+(\([^()]*\))\s*$/.exec(t);
    return m ? [m[1], `<span class="note">${inline(m[2])}</span>`] : [t, ""];
  };
  return `<div class="lowering">${lines.filter(l => l.trim()).map(l => {
    const [body, remark] = note(l.trim());
    const arrow = body.indexOf(to);
    if (arrow >= 0) {
      // A form written as code, `x as unknown`, is that code.
      const form = body.slice(0, arrow).trim().replace(/^`([^`]+)`$/, "$1");
      const src = `<code class="src">${highlight(form)}</code>`;
      // A type's meaning is written ⟦source⟧ = type; a lowering, source ⇝ term.
      return typing
        ? `<div class="map"><span class="tgt sem">⟦${src}⟧</span><span class="to">=</span><span class="tgt">${term(body.slice(arrow + 1).trim())}</span>${remark}</div>`
        : `<div class="map">${src}<div class="result"><span class="to">${to}</span><span class="tgt">${term(body.slice(arrow + 1).trim())}</span>${remark}</div></div>`;
    }
    const lab = /^([a-z][\w ]{0,24}):\s+(.*)$/.exec(body);
    if (lab) return `<div class="cond"><span class="label">${esc(lab[1])}</span><span class="tgt">${term(lab[2])}</span>${remark}</div>`;
    return `<div class="cond"><span class="tgt">${term(body)}</span>${remark}</div>`;
  }).join("")}</div>`;
}

/** A block's paragraphs (runs of lines separated by blank lines), each line
 * indented past its paragraph's first joined to the line above. */
function paragraphs(lines: string[]): string[][] {
  const out: string[][] = [];
  let current: string[] = [];
  let indent = 0;
  for (const l of lines) {
    if (!l.trim()) {
      if (current.length) out.push(current);
      current = [];
      continue;
    }
    const at = /^ */.exec(l)?.[0].length ?? 0;
    const last = current.length - 1;
    if (last >= 0 && at > indent) current[last] = `${current[last]} ${l.trim()}`;
    else {
      if (last < 0) indent = at;
      current.push(l.trim());
    }
  }
  if (current.length) out.push(current);
  return out;
}

const prose = (lines: string[]): string => `<p>${inline(lines.join(" ").replace(/\s+/g, " ").trim())}</p>`;

/** A `Proposal`: its `<TypeScript form> ⇒ <type or effect>` lines and their
 * `label: …` side conditions drawn as a lowering's are; a paragraph with no
 * `⇒` is prose. */
function proposal(lines: string[]): string {
  return paragraphs(lines).map(g => (g.some(l => l.includes("⇒")) ? lowering(g, false, "⇒") : `<div class="prose">${prose(g)}</div>`)).join("");
}

/** A `Check`: each `at <where>: <what must hold>` line an obligation, the
 * place set apart and what must hold typeset; the lines after it in its
 * paragraph continue it. A paragraph with no such line is prose. */
function check(lines: string[]): string {
  return paragraphs(lines).map(g => {
    if (!/^at\s/.test(g[0] ?? "")) return `<div class="prose">${prose(g)}</div>`;
    const obligations: string[] = [];
    for (const l of g) {
      const last = obligations.length - 1;
      if (/^at\s/.test(l) || last < 0) obligations.push(l);
      else obligations[last] = `${obligations[last]} ${l}`;
    }
    return `<div class="obligations">${obligations.map(o => {
      // The place ends at the first colon outside code.
      const m = /^at\s+((?:`[^`]*`|[^`:])*?):(?:\s+(.*))?$/.exec(o);
      return m ? `<div class="obligation"><span class="where"><span class="at">at</span> ${inline(m[1] ?? "")}</span><span class="tgt">${math(m[2] ?? "")}</span></div>`
        : `<div class="obligation"><span class="tgt">${math(o)}</span></div>`;
    }).join("")}</div>`;
  }).join("");
}

/** A `Control`: a small card with the force's name (`--force-proposals <name>`
 * in the heading's object or the block, else the object's leading name), what
 * the force makes the computation state (a `force:` or `states:` line, and any
 * line of no field), and each unit it is shown on (a `unit:` line, else the
 * object's `… on <unit>`) with its outcomes, `unforced: accepted` and
 * `forced: refused at <obligation>`, drawn as outcomes are. A field's value
 * continues on the lines after it that start in lower case; an `unforced:`
 * or `forced:` line stating no verdict is part of the statement. */
function control(lines: string[], target: string): string {
  type Shown = { unit?: string; unforced?: string; forced?: string };
  const units: Shown[] = [];
  const statement: string[][] = [];
  let said: string[] | undefined;
  // The value the next lower-case line continues.
  let open: ((more: string) => void) | undefined;
  const say = (l: string): void => {
    if (said === undefined) statement.push(said = []);
    said.push(l);
  };
  for (const raw of lines) {
    const l = raw.trim();
    if (!l) {
      said = undefined;
      open = undefined;
      continue;
    }
    const m = /^(force|unit|unforced|forced|states):\s*(.*)$/.exec(l);
    const field = m?.[1], value = m?.[2] ?? "";
    if (field === "unit") {
      const shown: Shown = { unit: value };
      units.push(shown);
      open = more => { shown.unit = `${shown.unit ?? ""} ${more}`; };
    } else if ((field === "unforced" || field === "forced") && verdictOf(value)) {
      const shown = units.at(-1) ?? (units[0] = {});
      shown[field] = value;
      open = more => { shown[field] = `${shown[field] ?? ""} ${more}`; };
    } else if (field !== undefined) {
      said = undefined;
      say(field === "force" || field === "states"
        ? value.replace(/^`?TSCERT_FORCE=[\w.-]+`?[,;:]?\s*/, "") : l);
      open = more => say(more);
    } else if (open !== undefined && /^[^A-Z]/.test(l)) open(l);
    else {
      open = undefined;
      say(l);
    }
  }
  const force = /TSCERT_FORCE=([\w.-]+)/;
  // The object names the force by itself or as `<name>: <what it states>`.
  const name = force.exec(target)?.[1] ?? force.exec(lines.join(" "))?.[1] ?? /^([\w.-]+)(?::\s|$)/.exec(target)?.[1];
  const on = / on (.+)$/.exec(target)?.[1];
  if (on !== undefined && !units.some(u => u.unit !== undefined)) (units[0] ??= {}).unit = on;
  const outcome = (label: string, value: string | undefined): string => {
    if (value === undefined) return "";
    const [verdict = "", ...why] = value.trim().split(/\s+/);
    return `<span class="label">${label}</span> <span class="verdict ${VERDICTS.get(verdictOf(verdict) ?? "") ?? ""}">${esc(verdict)}</span>` +
      (why.length ? ` <span class="why">${inline(why.join(" "))}</span>` : "");
  };
  const rows = units.map(u => {
    const unforced = outcome("unforced", u.unforced), forced = outcome("forced", u.forced);
    return `<div class="outcomes">${u.unit !== undefined ? `<span class="unit">${inline(u.unit)}</span>` : ""}` +
      `${unforced}${unforced && forced ? ' <span class="arrow">→</span> ' : ""}${forced}</div>`;
  });
  return `<div class="control">${name !== undefined ? `<div class="control-head"><code>--force-proposals ${esc(name)}</code></div>` : ""}` +
    statement.filter(p => p.join("").trim()).map(prose).join("") + rows.join("") + `</div>`;
}

/** The verdict a control's outcome opens with, or undefined for a value that
 * states none. */
function verdictOf(value: string): string | undefined {
  const word = /^[a-z]+/.exec(value.trim())?.[0];
  return word !== undefined && VERDICTS.has(word) ? word : undefined;
}

/** The program of an example, the span its diagnostic names marked. */
function program(e: Example): string {
  const [from, to] = e.span && e.span[1] <= e.source.length ? e.span : [e.source.length, e.source.length];
  const marked = highlight(e.source.slice(0, from)) +
    (to > from ? `<mark>${highlight(e.source.slice(from, to))}</mark>` : "") + highlight(e.source.slice(to));
  return `<pre class="code">${marked.trimEnd()}</pre>`;
}

/** An Effect line: `case   kind   old → new   reason`, three or more spaces
 * apart; ⚠ after an outcome marks it unsound. An `agreement` line names a case
 * and one of its units, `case unit`, the single pass's verdict before and
 * after, and the pipeline's verdict it is compared with, `pipeline <verdict>:
 * <reason>`. A line naming a pipeline case expands to the case's program at
 * the commit. */
function effects(lines: string[], examples: Map<string, Example>): string {
  // `control` is no kind of the review skill; records of the history use it.
  const KINDS = new Set(["positive", "negative", "gap", "control", "agreement"]);
  return `<ul class="effect">${lines.filter(l => l.trim()).map(l => {
    // A line holds a word, so `parts` gives at least one.
    const rest = parts(l);
    const field = rest.shift() ?? "";
    const first = rest[0];
    const agreement = first === "agreement";
    // An agreement line's first field is the case, then the unit.
    const [what = "", ...unitWords] = agreement ? field.split(/\s+/) : [field];
    const unit = unitWords.join(" ");
    const example = examples.get(what);
    const kind = first !== undefined && KINDS.has(first) ? rest.shift() : example?.kind;
    const next = rest[0];
    const change = next !== undefined && next.includes("→") ? rest.shift() ?? "" : "";
    const sides = change.split("→").map(x => x.trim());
    const old = sides[0] ?? "", now = sides[1] ?? "";
    const outcome = change
      ? `<span class="was${old.includes("⚠") ? " unsound" : ""}">${inline(old)}</span> <span class="arrow">→</span> <span class="now${now.includes("⚠") ? " unsound" : ""}">${inline(now)}</span>`
      : "";
    const pipeline = agreement ? /^pipeline\s+(\S+?):?(?:\s+(.*))?$/.exec(rest[0] ?? "") : null;
    if (pipeline) rest[0] = pipeline[2] ?? "";
    const verdict = pipeline?.[1];
    const reason = rest.filter(Boolean);
    const line = `<code>${esc(what)}</code>${unit ? ` <span class="unit">${esc(unit)}</span>` : ""}${kind ? ` <span class="kind ${esc(kind)}">${esc(kind)}</span>` : ""}` +
      (outcome ? ` ${outcome}` : "") +
      (verdict !== undefined ? ` <span class="pipeline">pipeline <span class="verdict ${VERDICTS.get(verdict) ?? ""}">${esc(verdict)}</span>${reason.length ? ":" : ""}</span>` : "") +
      (reason.length ? ` <span class="why">${reason.map(inline).join(" ")}</span>` : "");
    return `<li>${example ? `<details><summary>${line}</summary>${program(example)}</details>` : line}</li>`;
  }).join("")}</ul>`;
}

/** A section's heading read as a change: its kind (`Rule`), its action
 * (`added`, `modified`, `removed`, `replaced`, or none) and its target. */
export function changeHead(name: string): { kind: string; action: string; target: string } {
  const m = /^([A-Z][A-Za-z]*)(?: (added|modified|removed|replaced))?(?: \(((?:[^()]|\([^()]*\))*)\))?$/.exec(name);
  return { kind: m?.[1] ?? name, action: m?.[2] ?? "", target: m?.[3] ?? "" };
}

/** A block's Before and After versions, each dedented, or null for a block
 * with neither. */
export function versions(lines: string[]): { before: string[]; after: string[] } | null {
  if (!lines.some(l => /^(Before|After):\s*$/.test(l.trim()))) return null;
  const before: string[] = [], after: string[] = [];
  let into: string[] | undefined;
  for (const l of lines) {
    const t = l.trim();
    if (t === "Before:") into = before;
    else if (t === "After:") into = after;
    else into?.push(l);
  }
  return { before: dedent(before), after: dedent(after) };
}

export { MATH_KINDS, CODE_KINDS, PLAIN_KINDS };

/** Kinds whose blocks hold `tscert --explain` / `-d*` progressive CLI inspection output. */
export const INSPECTION_KINDS: ReadonlySet<string> = new Set(["Inspection", "Trace", "Walk"]);

/** Parse a compact count like `5.55M`, `1.69k`, `2.05G`, or `4,914,700` into a number. */
function parseCompactNumber(raw: string): number | null {
  const cleaned = raw.trim().replace(/,/g, "");
  const m = /^(\d+(?:\.\d+)?)([kMG])?$/.exec(cleaned);
  if (!m || m[1] === undefined) return null;
  const base = Number(m[1]);
  if (!Number.isFinite(base)) return null;
  const mult = m[2] === "G" ? 1e9 : m[2] === "M" ? 1e6 : m[2] === "k" ? 1e3 : 1;
  return base * mult;
}

type InspectionSummary = {
  verdict?: string;
  heartbeats?: number;
  heartbeatsText?: string;
  subtype?: string;
  graph?: string;
  stoppedAt?: string;
  visited?: string;
};

/** Extract headline metrics from an inspection excerpt for Before/After delta badges. */
function summarizeInspection(lines: readonly string[]): InspectionSummary {
  const out: InspectionSummary = {};
  for (const raw of lines) {
    const t = raw.trim();
    if (!t) continue;
    if (out.verdict === undefined) {
      const vm = /^[✓✗]\s+(verified|unverified|unsupported|exhausted|error)\b(.*)$/.exec(t);
      if (vm && vm[1] !== undefined) {
        out.verdict = vm[1];
        const hb = /([\d.,]+[kMG]?)\s+heartbeats\b/.exec(vm[2] ?? "");
        if (hb && hb[1] !== undefined) {
          const n = parseCompactNumber(hb[1]);
          if (n !== null) {
            out.heartbeats = n;
            out.heartbeatsText = hb[1];
          }
        }
      }
    }
    if (out.heartbeats === undefined) {
      const wm = /^work:\s+([\d.,]+[kMG]?)\s+hb\b/.exec(t);
      if (wm && wm[1] !== undefined) {
        const n = parseCompactNumber(wm[1]);
        if (n !== null) {
          out.heartbeats = n;
          out.heartbeatsText = wm[1];
        }
      }
    }
    if (out.subtype === undefined) {
      const smNew = /subtype\s+(\d+\s*\([^)]+\))/.exec(t);
      const smOld = /(\d+\/\d+)\s+subtype\b/.exec(t);
      if (smNew && smNew[1] !== undefined) out.subtype = smNew[1];
      else if (smOld && smOld[1] !== undefined) out.subtype = smOld[1];
    }
    if (out.graph === undefined) {
      const gmNew = /(\d+)\s+steps\s+\((\d+)×\)/.exec(t);
      const gmOld = /(\d+)\s+graphs?\s+\((\d+)\s+steps\)/.exec(t);
      if (gmNew && gmNew[1] !== undefined && gmNew[2] !== undefined) out.graph = `${gmNew[1]} (${gmNew[2]}×)`;
      else if (gmOld && gmOld[1] !== undefined && gmOld[2] !== undefined) out.graph = `${gmOld[2]} (${gmOld[1]}×)`;
    }
    const stopM = /STOPPED at (n\d+)/.exec(t) ?? /✗ STOPPED AT (n\d+):/.exec(t);
    if (stopM && stopM[1] !== undefined) out.stoppedAt = stopM[1];
    if (out.visited === undefined) {
      const visM = /\bvisited (\d+\/\d+)\b/.exec(t);
      if (visM && visM[1] !== undefined) out.visited = visM[1];
    }
  }
  return out;
}

/** Render a compact delta strip comparing Before and After inspection summaries. */
function renderInspectionDelta(before: readonly string[], after: readonly string[]): string {
  const b = summarizeInspection(before);
  const a = summarizeInspection(after);
  const chips: string[] = [];
  if (b.verdict !== undefined && a.verdict !== undefined && b.verdict !== a.verdict) {
    const cls = a.verdict === "verified" ? "ok" : "neg";
    chips.push(
      `<span class="ins-delta-chip ${cls}"><span class="ins-delta-label">verdict</span> ` +
        `${esc(b.verdict)} <span class="arrow">→</span> ${esc(a.verdict)}</span>`,
    );
  }
  if (b.stoppedAt !== undefined && a.stoppedAt === undefined && a.visited !== undefined) {
    chips.push(
      `<span class="ins-delta-chip ok"><span class="ins-delta-label">walk</span> ` +
        `STOPPED at ${esc(b.stoppedAt)} <span class="arrow">→</span> visited ${esc(a.visited)}</span>`,
    );
  } else if (b.stoppedAt === undefined && a.stoppedAt !== undefined) {
    chips.push(
      `<span class="ins-delta-chip neg"><span class="ins-delta-label">walk</span> ` +
        `visited ${esc(b.visited ?? "?")} <span class="arrow">→</span> STOPPED at ${esc(a.stoppedAt)}</span>`,
    );
  }
  if (b.heartbeats !== undefined && a.heartbeats !== undefined && b.heartbeats > 0 && b.heartbeats !== a.heartbeats) {
    const pct = ((a.heartbeats - b.heartbeats) / b.heartbeats) * 100;
    const sign = pct > 0 ? "+" : "";
    const newlyVerified = b.verdict !== undefined && b.verdict !== "verified" && a.verdict === "verified";
    const cls = pct < -1 ? "ok" : pct > 1 && !newlyVerified ? "neg" : "neutral";
    chips.push(
      `<span class="ins-delta-chip ${cls}"><span class="ins-delta-label">heartbeats</span> ` +
        `${esc(b.heartbeatsText ?? String(b.heartbeats))} <span class="arrow">→</span> ${esc(a.heartbeatsText ?? String(a.heartbeats))} ` +
        `(${sign}${pct.toFixed(1)}%)</span>`,
    );
  }
  if (b.subtype !== undefined && a.subtype !== undefined && b.subtype !== a.subtype) {
    chips.push(
      `<span class="ins-delta-chip neutral"><span class="ins-delta-label">subtype</span> ` +
        `${esc(b.subtype)} <span class="arrow">→</span> ${esc(a.subtype)}</span>`,
    );
  }
  if (b.graph !== undefined && a.graph !== undefined && b.graph !== a.graph) {
    chips.push(
      `<span class="ins-delta-chip neutral"><span class="ins-delta-label">steps (runs)</span> ` +
        `${esc(b.graph)} <span class="arrow">→</span> ${esc(a.graph)}</span>`,
    );
  }
  return chips.length ? `<div class="ins-delta">${chips.join("")}</div>` : "";
}

/** Highlight a core-calculus term (`#i`, `nK`, keywords, strings, numbers) cleanly. */
function highlightCalculusTerm(text: string): string {
  const tok = /("(?:[^"\\]|\\.)*")|(\b(?:null|undefined|true|false|new|throw|let|in|test|len|merge|sym|goto|frame|arr|view)\b)|(%(?:[A-Za-z_$][A-Za-z0-9_$]*(?:\.\d+)?|\d+)(?:@entry)?|#\d+(?::[^\s,()[\]{}]+)?|\b[nv]\d+(?:@entry)?\b)|(-?\b\d+(?:\.\d+)?n?\b)/g;
  let out = "";
  let last = 0;
  for (const m of text.matchAll(tok)) {
    const idx = m.index ?? 0;
    if (idx > last) out += esc(text.slice(last, idx));
    const [full, str, kw, slot, num] = m;
    if (str !== undefined) out += `<span class="tk-s">${esc(full)}</span>`;
    else if (kw !== undefined) out += `<span class="tk-k">${esc(full)}</span>`;
    else if (slot !== undefined) out += `<span class="ins-slot">${esc(full)}</span>`;
    else if (num !== undefined) out += `<span class="tk-n">${esc(full)}</span>`;
    else out += esc(full);
    last = idx + full.length;
  }
  if (last < text.length) out += esc(text.slice(last));
  return out;
}

const WORK_COL_TOOLTIPS: Readonly<Record<string, string>> = {
  unit: "Verification unit (SCC leader function or module init)",
  heartbeats: "Deterministic Lean runtime heartbeats (0% variance across runs)",
  "steps (runs)": "CFG node visits across SinglePass graph runs (e.g. 22 (1×))",
  graph: "CFG node visits / SinglePass graph runs",
  "subtype (core, fast%)": "Total subtype queries S <: T, how many entered the recursive core solver (core), and % resolved on the fast path (fast%) — not a pass/fail rate",
  "subtype (ratio)": "Core solver invocations / total subtype queries (fast-path miss ratio, not a pass/fail rate)",
  narrow: "Union-narrowing slice operations",
  prop: "Proposal / settling passes",
  elab: "Elaboration runs",
  rows: "Published RowTable rows",
  bytesIn: "Serialized unit input bytes",
  mode: "Execution mode (inspected, executed, replayed)",
};

/** Render an aligned `UnitWork` table emitted by `-dwork` into a real HTML `<table>`. */
function renderWorkTable(rows: readonly string[]): string {
  if (rows.length === 0) return "";
  const splitRow = (line: string): string[] => line.trim().split(/\s{2,}/);
  const head = splitRow(rows[0] ?? "");
  const body = rows.slice(1).map(splitRow);
  const isNumCol = (j: number): boolean => j > 0 && j < head.length - 1;
  const ths = head
    .map((h, j) => {
      const tip = WORK_COL_TOOLTIPS[h];
      const titleAttr = tip !== undefined ? ` title="${esc(tip)}"` : "";
      return `<th${isNumCol(j) ? ' class="num"' : ""}${titleAttr}>${esc(h)}</th>`;
    })
    .join("");
  const trs = body
    .map((cells) => {
      const total = (cells[0] ?? "") === "TOTAL";
      const tds = head
        .map((_, j) => {
          const val = cells[j] ?? "";
          return `<td${isNumCol(j) ? ' class="num"' : ""}>${j === 0 ? `<code>${esc(val)}</code>` : esc(val)}</td>`;
        })
        .join("");
      return `<tr${total ? ' class="ins-total"' : ""}>${tds}</tr>`;
    })
    .join("");
  return `<div class="table-wrap"><table class="ins-work-table"><thead><tr>${ths}</tr></thead><tbody>${trs}</tbody></table></div>`;
}

/** Format a single inspection line inside its current panel context. */
function formatInspectionLine(line: string, panelKind: string, diffCls: string): string {
  const t = line.trim();
  const wrap = (cls: string, inner: string): string => `<div class="${cls}${diffCls ? ` ${diffCls}` : ""}">${inner}</div>`;
  if (!t) return "";
  if (t === "…" || t === "...") return wrap("ins-elide", "⋯ unchanged nodes elided ⋯");

  // 1. Top verdict banner: `✓ verified  file.ts (2 units, 5.55M heartbeats, 460 ms CPU)`
  const banner = /^([✓✗])\s+(verified|unverified|unsupported|exhausted|error)\s+(\S+)(?:\s+\(([^)]+)\))?(.*)$/.exec(t);
  if (banner && banner[1] !== undefined && banner[2] !== undefined && banner[3] !== undefined) {
    const ok = banner[2] === "verified";
    const stats = (banner[4] ?? "")
      .split(",")
      .map((s) => s.trim())
      .filter(Boolean)
      .map((s) => `<span class="ins-metric">${esc(s)}</span>`)
      .join("");
    const tail = (banner[5] ?? "").trim();
    return wrap(
      `ins-banner ${ok ? "ok" : "fail"}`,
      `<span class="pill ${ok ? "ok" : "neg"}">${esc(banner[1])} ${esc(banner[2])}</span>` +
        `<code class="ins-file">${esc(banner[3])}</code>` +
        (stats ? `<span class="ins-metrics">${stats}</span>` : "") +
        (tail ? `<span class="ins-tail">${esc(tail)}</span>` : ""),
    );
  }

  // 2. Unit summary row: `✓ moveTo@569  [verified]  certified ...  ensures: ...  depends: ...`
  const unitRow = /^([✓✗])\s+(\S+)\s+\[(verified|unverified|exhausted|error|refused)\](.*)$/.exec(t);
  if (unitRow && unitRow[1] !== undefined && unitRow[2] !== undefined && unitRow[3] !== undefined) {
    const ok = unitRow[3] === "verified";
    let rest = (unitRow[4] ?? "").trim();
    let depsHtml = "";
    const depIdx = rest.indexOf("  depends:");
    if (depIdx >= 0) {
      const deps = rest
        .slice(depIdx + "  depends:".length)
        .trim()
        .split(/,\s*/)
        .filter(Boolean);
      depsHtml = `<span class="ins-meta-tag">depends:</span> ${deps.map((d) => `<span class="unit">${esc(d)}</span>`).join(" ")}`;
      rest = rest.slice(0, depIdx).trim();
    }
    let ensHtml = "";
    const ensIdx = rest.indexOf("  ensures:");
    if (ensIdx >= 0) {
      const ens = rest.slice(ensIdx + "  ensures:".length).trim();
      ensHtml = `<span class="ins-meta-tag">ensures:</span> <code class="ins-ens">${esc(ens)}</code>`;
      rest = rest.slice(0, ensIdx).trim();
    }
    let certHtml = "";
    const certM = /^(certified|sameFile|stated|ordinary)\b(.*)$/.exec(rest);
    if (certM && certM[1] !== undefined) {
      const cCls = certM[1] === "certified" ? "ok" : "gap";
      certHtml = `<span class="ins-chip ${cCls}">${esc(certM[1])}</span>`;
      rest = (certM[2] ?? "").trim();
    }
    return wrap(
      "ins-unit",
      `<span class="ins-mark ${ok ? "ok" : "fail"}">${esc(unitRow[1])}</span>` +
        `<span class="unit">${esc(unitRow[2])}</span>` +
        `<span class="verdict ${ok ? "ok" : "principled"}">[${esc(unitRow[3])}]</span>` +
        certHtml +
        (rest ? `<span class="ins-eff-text">${highlightCalculusTerm(rest)}</span>` : "") +
        (ensHtml ? `<span class="ins-inline-meta">${ensHtml}</span>` : "") +
        (depsHtml ? `<span class="ins-inline-meta">${depsHtml}</span>` : ""),
    );
  }

  // 3. Unit summary work / reason sublines
  if (t.startsWith("work:")) {
    return wrap("ins-sub ins-work-line", `<span class="ins-k">work</span><span class="ins-v">${esc(t.slice(5).trim())}</span>`);
  }
  if (t.startsWith("reason:")) {
    return wrap("ins-sub ins-reason", `<span class="ins-k">reason</span><span class="ins-v">${esc(t.slice(7).trim())}</span>`);
  }

  // 4. Refusal stop line: `✗ STOPPED AT n4: reason`
  const stopLine = /^✗\s+STOPPED AT\s+(n\d+):\s*(.*)$/.exec(t);
  if (stopLine && stopLine[1] !== undefined) {
    return wrap(
      "ins-stop",
      `<span class="ins-stop-badge">✗ STOPPED AT ${esc(stopLine[1])}</span> <span class="ins-stop-why">${esc(stopLine[2] ?? "")}</span>`,
    );
  }

  // 5. Legend line
  if (t.startsWith("legend:")) {
    return wrap("ins-legend", inline(t));
  }

  // 6. Function signature header: `function kindOf@362  (...) => ...`
  const fnHead = /^function\s+(\S+)\s+(.*)$/.exec(t);
  if (fnHead && fnHead[1] !== undefined) {
    return wrap(
      "ins-fn-head",
      `<span class="ins-k">function</span> <span class="unit">${esc(fnHead[1])}</span> ` +
        `<code class="ins-sig">${highlight(fnHead[2] ?? "")}</code>`,
    );
  }

  // 7. Function / unit metadata lines: `effect:`, `requires:`, `ensures:`, `guard:`
  const fnMeta = /^(effect|requires|ensures|guard):\s+(.*)$/.exec(t);
  if (fnMeta && fnMeta[1] !== undefined) {
    return wrap(
      "ins-fn-meta",
      `<span class="ins-k">${esc(fnMeta[1])}</span><span class="ins-v">${highlightCalculusTerm(fnMeta[2] ?? "")}</span>`,
    );
  }

  // 8. Graph / unit sub-headers: `body kindOf  (entry n15, 16 nodes; visited 16/16)`, `closure #0 ...`, `unit pairAt@740  [verified]`
  const graphHead = /^(body\s+\S+|closure\s+#\d+\s+\([^)]+\))\s+\(([^)]+)\)$/.exec(t);
  if (graphHead && graphHead[1] !== undefined && graphHead[2] !== undefined) {
    const info = graphHead[2];
    const hasStop = info.includes("STOPPED");
    return wrap(
      "ins-graph-head",
      `<span class="ins-graph-name">${esc(graphHead[1])}</span> ` +
        `<span class="ins-chip ${hasStop ? "neg" : "neutral"}">${esc(info)}</span>`,
    );
  }
  const effUnitHead = /^unit\s+(\S+)\s+\[(verified|refused)\]$/.exec(t);
  if (effUnitHead && effUnitHead[1] !== undefined && effUnitHead[2] !== undefined) {
    const ok = effUnitHead[2] === "verified";
    return wrap(
      "ins-graph-head",
      `<span class="ins-k">unit</span> <span class="unit">${esc(effUnitHead[1])}</span> ` +
        `<span class="pill ${ok ? "ok" : "neg"}">${esc(effUnitHead[2])}</span>`,
    );
  }

  // 9. Published interface & callee assumptions (`-deffects`)
  const pubFn = /^pub fn\s+(\S+)\s+\[([^\]]+)\]:\s*(.*)$/.exec(t);
  if (pubFn && pubFn[1] !== undefined && pubFn[2] !== undefined) {
    const cert = pubFn[2].startsWith("certified");
    return wrap(
      "ins-eff-row",
      `<span class="ins-k">pub fn</span> <code>${esc(pubFn[1])}</code> ` +
        `<span class="ins-chip ${cert ? "ok" : "gap"}">${esc(pubFn[2])}</span> ` +
        `<span class="ins-eff-text">${highlightCalculusTerm(pubFn[3] ?? "")}</span>`,
    );
  }
  const pubBind = /^pub binding\s+(\S+)\s+\[([^\]]+)\]$/.exec(t);
  if (pubBind && pubBind[1] !== undefined && pubBind[2] !== undefined) {
    return wrap(
      "ins-eff-row",
      `<span class="ins-k">pub binding</span> <code>${esc(pubBind[1])}</code> <span class="ins-chip neutral">${esc(pubBind[2])}</span>`,
    );
  }
  if (t === "callee assumptions:" || t === "published interface: (none)") {
    return wrap("ins-subhead", esc(t));
  }
  const calleeRow = /^•\s+(\S+)(?:\s+\(([^)]+)\))?\s+\[([^\]]+)\]:\s*(.*)$/.exec(t);
  if (calleeRow && calleeRow[1] !== undefined && calleeRow[3] !== undefined) {
    const cert = calleeRow[3].startsWith("certified");
    return wrap(
      "ins-callee",
      `<span class="ins-bullet">•</span> <code>${esc(calleeRow[1])}</code>` +
        (calleeRow[2] !== undefined ? ` <span class="unit">${esc(calleeRow[2])}</span>` : "") +
        ` <span class="ins-chip ${cert ? "ok" : "run"}">${esc(calleeRow[3])}</span> ` +
        `<span class="ins-eff-text">${highlightCalculusTerm(calleeRow[4] ?? "")}</span>`,
    );
  }

  // 10a. SSA assembly phi block header: `n0(v4:i, v5:n, …):`
  const phiHead = /^([▸✗·])?\s*(n\d+)(\([^)]*\)):$/.exec(t);
  if (phiHead && phiHead[2] !== undefined && phiHead[3] !== undefined) {
    const marker = phiHead[1] ?? "";
    const nodeCls = marker === "✗" ? "ins-node stopped" : marker === "▸" ? "ins-node entry" : marker === "·" ? "ins-node unvisited" : "ins-node";
    return wrap(
      nodeCls,
      `<span class="ins-nmark">${esc(marker || " ")}</span>` +
        `<span class="ins-nid">${esc(phiHead[2])}</span>` +
        `<span class="ins-term">${highlightCalculusTerm(phiHead[3])}:</span>`,
    );
  }

  // 10b. Lowered core calculus node (raw `--raw-slots` or legacy excerpts)
  const calcNode = /^([▸✗·])?\s*(n\d+)\s+(.*?)\s{3}\[((?:[^[\]]|\[[^[\]]*\])+)\](.*)$/.exec(t);
  if (calcNode && calcNode[2] !== undefined && calcNode[3] !== undefined && calcNode[4] !== undefined) {
    const marker = calcNode[1] ?? "";
    const nid = calcNode[2];
    const termPart = calcNode[3];
    const cont = calcNode[4];
    let tail = (calcNode[5] ?? "").trim();

    // Split optional trailing `[line 8: source snippet]` (or legacy `[L8: ...]`)
    let locHtml = "";
    const locM = /^(.*?)\s*\[((?:line |L)\d+:\s*(?:[^[\]]|\[[^[\]]*\])+)\]$/.exec(tail);
    if (locM && locM[2] !== undefined) {
      tail = (locM[1] ?? "").trim();
      const colon = locM[2].indexOf(":");
      const ln = locM[2].slice(0, colon);
      const snip = locM[2].slice(colon + 1).trim();
      locHtml = `<span class="ins-loc"><span class="ins-line">${esc(ln)}</span> <code>${highlight(snip)}</code></span>`;
    }
    // Split optional `(role)`
    let roleHtml = "";
    const roleM = /^(.*?)\s*\(([a-z-]+)\)$/.exec(tail);
    if (roleM && roleM[2] !== undefined) {
      tail = (roleM[1] ?? "").trim();
      roleHtml = `<span class="ins-role">${esc(roleM[2])}</span>`;
    }
    // Split optional `throws ... → nH`
    const throwHtml = tail ? `<span class="ins-chip neg">${esc(tail)}</span>` : "";

    // Split optional `: ResultType` from `termPart` (avoid splitting `:` inside `? a : b` or `{ k: v }`)
    let termHtml = highlightCalculusTerm(termPart);
    const tySep = termPart.indexOf(" : ");
    if (tySep > 0 && !termPart.slice(0, tySep).includes("?")) {
      const expr = termPart.slice(0, tySep);
      const ty = termPart.slice(tySep + 3);
      termHtml = `${highlightCalculusTerm(expr)} <span class="ins-ty-colon">:</span> <span class="ins-ty">${highlight(ty)}</span>`;
    }

    const nodeCls = marker === "✗" ? "ins-node stopped" : marker === "▸" ? "ins-node entry" : marker === "·" ? "ins-node unvisited" : "ins-node";
    return wrap(
      nodeCls,
      `<span class="ins-nmark">${esc(marker || " ")}</span>` +
        `<span class="ins-nid">${esc(nid)}</span>` +
        `<span class="ins-term">${termHtml}</span>` +
        `<span class="ins-cont">${esc(cont)}</span>` +
        throwHtml +
        roleHtml +
        locHtml,
    );
  }

  // 10c. SSA assembly calculus node: `▸ n1:  v1 = "hello, " : "hello, "   → n0  [line 2: ...]`
  const ssaNode = /^([▸✗·])?\s*(n\d+):\s+(.*)$/.exec(t);
  if (ssaNode && ssaNode[2] !== undefined && ssaNode[3] !== undefined) {
    const marker = ssaNode[1] ?? "";
    const nid = ssaNode[2];
    let body = ssaNode[3];
    let locHtml = "";
    const locM = /^(.*?)\s*\[((?:line |L)\d+:\s*(?:[^[\]]|\[[^[\]]*\])+)\]$/.exec(body);
    if (locM && locM[2] !== undefined) {
      body = (locM[1] ?? "").trim();
      const colon = locM[2].indexOf(":");
      const ln = locM[2].slice(0, colon);
      const snip = locM[2].slice(colon + 1).trim();
      locHtml = `<span class="ins-loc"><span class="ins-line">${esc(ln)}</span> <code>${highlight(snip)}</code></span>`;
    }
    let roleHtml = "";
    const roleM = /^(.*?)\s*\(([a-z-]+)\)$/.exec(body);
    if (roleM && roleM[2] !== undefined) {
      body = (roleM[1] ?? "").trim();
      roleHtml = `<span class="ins-role">${esc(roleM[2])}</span>`;
    }
    let throwHtml = "";
    const thrM = /^(.*?)\s{2,}(throws\s+.*?→\s+n\d+(?:\([^)]*\))?)$/.exec(body);
    if (thrM && thrM[2] !== undefined) {
      body = (thrM[1] ?? "").trim();
      throwHtml = `<span class="ins-chip neg">${esc(thrM[2])}</span>`;
    }
    let contHtml = "";
    const jmpM = /^(.*?)\s{3}(→\s+n\d+(?:\([^)]*\))?)$/.exec(body);
    if (jmpM && jmpM[2] !== undefined) {
      body = (jmpM[1] ?? "").trim();
      contHtml = `<span class="ins-cont">${esc(jmpM[2])}</span>`;
    }
    const nodeCls = marker === "✗" ? "ins-node stopped" : marker === "▸" ? "ins-node entry" : marker === "·" ? "ins-node unvisited" : "ins-node";
    return wrap(
      nodeCls,
      `<span class="ins-nmark">${esc(marker || " ")}</span>` +
        `<span class="ins-nid">${esc(nid)}:</span>` +
        `<span class="ins-term">${highlightCalculusTerm(body)}</span>` +
        contHtml +
        throwHtml +
        roleHtml +
        locHtml,
    );
  }

  // 11. Lowering CFG node (`-dlowering`): `▸ n0  branch  yes → n1, no → n2  (line 8)`
  if (panelKind === "lowering") {
    const lowHead = /^([^(]+?)\s+\((entry n\d+,\s*\d+\s*nodes)\)(?:\s+cells:\s*(.*))?$/.exec(t);
    if (lowHead && lowHead[1] !== undefined && lowHead[2] !== undefined) {
      return wrap(
        "ins-graph-head",
        `<code class="ins-sig">${highlight(lowHead[1].trim())}</code> <span class="ins-chip neutral">${esc(lowHead[2])}</span>` +
          (lowHead[3] !== undefined ? ` <span class="ins-chip run">cells: ${esc(lowHead[3])}</span>` : ""),
      );
    }
    const lowNode = /^([▸ ])?\s*(n\d+)\s+([A-Za-z]+)(?:\s+(.*))?$/.exec(t);
    if (lowNode && lowNode[2] !== undefined && lowNode[3] !== undefined) {
      let rest = (lowNode[4] ?? "").trim();
      let locHtml = "";
      const locM = /^(.*?)\s*\[((?:line |L)\d+:\s*(?:[^[\]]|\[[^[\]]*\])+)\]$/.exec(rest);
      const parenLoc = locM === null ? /^(.*?)\s*\((line \d+)\)$/.exec(rest) : null;
      if (locM && locM[2] !== undefined) {
        rest = (locM[1] ?? "").trim();
        const colon = locM[2].indexOf(":");
        locHtml = `<span class="ins-loc"><span class="ins-line">${esc(locM[2].slice(0, colon))}</span> <code>${highlight(locM[2].slice(colon + 1).trim())}</code></span>`;
      } else if (parenLoc && parenLoc[2] !== undefined) {
        rest = (parenLoc[1] ?? "").trim();
        locHtml = `<span class="ins-loc"><span class="ins-line">${esc(parenLoc[2])}</span></span>`;
      }
      const isEntry = lowNode[1] === "▸";
      return wrap(
        isEntry ? "ins-node entry" : "ins-node",
        `<span class="ins-nmark">${isEntry ? "▸" : " "}</span>` +
          `<span class="ins-nid">${esc(lowNode[2])}</span>` +
          `<span class="ins-chip run">${esc(lowNode[3])}</span>` +
          `<span class="ins-cont">${esc(rest)}</span>` +
          locHtml,
      );
    }
    // Operand evaluation plan line
    const indent = /^ */.exec(line)?.[0].length ?? 0;
    const pad = Math.max(0, Math.min(8, Math.floor((indent - 6) / 2)));
    return wrap(`ins-plan pad-${pad}`, highlightCalculusTerm(t));
  }

  // 12. Node sub-details: slots / reads / names / assert / facts / + / - / ⇒ / edge
  const detailMeta = /^(slots|reads|names|assert):\s+(.*)$/.exec(t);
  if (detailMeta && detailMeta[1] !== undefined && detailMeta[2] !== undefined) {
    const k = detailMeta[1];
    return wrap(
      `ins-detail ins-detail-${k}`,
      `<span class="ins-k">${esc(k)}</span><span class="ins-v">${highlightCalculusTerm(detailMeta[2])}</span>`,
    );
  }
  if (t.startsWith("⇒ ")) {
    return wrap("ins-impl", `<span class="ins-impl-arrow">⇒</span> <span>${highlightCalculusTerm(t.slice(2))}</span>`);
  }
  const factsHead = /^facts:\s+(\d+\s+active)\s+\((\+\d+)\s+(-\d+)\)$/.exec(t);
  if (factsHead && factsHead[1] !== undefined && factsHead[2] !== undefined && factsHead[3] !== undefined) {
    return wrap(
      "ins-facts-head",
      `<span class="ins-k">facts</span> <span>${esc(factsHead[1])}</span> ` +
        `<span class="ins-fcount add">${esc(factsHead[2])}</span> <span class="ins-fcount drop">${esc(factsHead[3])}</span>`,
    );
  }
  const factLine = /^([+-])\s+(?:\[([a-z]+)\]\s+)?(.*)$/.exec(t);
  if (factLine && factLine[1] !== undefined && factLine[3] !== undefined) {
    const add = factLine[1] === "+";
    const kindChip = factLine[2] !== undefined ? `<span class="ins-fkind">${esc(factLine[2])}</span> ` : "";
    return wrap(
      `ins-fact ${add ? "add" : "drop"}`,
      `<span class="ins-fsign">${esc(factLine[1])}</span> ${kindChip}<span>${highlightCalculusTerm(factLine[3])}</span>`,
    );
  }
  const edgeLine = /^edge\s+→\s+(n\d+(?:\([^)]*\)|\[[^\]]*\])?|\S+)\s+(.*)$/.exec(t);
  if (edgeLine && edgeLine[1] !== undefined && edgeLine[2] !== undefined) {
    const pruned = edgeLine[2].includes("pruned");
    return wrap(
      `ins-edge${pruned ? " pruned" : ""}`,
      `<span class="ins-k">edge</span> <span class="ins-cont">→ ${esc(edgeLine[1])}</span> ` +
        (pruned ? `<span class="ins-chip gap">${esc(edgeLine[2])}</span>` : `<span>${highlightCalculusTerm(edgeLine[2])}</span>`),
    );
  }
  if (t === "(not visited)") {
    return wrap("ins-detail ins-unvis-note", "(not visited)");
  }
  if (panelKind === "contracts") {
    return wrap("ins-contract-line", esc(line));
  }
  return wrap("ins-raw", highlightCalculusTerm(t));
}

/** Render a complete CLI inspection excerpt (`--explain`, `-dlowering`, `-dcalculus`,
 * `-dfacts`, `-deffects`, `-dwork`, `-dcontracts`) as structured HTML panels. */
export function renderInspection(lines: readonly string[], mark: "add" | "del" | "" = "", other: readonly string[] = []): string {
  const otherTrimmed = new Set(other.map((l) => l.trim()).filter(Boolean));
  const diffFor = (line: string): string => {
    const t = line.trim();
    if (!mark || !t || t.startsWith("── ") || t.startsWith("legend:") || t === "…" || t === "...") return "";
    return otherTrimmed.has(t) ? "" : mark === "add" ? "ins-diff-add" : "ins-diff-del";
  };

  type Panel = { title: string | null; kind: string; lines: string[] };
  const panels: Panel[] = [];
  let cur: Panel = { title: null, kind: "summary", lines: [] };
  panels.push(cur);

  for (const line of lines) {
    const sec = /^──\s+(.*?)\s+──$/.exec(line.trim());
    if (sec && sec[1] !== undefined) {
      const title = sec[1];
      const kind = title.startsWith("lowering")
        ? "lowering"
        : title.startsWith("deterministic work")
          ? "work"
          : title.startsWith("effects")
            ? "effects"
            : title.startsWith("external contracts")
              ? "contracts"
              : "calculus";
      cur = { title, kind, lines: [] };
      panels.push(cur);
    } else {
      cur.lines.push(line);
    }
  }

  const renderedPanels = panels
    .filter((p) => p.title !== null || p.lines.some((l) => l.trim() !== ""))
    .map((p) => {
      const headHtml = p.title !== null ? `<div class="ins-panel-head">${inline(p.title)}</div>` : "";
      if (p.kind === "work") {
        const prefix: string[] = [];
        const tableRows: string[] = [];
        let inTable = false;
        for (const l of p.lines) {
          const t = l.trim();
          if (!t) continue;
          if (!inTable && /^unit\s{2,}heartbeats\b/.test(t)) {
            inTable = true;
            tableRows.push(l);
          } else if (inTable) {
            tableRows.push(l);
          } else {
            prefix.push(formatInspectionLine(l, p.kind, diffFor(l)));
          }
        }
        return `<div class="ins-panel work">${headHtml}${prefix.join("")}${renderWorkTable(tableRows)}</div>`;
      }
      const bodyHtml = p.lines.map((l) => formatInspectionLine(l, p.kind, diffFor(l))).filter(Boolean).join("");
      return `<div class="ins-panel ${p.kind}">${headHtml}${bodyHtml}</div>`;
    });

  return `<div class="inspection">${renderedPanels.join("")}</div>`;
}

/** Resolve an optional pipeline case named in an `Inspection (...)` heading. */
function inspectionExample(target: string, examples: Map<string, Example>): { name: string; example: Example } | null {
  const token = target.trim().split(/\s+/)[0] ?? "";
  const cleaned = token
    .replace(/^pipeline\/examples\//, "")
    .replace(/#.*$/, "")
    .replace(/\.ts$/, "");
  const ex = examples.get(cleaned);
  return ex !== undefined ? { name: cleaned, example: ex } : null;
}

function section(s: Section, examples: Map<string, Example> = new Map()): string {
  const { kind, action, target } = changeHead(s.name);
  const lines = dedent(s.block);
  const head = s.name
    ? `<h4 class="change">${action ? `<span class="act ${action}">${action}</span>` : ""}${esc(kind)}${target && !CODE_KINDS.has(kind) ? ` <span class="target">${inline(target)}</span>` : ""}</h4>`
    : "";
  const text = s.text.length ? `<p>${inline(s.text.join(" "))}</p>` : "";
  if (!lines.length) return head + text;
  if (kind === "Effect") return head + text + effects(lines, examples);
  const split = versions(lines);
  const isInspection = INSPECTION_KINDS.has(kind);
  const srcToggle = isInspection
    ? (() => {
        const hit = inspectionExample(target, examples);
        return hit !== null
          ? `<details class="ins-src"><summary>Source: <code>pipeline/examples/${esc(hit.name)}.ts</code></summary>${program(hit.example)}</details>`
          : "";
      })()
    : "";
  const draw = (body: string[], mark: "add" | "del" | "" = "", other: string[] = []): string =>
    isInspection ? renderInspection(body, mark, other)
    : kind === "Lowering" ? lowering(body) : kind === "Proposal" ? proposal(body) : kind === "Check" ? check(body)
    : kind === "Control" ? control(body, target) : MATH_KINDS.has(kind) ? rules(body, kind) : CODE_KINDS.has(kind) ? codeBlock(body, mark, other)
    : PLAIN_KINDS.has(kind) ? `<pre class="code">${body.map(l => `<span class="ln">${esc(l) || " "}</span>`).join("")}</pre>`
    : `<div class="prose">${body.join("\n").split(/\n\s*\n/).map(p => `<p>${inline(p.replace(/\s+/g, " ").trim())}</p>`).join("")}</div>`;
  if (!split) return head + text + srcToggle + draw(lines);
  const b = split.before, a = split.after;
  const delta = isInspection && b.length && a.length ? renderInspectionDelta(b, a) : "";
  const maxLen = Math.max(0, ...b.map((l) => l.length), ...a.map((l) => l.length));
  const versionsCls = isInspection && maxLen > 72 ? "versions stacked" : "versions";
  return head + text + srcToggle + delta + `<div class="${versionsCls}">` +
    (b.length ? `<figure><figcaption>Before</figcaption>${draw(b, "del", a)}</figure>` : "") +
    (a.length ? `<figure><figcaption>After</figcaption>${draw(a, "add", b)}</figure>` : "") + `</div>`;
}

function card(r: CommitRecord): string {
  const outcome = r.trailers.get("Outcome") ?? "";
  const out: string[] = [
    `<article class="card" id="c-${r.sha}"><header><div><div class="sha">${r.sha} · ${esc(r.author)}</div>` +
    `<h3>${inline(r.subject)}</h3></div>` +
    (outcome ? `<span class="pill ${OUTCOMES.get(outcome) ?? "neutral"}">${esc(outcome)}</span>` : "") + `</header>`,
  ];
  const units = words(r, "Units");
  if (units.length) out.push(`<div class="units">${units.map(u => `<span>${esc(u)}</span>`).join("")}</div>`);
  for (const s of r.sections) out.push(section(s, r.examples));
  const facts = FACTS.flatMap(k => {
    const v = r.trailers.get(k);
    if (v === undefined) return [];
    const shown =
      k === "Parts" ? v.split(/\s+/).map(p => `<span class="chip${/semantics|trust|wire/.test(p) ? " strong" : ""}">${esc(p)}</span>`).join(" ")
      : k === "Tests" && /(^|\s)([+-]|forged:|forced:)/.test(v) ? tests(v)
      : k === "Trust" ? `<span class="${v === "none" ? "none" : "trust"}">${esc(v)}</span>`
      : inline(v.replace(/; /g, " · "));
    return [`<dt>${k}</dt><dd>${shown}</dd>`];
  });
  if (facts.length) out.push(`<dl class="facts">${facts.join("")}</dl>`);
  const total = r.stat.at(-1);
  if (total !== undefined) {
    out.push(`<details><summary>${esc(total.trim())}</summary><pre class="code">${esc(r.stat.slice(0, -1).join("\n"))}</pre></details>`);
  }
  if (r.coauthors.length) out.push(`<div class="sha">${esc(r.coauthors.join(" · "))}</div>`);
  out.push("</article>");
  return out.join("\n");
}


function summary(groups: Group[]): string {
  const ranges = groups.filter(g => g.range);
  if (!ranges.length) return "";
  const items = ranges.map(g => {
    const count = (o: string) => g.records.filter(r => r.trailers.get("Outcome") === o).flatMap(r => words(r, "Units")).length;
    const units = ["verified", "refused", "gap"].map(o => [o, count(o)] as const).filter(([, n]) => n).map(([o, n]) => `${n} ${o}`).join(", ");
    const list = (key: string, skip: string = ""): string[] => [...new Set(g.records.map(r => r.trailers.get(key) ?? "").filter(v => v && v !== skip))];
    const parts = [...new Set(g.records.flatMap(r => words(r, "Parts")))];
    const changes = new Map<string, number>();
    for (const r of g.records) for (const s of r.sections) {
      const { kind, action } = changeHead(s.name);
      if (action) changes.set(kind, (changes.get(kind) ?? 0) + 1);
    }
    const agreements = g.records.flatMap(r => r.sections.filter(s => s.name === "Effect").flatMap(s => s.block))
      .filter(l => l.trim().split(/\s{3,}/)[1] === "agreement").length;
    const facts = [
      `${g.records.length} commit${g.records.length === 1 ? "" : "s"}${units ? `, units ${units}` : ""}`,
      ...(changes.size ? [`changes: ${[...changes].map(([k, n]) => `${n} ${esc(k)}`).join(", ")}`] : []),
      ...(agreements ? [`agreement lines: ${agreements}`] : []),
      `parts: ${parts.map(p => `<span class="chip${/semantics|trust|wire/.test(p) ? " strong" : ""}">${esc(p)}</span>`).join(" ")}`,
      ...list("Trust", "none").map(t => `new trust: <span class="trust">${esc(t)}</span>`),
      ...list("Wire").map(w => `wire: ${inline(w)}`),
      ...list("Depends").map(d => `depends on: ${inline(d)}`),
    ];
    return `<li><a href="#g-${esc(g.name)}"><code>${esc(g.range ?? g.name)}</code></a><ul>${facts.map(f => `<li>${f}</li>`).join("")}</ul></li>`;
  });
  const owners = new Map<string, string[]>();
  for (const g of ranges) for (const f of g.files) owners.set(f, [...(owners.get(f) ?? []), g.name]);
  const groupsOf = (f: string): string[] => owners.get(f) ?? [];
  // Ordered as the text `file,group,…`.
  const order = (f: string): string => `${f},${groupsOf(f).join(",")}`;
  const shared = [...owners.keys()].filter(f => groupsOf(f).length > 1)
    .sort((a, b) => (order(a) < order(b) ? -1 : order(a) > order(b) ? 1 : 0));
  return `<section><h2>Branches</h2><ul class="summary">${items.join("")}</ul>` +
    (shared.length ? `<h4>Files changed by more than one branch</h4><ul class="summary">${shared.map(f => `<li><code>${esc(f)}</code>: ${groupsOf(f).map(esc).join(", ")}</li>`).join("")}</ul>` : "") +
    `</section>`;
}

export const CSS: string = `
:root { ${cssVariables(LIGHT)};
  --display:${FONTS.display}; --body:${FONTS.body}; --mono:${FONTS.mono}; --math:${FONTS.math}; }
@media (prefers-color-scheme: dark) { :root:not([data-theme="light"]) { ${cssVariables(DARK)}; color-scheme:dark } }
:root[data-theme="dark"] { ${cssVariables(DARK)}; color-scheme:dark }
* { box-sizing:border-box } body { margin:0; background:var(--bg); color:var(--ink); font:15px/1.6 var(--body) }
main { max-width:900px; margin:0 auto; padding-inline:20px; padding-block:32px 64px; display:flex; flex-direction:column; gap:22px }
h1 { font:600 32px/1.15 var(--display); margin:0 } h2 { font:600 22px/1.2 var(--display); margin:12px 0 8px; padding-top:12px; border-top:2px solid var(--ink) }
h3 { font:600 19px/1.3 var(--display); margin:2px 0 0; text-wrap:balance }
h4 { font:600 11px/1 var(--body); letter-spacing:.08em; text-transform:uppercase; color:var(--muted); margin:12px 0 4px }
p { margin:2px 0; max-width:72ch } .lede { color:var(--muted) }
code { font:13px/1.5 var(--mono); background:var(--code-bg); padding:1px 4px; border-radius:3px }
pre { margin:4px 0; padding:12px 14px; border-radius:6px; overflow-x:auto }
pre.code { font:13px/1.55 var(--mono); background:var(--code-bg) }
.rules { display:flex; flex-direction:column; gap:14px; background:var(--math-bg); border-left:3px solid var(--accent); border-radius:6px; padding:14px 18px; overflow-x:auto; font:16px/1.6 var(--math) }
.rules sub, .rules sup { font-size:.72em; line-height:0 }
.formulas { display:flex; flex-direction:column; gap:4px }
.formulas .row { display:flex; flex-wrap:wrap; gap:4px 28px } .formulas .row.cont { padding-left:2em }
.infer { display:flex; align-items:center; gap:12px }
.frac { display:inline-flex; flex-direction:column; align-items:center; min-width:0 }
.premises { display:flex; flex-wrap:wrap; justify-content:center; gap:4px 26px; padding:0 6px 3px }
.bar { align-self:stretch; border-top:1.5px solid var(--ink) }
.conclusion { padding:3px 6px 0; text-align:center }
.rule-name { font:15px/1 var(--math); font-variant:small-caps; letter-spacing:.02em; color:var(--accent); white-space:nowrap }
.card { background:var(--surface); border:1px solid var(--rule); border-radius:8px; padding:20px 22px; display:flex; flex-direction:column; gap:6px; min-width:0 }
.card > header { display:flex; justify-content:space-between; gap:12px; align-items:flex-start }
.sha { font:12px/1.4 var(--mono); color:var(--muted) }
.pill { font:600 11px/1 var(--body); letter-spacing:.06em; text-transform:uppercase; padding:6px 9px; border-radius:99px; white-space:nowrap }
.pill.ok { color:var(--ok); background:var(--ok-bg) } .pill.principled { color:var(--principled); background:var(--principled-bg) }
.pill.gap { color:var(--gap); background:var(--gap-bg) } .pill.neutral { color:var(--neutral); background:var(--neutral-bg) }
.units { display:flex; flex-wrap:wrap; gap:6px } .units span { font:12px/1 var(--mono); border:1px solid var(--rule); border-radius:4px; padding:5px 7px }
dl.facts { display:grid; grid-template-columns:max-content minmax(0,1fr); gap:6px 16px; margin:12px 0 0; padding-top:12px; border-top:1px solid var(--rule); font-size:13.5px }
dt { font:600 11px/1.9 var(--body); letter-spacing:.06em; text-transform:uppercase; color:var(--muted) }
dd { margin:0; min-width:0; display:flex; flex-wrap:wrap; gap:5px; align-items:baseline }
.chip { font:500 12px/1 var(--body); border:1px solid var(--rule); border-radius:4px; padding:4px 7px } .chip.strong { color:var(--accent); border-color:var(--accent) }
.trust { color:var(--trust); background:var(--trust-bg); padding:2px 6px; border-radius:4px } .none { color:var(--muted) }
.test { font:12px/1 var(--mono); padding:4px 7px; border-radius:4px }
.test.pos { color:var(--ok); background:var(--ok-bg) } .test.pos::before { content:"✓ " }
.test.neg { color:var(--neg); background:var(--neg-bg) } .test.neg::before { content:"✗ " }
.test.forged { color:var(--principled); background:var(--principled-bg) } .test.forged::before { content:"forged " }
.test.forced { color:var(--principled); background:var(--principled-bg) } .test.forced::before { content:"forced " }
details { margin-top:8px; font-size:13px; color:var(--muted) } summary { cursor:pointer }
.table-wrap { overflow-x:auto; border:1px solid var(--rule); border-radius:8px; background:var(--surface) }
table { border-collapse:collapse; width:100%; font-size:13px } th, td { text-align:left; vertical-align:top; padding:8px 10px; border-bottom:1px solid var(--rule) }
th { font:600 11px/1.2 var(--body); letter-spacing:.06em; text-transform:uppercase; color:var(--muted); white-space:nowrap } td.num { font-variant-numeric:tabular-nums }
h4.change { display:flex; align-items:center; gap:8px; text-transform:none; letter-spacing:0; font:600 14px/1.3 var(--body); color:var(--ink); margin:16px 0 6px }
h4.change .target { font-weight:400; color:var(--muted) }
.act { font:600 10.5px/1 var(--body); letter-spacing:.06em; text-transform:uppercase; padding:4px 7px; border-radius:4px }
.act.added { color:var(--ok); background:var(--ok-bg) } .act.removed { color:var(--neg); background:var(--neg-bg) }
.act.modified, .act.replaced { color:var(--principled); background:var(--principled-bg) }
.versions { display:grid; grid-template-columns:minmax(0,1fr) minmax(0,1fr); gap:10px }
.versions figure { margin:0; min-width:0 } .versions figcaption { font:600 11px/1 var(--body); letter-spacing:.06em; text-transform:uppercase; color:var(--muted); margin:0 0 4px }
.versions .rules { height:calc(100% - 18px); box-sizing:border-box }
pre.code .ln { display:block; white-space:pre } pre.code .ln.add { background:var(--ok-bg) } pre.code .ln.del { background:var(--neg-bg) }
.tk-k { color:${SYNTAX.k} } .tk-s { color:${SYNTAX.s} } .tk-n { color:${SYNTAX.n} } .tk-c { color:var(--muted); font-style:italic } .tk-t { color:${SYNTAX.t} }
.prose p { margin:4px 0 }
ul.effect, ul.summary { margin:4px 0; padding-left:20px } ul.effect li, ul.summary li { margin:3px 0 } ul.summary ul { padding-left:18px; color:var(--muted) }
ul.effect .arrow { color:var(--accent); font-weight:600 }
ul.effect details { margin:0; color:inherit; font-size:inherit } ul.effect summary { list-style-position:outside }
ul.effect .kind { font-size:11px; text-transform:uppercase; letter-spacing:.04em; padding:1px 6px; border-radius:4px; background:var(--chip, #eee) }
ul.effect .kind.negative { color:#8a3b12 } ul.effect .kind.positive { color:#22663a } ul.effect .kind.gap { color:#7a5b00 }
ul.effect .was.unsound { color:${SYNTAX.unsound}; font-weight:600 } ul.effect .now { font-weight:500 } ul.effect .why { color:var(--muted) }
ul.effect mark { background:${SYNTAX.mark}; color:inherit; border-radius:2px }
@media (max-width:720px) { .versions { grid-template-columns:minmax(0,1fr) } }
.lowering { display:flex; flex-direction:column; gap:6px; background:var(--math-bg); border-left:3px solid var(--accent); border-radius:6px; padding:12px 16px; overflow-x:auto }
.lowering .map, .lowering .cond, .lowering .result { display:flex; flex-wrap:wrap; align-items:baseline; gap:6px 10px }
.lowering .map:not(:has(.sem)) { flex-direction:column; align-items:stretch; gap:4px }
.lowering .result { display:grid; grid-template-columns:auto minmax(0,1fr); align-items:baseline; gap:2px 10px; padding-left:1em } .lowering .result .note { grid-column:2 }
.m-intr { font:14px/1.5 var(--mono); color:${SYNTAX.intr} } .m-lit { font:13px/1.5 var(--mono); color:${SYNTAX.lit} }
.lowering code.src { font:13px/1.5 var(--mono); background:var(--surface); border:1px solid var(--rule); padding:2px 6px; border-radius:4px }
.lowering .to { color:var(--accent); font-weight:600; font-size:17px }
.lowering .tgt { font:16px/1.5 var(--math) } .rules .lowering { background:none; border:0; padding:0 } .lowering .sem code.src { margin:0 2px }
var { font-style:italic } .m-op { color:${SYNTAX.op}; font-style:normal } .m-con { color:${SYNTAX.con}; font-style:normal; font-variant:small-caps }
.m-kw { color:${SYNTAX.kw}; font-weight:600; font-style:normal } .m-bind { color:${SYNTAX.bind} } .m-rel { color:var(--accent); padding:0 .12em }
.m-text { font:14px/1.5 var(--body); color:var(--muted) } code.m-code { font:13px/1.5 var(--mono); background:var(--surface); border:1px solid var(--rule); padding:1px 5px; border-radius:4px }
.refused { color:var(--neg); font-weight:600 }
.lowering .refused { color:var(--neg); font-weight:600 }
.lowering .label { font:600 11px/1 var(--body); letter-spacing:.05em; text-transform:uppercase; color:var(--muted); min-width:7em }
.lowering .cond { padding-left:1.5em } .lowering .note { color:var(--muted); font:italic 13px/1.4 var(--body) }
.obligations { display:flex; flex-direction:column; gap:6px; background:var(--math-bg); border-left:3px solid var(--accent); border-radius:6px; padding:12px 16px; overflow-x:auto }
.obligation { display:flex; flex-wrap:wrap; align-items:baseline; gap:4px 10px } .obligation .tgt { font:16px/1.5 var(--math) } .obligation .m-text { color:var(--ink) }
.obligation .where { font:500 13px/1.5 var(--body); color:var(--muted) } .obligation .where::after { content:":" } .obligation .at { color:var(--accent); font-weight:600 }
.control { border:1px solid var(--rule); border-left:3px solid var(--principled); border-radius:6px; padding:10px 14px; display:flex; flex-direction:column; gap:6px; background:var(--surface) }
.control-head { display:flex; flex-wrap:wrap; align-items:center; gap:8px }
.control .outcomes { display:flex; flex-wrap:wrap; align-items:baseline; gap:4px 8px } .control .label { font:600 11px/1 var(--body); letter-spacing:.05em; text-transform:uppercase; color:var(--muted) }
.control .arrow { color:var(--accent); font-weight:600 } .control .why { color:var(--muted) }
.unit { font:12px/1 var(--mono); border:1px solid var(--rule); border-radius:4px; padding:3px 6px }
.verdict { font-weight:600 } .verdict.ok { color:var(--ok) } .verdict.principled { color:var(--principled) } .verdict.gap { color:var(--gap) }
ul.effect .pipeline { color:var(--muted) } ul.effect .now.unsound { color:${SYNTAX.unsound}; font-weight:600 }
.pill.neg { color:var(--neg); background:var(--neg-bg) }
.versions.stacked { grid-template-columns:minmax(0,1fr) }
.ins-src { margin:0 0 8px } .ins-src summary { font:500 12.5px/1.4 var(--body); color:var(--muted) }
.ins-delta { display:flex; flex-wrap:wrap; gap:6px; margin:0 0 8px }
.ins-delta-chip { display:inline-flex; align-items:baseline; gap:5px; font:500 12px/1.3 var(--mono); padding:4px 8px; border-radius:6px; border:1px solid var(--rule); background:var(--surface) }
.ins-delta-chip.ok { color:var(--ok); background:var(--ok-bg); border-color:transparent }
.ins-delta-chip.neg { color:var(--neg); background:var(--neg-bg); border-color:transparent }
.ins-delta-chip.neutral { color:var(--neutral); background:var(--neutral-bg); border-color:transparent }
.ins-delta-chip .ins-delta-label { font:600 10px/1 var(--body); letter-spacing:.06em; text-transform:uppercase; opacity:.8 }
.ins-delta-chip .arrow { font-weight:700 }
.inspection { display:flex; flex-direction:column; gap:8px; border:1px solid var(--rule); border-radius:8px; background:var(--code-bg); padding:10px 12px; font:12.5px/1.5 var(--mono); overflow-x:auto }
.ins-panel { display:flex; flex-direction:column; gap:3px }
.ins-panel + .ins-panel { padding-top:8px; border-top:1px solid var(--rule) }
.ins-panel.contracts { border-left:3px solid var(--trust); padding-left:10px }
.ins-panel-head { font:600 11px/1.2 var(--body); letter-spacing:.07em; text-transform:uppercase; color:var(--accent); margin:0 0 4px }
.ins-banner { display:flex; flex-wrap:wrap; align-items:center; gap:6px 10px; padding:6px 8px; border-radius:6px; background:var(--surface); border:1px solid var(--rule) }
.ins-banner.ok { border-left:3px solid var(--ok) } .ins-banner.fail { border-left:3px solid var(--neg) }
.ins-file { background:none; padding:0; font-weight:600 }
.ins-metrics { display:inline-flex; flex-wrap:wrap; gap:5px; margin-left:auto }
.ins-metric { font:500 11.5px/1.2 var(--mono); color:var(--muted); background:var(--code-bg); border:1px solid var(--rule); border-radius:4px; padding:2px 6px; font-variant-numeric:tabular-nums }
.ins-unit { display:flex; flex-wrap:wrap; align-items:baseline; gap:5px 8px; padding:4px 6px; border-radius:5px; background:var(--surface) }
.ins-mark.ok { color:var(--ok); font-weight:700 } .ins-mark.fail { color:var(--neg); font-weight:700 }
.ins-chip { font:600 10.5px/1.2 var(--body); letter-spacing:.03em; padding:2px 6px; border-radius:4px; white-space:nowrap }
.ins-chip.ok { color:var(--ok); background:var(--ok-bg) } .ins-chip.neg { color:var(--neg); background:var(--neg-bg) }
.ins-chip.gap { color:var(--gap); background:var(--gap-bg) } .ins-chip.neutral { color:var(--neutral); background:var(--neutral-bg) }
.ins-chip.run { color:var(--run); background:var(--run-bg) }
.ins-eff-text { color:var(--ink) }
.ins-inline-meta { display:inline-flex; flex-wrap:wrap; align-items:baseline; gap:4px; font-size:12px }
.ins-meta-tag { font:600 10.5px/1 var(--body); letter-spacing:.04em; text-transform:uppercase; color:var(--muted) }
.ins-ens { font-size:11.5px }
.ins-sub { display:flex; gap:8px; align-items:baseline; padding:2px 6px 2px 24px; font-size:12px }
.ins-work-line .ins-v { color:var(--muted); font-variant-numeric:tabular-nums }
.ins-reason { color:var(--neg); background:var(--neg-bg); border-radius:4px; padding:4px 8px 4px 24px }
.ins-k { font:600 10.5px/1.3 var(--body); letter-spacing:.05em; text-transform:uppercase; color:var(--muted); min-width:5.2em; flex-shrink:0 }
.ins-legend { font:12px/1.4 var(--body); color:var(--muted); padding:2px 0 4px }
.ins-fn-head { display:flex; flex-wrap:wrap; align-items:baseline; gap:6px 8px; padding:5px 8px; border-radius:6px; background:var(--surface); border:1px solid var(--rule); margin-top:4px }
.ins-sig { background:none; padding:0; font-size:12px; overflow-wrap:anywhere }
.ins-fn-meta { display:flex; gap:8px; align-items:baseline; padding:1px 8px; font-size:12px }
.ins-graph-head { display:flex; flex-wrap:wrap; align-items:center; gap:6px 8px; padding:6px 4px 2px; font-weight:600; color:var(--ink) }
.ins-graph-name { font:600 13px/1.3 var(--body) }
.ins-subhead { font:600 11px/1.3 var(--body); letter-spacing:.05em; text-transform:uppercase; color:var(--muted); padding:4px 4px 1px }
.ins-eff-row, .ins-callee { display:flex; flex-wrap:wrap; align-items:baseline; gap:5px 8px; padding:4px 8px; border-radius:5px; background:var(--surface) }
.ins-callee { margin-left:12px; border-left:2px solid var(--run) }
.ins-bullet { color:var(--run); font-weight:700 }
.ins-node { display:flex; flex-wrap:wrap; align-items:baseline; gap:4px 8px; padding:4px 8px; border-radius:5px; background:var(--surface); border-left:2px solid var(--rule); margin-top:3px }
.ins-node.entry { border-left:3px solid var(--accent) }
.ins-node.stopped { border-left:3px solid var(--neg); background:var(--neg-bg) }
.ins-node.unvisited { opacity:.6 }
.ins-nmark { width:1em; text-align:center; font-weight:700; color:var(--accent) }
.ins-node.stopped .ins-nmark { color:var(--neg) }
.ins-nid { font-weight:700; color:var(--neutral); min-width:2.6em }
.ins-term { color:var(--ink); overflow-wrap:anywhere }
.ins-slot { color:var(--neutral); font-weight:600 }
.ins-ty-colon { color:var(--muted) } .ins-ty { color:${SYNTAX.t} }
.ins-cont { font-size:11.5px; color:var(--run); background:var(--run-bg); padding:1px 6px; border-radius:4px }
.ins-role { font:500 10.5px/1.2 var(--body); color:var(--muted); background:var(--code-bg); padding:1px 5px; border-radius:4px }
.ins-loc { display:inline-flex; align-items:baseline; gap:4px; margin-left:auto; font-size:11.5px; background:var(--code-bg); border:1px solid var(--rule); border-radius:4px; padding:1px 6px }
.ins-loc code { background:none; padding:0; font-size:11.5px }
.ins-line { font-weight:700; color:var(--accent) }
.ins-detail { display:flex; gap:8px; align-items:baseline; padding:1px 8px 1px 28px; font-size:11.5px; color:var(--muted) }
.ins-detail-assert { color:var(--ink); border-left:2px solid var(--accent); margin-left:24px; padding-left:8px }
.ins-impl { display:flex; gap:6px; align-items:baseline; margin-left:24px; padding:2px 8px; border-radius:4px; background:var(--math-bg); border-left:2px solid var(--accent); font-size:12px }
.ins-impl-arrow { color:var(--accent); font-weight:700 }
.ins-facts-head { display:flex; gap:6px; align-items:baseline; padding:2px 8px 0 28px; font-size:11.5px; color:var(--muted) }
.ins-fcount { font-weight:600; padding:0 4px; border-radius:3px }
.ins-fcount.add { color:var(--ok); background:var(--ok-bg) } .ins-fcount.drop { color:var(--neg); background:var(--neg-bg) }
.ins-fact { display:flex; gap:6px; align-items:baseline; margin-left:36px; padding:1px 7px; border-radius:4px; font-size:12px }
.ins-fact.add { background:var(--ok-bg); color:var(--ink) } .ins-fact.add .ins-fsign { color:var(--ok); font-weight:700 }
.ins-fact.drop { background:var(--neg-bg); color:var(--ink) } .ins-fact.drop .ins-fsign { color:var(--neg); font-weight:700 }
.ins-fkind { font:600 10px/1.2 var(--body); text-transform:uppercase; letter-spacing:.04em; color:var(--muted); background:var(--surface); border:1px solid var(--rule); padding:0 4px; border-radius:3px }
.ins-edge { display:flex; flex-wrap:wrap; gap:6px; align-items:baseline; padding:2px 8px 2px 28px; font-size:11.5px }
.ins-stop { display:flex; flex-wrap:wrap; gap:8px; align-items:baseline; margin:3px 0 3px 24px; padding:5px 10px; border-radius:5px; background:var(--neg-bg); border-left:3px solid var(--neg); color:var(--neg); font-weight:600 }
.ins-stop-why { font-weight:400; color:var(--ink) }
.ins-elide { text-align:center; color:var(--muted); font:italic 12px/1.4 var(--body); padding:4px 0 }
.ins-plan { padding:1px 8px 1px 32px; font-size:12px; color:var(--ink) }
.ins-plan.pad-1 { padding-left:44px } .ins-plan.pad-2 { padding-left:56px } .ins-plan.pad-3 { padding-left:68px }
.ins-plan.pad-4 { padding-left:80px } .ins-plan.pad-5 { padding-left:92px } .ins-plan.pad-6 { padding-left:104px }
.ins-contract-line { white-space:pre-wrap; font-size:12px; color:var(--ink) }
.ins-raw { padding:1px 8px; font-size:12px; color:var(--muted) }
.ins-work-table { font:11.5px/1.35 var(--mono) } .ins-work-table th, .ins-work-table td { padding:5px 6px; white-space:nowrap }
.ins-work-table th { font-size:10px } .ins-work-table th[title] { cursor:help; text-decoration:underline dotted; text-underline-offset:3px }
.ins-work-table th.num, .ins-work-table td.num { text-align:right }
.ins-work-table tr.ins-total td { font-weight:700; border-top:1.5px solid var(--ink); border-bottom:0 }
.ins-diff-add { box-shadow:inset 3px 0 0 var(--ok) } .ins-diff-del { box-shadow:inset 3px 0 0 var(--neg) }
.ins-unit.ins-diff-add, .ins-unit.ins-diff-del, .ins-graph-head.ins-diff-add, .ins-graph-head.ins-diff-del { padding-left:10px }
.ins-facts-head.ins-diff-add, .ins-facts-head.ins-diff-del { padding-left:12px; margin-left:20px }
.ins-banner.ins-diff-add, .ins-banner.ins-diff-del, .ins-node.stopped.ins-diff-del, .ins-stop.ins-diff-del, .ins-fact.ins-diff-add, .ins-fact.ins-diff-del { box-shadow:none }
a { color:var(--accent) } :focus-visible { outline:2px solid var(--accent); outline-offset:2px }
@media (max-width:520px) { dl.facts { grid-template-columns:minmax(0,1fr) } .card > header { flex-direction:column } }`;

/** The page's body: a summary of each range, then each range's cards. */
export function pageBody(groups: Group[]): string {
  const commits = groups.reduce((n, g) => n + g.records.length, 0);
  return `<main><header><h1>Commit Records</h1><p class="lede">${commits} commit${commits === 1 ? "" : "s"}, rendered from their records.</p></header>
${summary(groups)}
${groups.map(g => (g.range ? `<h2 id="g-${esc(g.name)}"><code>${esc(g.range)}</code></h2>` : "") + g.records.map(card).join("\n")).join("\n")}
</main>`;
}
