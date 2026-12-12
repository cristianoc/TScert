// Regression tests for rendering progressive CLI inspection excerpts inside
// semantic-diff commit records (`dev/record-render.mts`, `dev/commit-records.mts`,
// `bin/git_hooks/commit_record.sh`).
//   node tests/semantic-diff.mts
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { parseRecord, pageBody, type Example } from "../dev/record-render.mts";

const root = resolve(import.meta.dirname, "..");

function main(): void {
  const examples = new Map<string, Example>([
    [
      "field-equality-union",
      {
        source: 'export function kindOf(c: { kind: unknown }): "a" | null {\n  let mode: "a" | null = null;\n  if (c.kind === "a") mode = c.kind;\n  return mode;\n}\n',
        kind: "positive",
      },
    ],
    [
      "stated-field-region-key",
      {
        source: "export function pairAt(h: H, c: Cursor): number { return 0; }\n",
        kind: "positive",
      },
    ],
  ]);

  const recordText = [
    "Narrow string literal field equality across union members",
    "",
    "Why:",
    "    Checking `c.kind === \"a\"` dropped the narrowed literal before `mode = c.kind`.",
    "",
    "Rule modified (field equality narrowing):",
    "  Before:",
    "    c.kind === \"a\" ⇝ no string-length fact on c.kind",
    "  After:",
    "    c.kind === \"a\" ⇝ slen(n7) = 1",
    "",
    "Effect:",
    "    field-equality-union   positive   refused → verified   narrowed c.kind === \"a\"",
    "",
    "Inspection (field-equality-union#kindOf -dcalculus -dfacts -dwork):",
    "  Before:",
    "    ✗ unverified  pipeline/examples/field-equality-union.ts (1 units, 1.85M heartbeats, 140 ms CPU)",
    "      ✗ kindOf@362  [unverified]",
    "          work: 1.85M hb · 13 steps (1×) · subtype 50 (28 core, 44% fast) · 2 narrow · 0 proposals",
    "          reason: expression at L8 is not assignable to \"a\" | null",
    "    ── calculus & facts ──",
    "      body kindOf  (entry n15, 16 nodes; visited 13/16, STOPPED at n5)",
    "      …",
    "      ✗ n5   #0   [→ n3[0, 3, 4, 5]] (storage-contract)  [L8: mode = c.kind]",
    "            ✗ STOPPED AT n5: string | number is not assignable to \"a\" | null",
    "  After:",
    "    ✓ verified  pipeline/examples/field-equality-union.ts (1 units, 1.76M heartbeats, 130 ms CPU)",
    "      ✓ kindOf@362  [verified]  certified pure ({}) · onThrow",
    "          work: 1.76M hb · 16 steps (1×) · subtype 44 (24 core, 45% fast) · 2 narrow · 0 proposals",
    "    ── calculus & facts ──",
    "      body kindOf  (entry n15, 16 nodes; visited 16/16)",
    "      …",
    "        n5   #0 : null | \"a\"   [→ n3[0, 3, 4, 5]] (storage-contract)  [L8: mode = c.kind]",
    "            facts:  4 active (+2 -1)",
    "              + -slen(n7) ≤ -1",
    "              + slen(n7) ≤ 1",
    "              - [value] n7 ∈ defined-or-null",
    "        n3   null : null   [→ n4[0, 0, 1, 2, 3]] (flow-entry)  [L9: return mode;]",
    "            ⇒ if n7 is true: n12 : null",
    "            edge → n4[0, 0, 1, 2, 3]  carries: if n7: n12 : null",
    "    ── deterministic work (`UnitWork`) ──",
    "      unit        heartbeats  steps (runs)  subtype (core, fast%)  narrow  prop  elab  rows  bytesIn  mode",
    "      kindOf@362  1,760,125   16 (1×)       44 (24 core, 45% fast)  2       0     4     690   564.0k   inspected",
    "",
    "Inspection (stated-field-region-key#pairAt -dlowering -deffects -dcontracts):",
    "    ── lowering (source execution CFG & operand plans) ──",
    "      pairAt  (entry n0, 3 nodes)",
    "      ▸ n0  branch  yes → n1, no → n2  [L18: if (h.widths.length < 2) return 0;]",
    "            observe «h.widths.length < 2»",
    "    ── effects, frames & callee assumptions ──",
    "      unit pairAt@740  [verified]",
    "        pub fn pairAt [certified, 346 row-table rows]: { values: scalar } · preservesPublicHeap",
    "        callee assumptions:",
    "          • moveTo  [certified, 341 rows]: spec({ arg1.i: scalar }) · onThrow",
    "    ── external contracts relied on ──",
    "      - Assumed values: %ElementAt%",
    "",
    "Units: field-equality-union.ts#kindOf",
    "Outcome: verified",
    "Parts: lean-rules tests",
    "Trust: none",
    "Tests: +field-equality-union",
    "",
  ].join("\n");

  // 1. commit_record.sh accepts commit records with Inspection sections
  const tmp = mkdtempSync(join(tmpdir(), "tscert-sem-diff-"));
  try {
    const msgFile = join(tmp, "commit.msg");
    writeFileSync(msgFile, recordText);
    const hook = spawnSync(join(root, "bin/git_hooks/commit_record.sh"), [msgFile, "--check"], {
      cwd: root,
      encoding: "utf8",
    });
    if (hook.error) throw hook.error;
    assert.equal(hook.status, 0, `commit_record.sh rejected Inspection record:\n${hook.stderr}`);
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }

  // 2. record-render.mts renders structured Inspection panels, delta bar, source toggle, and tables
  const rec = parseRecord(recordText, {
    sha: "abc123456",
    author: "Test Author · Dec 12, 04:00",
    stat: [" 1 file changed, 10 insertions(+)"],
    message: recordText,
    examples,
  });
  const html = pageBody([{ name: "test", range: "base..test", records: [rec], files: ["pipeline/examples/field-equality-union.ts"] }]);

  // Auto-attached collapsible source toggle from Inspection heading
  assert.match(html, /<details class="ins-src"><summary>Source: <code>pipeline\/examples\/field-equality-union\.ts<\/code><\/summary>/);
  assert.match(html, /<details class="ins-src"><summary>Source: <code>pipeline\/examples\/stated-field-region-key\.ts<\/code><\/summary>/);

  // Automatic Before -> After delta bar (verdict, walk, heartbeats, subtype, steps)
  assert.match(html, /<div class="ins-delta">/);
  assert.match(html, /verdict<\/span> unverified <span class="arrow">→<\/span> verified/);
  assert.match(html, /walk<\/span> STOPPED at n5 <span class="arrow">→<\/span> visited 16\/16/);
  assert.match(html, /heartbeats<\/span> 1\.85M <span class="arrow">→<\/span> 1\.76M \(-4\.9%\)/);
  assert.match(html, /subtype<\/span> 50 \(28 core, 44% fast\) <span class="arrow">→<\/span> 44 \(24 core, 45% fast\)/);

  // Verdict banners, unit cards, stopped node, facts, implications, elision, work table + tooltips
  assert.match(html, /ins-banner fail/);
  assert.match(html, /ins-banner ok/);
  assert.match(html, /ins-node stopped/);
  assert.match(html, /ins-cont">→ n3\[0, 3, 4, 5\]<\/span>/);
  assert.match(html, /ins-line">L8<\/span>/);
  assert.match(html, /ins-stop-badge">✗ STOPPED AT n5<\/span>/);
  assert.match(html, /ins-fact add/);
  assert.match(html, /ins-fact drop/);
  assert.match(html, /ins-fkind">value<\/span>/);
  assert.match(html, /ins-impl-arrow">⇒<\/span>/);
  assert.match(html, /ins-elide">⋯ unchanged nodes elided ⋯<\/div>/);
  assert.match(html, /<table class="ins-work-table">/);
  assert.match(html, /title="Total subtype queries S &lt;: T, how many entered the recursive core solver \(core\), and % resolved on the fast path \(fast%\) — not a pass\/fail rate"/);
  assert.match(html, /1,760,125/);

  // Lowering, effects/callees, and contracts panels
  assert.match(html, /ins-panel lowering/);
  assert.match(html, /ins-plan/);
  assert.match(html, /ins-panel effects/);
  assert.match(html, /ins-callee/);
  assert.match(html, /ins-panel contracts/);

  process.stdout.write("semantic-diff: Inspection commit-record hook, delta bar, calculus/facts/lowering/effects/work/contracts HTML rendering all passed\n");
}

main();
