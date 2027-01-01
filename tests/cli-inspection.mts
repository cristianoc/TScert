// End-to-end tests of progressive CLI inspection (`docs/drafts/cli-inspection.md`):
//   --lang, --help, --explain, --fn, -dlowering, -dcalculus, -dfacts, -deffects,
//   -dwork, -dcontracts, -dall, --json, default JSON compatibility, and
//   refused-function inspection (`✗ STOPPED AT nK`).
//   node tests/cli-inspection.mts
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { leanPropToKatex, renderHelperMathBlock } from "../dev/generated-sections.mts";
import { formatRulesUsedSection } from "../pipeline/inspect-cli.mts";

const root = resolve(import.meta.dirname, "..");
const cli = join(root, "pipeline/verify-source.mts");

function runCliProc(
  args: readonly string[],
  expectedCode: number,
  extraEnv: Readonly<Record<string, string>> = {},
): { stdout: string; stderr: string } {
  const res = spawnSync(process.execPath, [cli, ...args], {
    cwd: root,
    encoding: "utf8",
    env: { ...process.env, ...extraEnv },
  });
  if (res.error) throw res.error;
  assert.equal(
    res.status,
    expectedCode,
    `expected exit ${expectedCode} for [${args.join(" ")}], got ${res.status}\nstderr:\n${res.stderr}\nstdout:\n${res.stdout}`,
  );
  return { stdout: res.stdout, stderr: res.stderr };
}

function main(): void {
  const workDir = mkdtempSync(join(tmpdir(), "tscert-cli-inspect-"));
  const storeDir = join(workDir, "store");
  mkdirSync(storeDir, { recursive: true });
  const env = { TSCERT_STAGE_STORE: storeDir };
  try {
    // 1. --lang reference card (no file required)
    const lang = runCliProc(["--lang"], 0, env);
    assert.match(lang.stdout, /Lowered Core Calculus Reference/);
    assert.match(lang.stdout, /Core Calculus Terms/);
    assert.match(lang.stdout, /Node Continuations/);
    assert.match(lang.stdout, /Facts & Implications/);
    assert.match(lang.stdout, /Deterministic Work/);
    assert.doesNotMatch(lang.stdout, /\x1b\[/);

    // 1b. --color emits ANSI escapes; --no-color disables them even with FORCE_COLOR=1
    const langColor = runCliProc(["--lang", "--color"], 0, env);
    assert.match(langColor.stdout, /\x1b\[/);
    const langNoColor = runCliProc(["--lang", "--no-color"], 0, { ...env, FORCE_COLOR: "1" });
    assert.doesNotMatch(langNoColor.stdout, /\x1b\[/);

    // 2. --help lists all inspection flags and preserves contract/guide notes
    const help = runCliProc(["--help"], 0, env);
    assert.match(help.stdout, /--explain/);
    assert.match(help.stdout, /-dlowering/);
    assert.match(help.stdout, /-dcalculus/);
    assert.match(help.stdout, /-dfacts/);
    assert.match(help.stdout, /-dsubtypes/);
    assert.match(help.stdout, /-deffects/);
    assert.match(help.stdout, /-dwork/);
    assert.match(help.stdout, /A verified result applies/);
    assert.match(help.stdout, /AGENT-GUIDE\.md/);

    // 3. Unknown -d flag exits 2 with clear diagnostic
    const bad = runCliProc(["-dnonexistent"], 2, env);
    assert.match(bad.stderr, /unknown dump flag/);

    const statedFile = join(root, "pipeline/examples/stated-field-region-key.ts");

    // 4. Default mode stays 100% pure JSON on stdout
    const def = runCliProc([statedFile], 0, env);
    const parsedDef: unknown = JSON.parse(def.stdout);
    assert.ok(typeof parsedDef === "object" && parsedDef !== null && "status" in parsedDef && parsedDef.status === "verified");

    // 5. --explain summary on stated-field-region-key.ts
    const explain = runCliProc([statedFile, "--explain"], 0, env);
    assert.match(explain.stdout, /✓ verified/);
    assert.match(explain.stdout, /moveTo@/);
    assert.match(explain.stdout, /pairAt@/);
    assert.match(explain.stdout, /heartbeats/);

    // 6. Focused --fn pairAt -dall shows lowering, calculus (SSA assembly), facts, subtypes, effects, work, contracts, rules used
    const allDump = runCliProc([statedFile, "--fn", "pairAt", "-dall"], 0, env);
    assert.match(allDump.stdout, /── lowering \(source execution CFG & operand plans\) ──/);
    assert.match(allDump.stdout, /── calculus, facts & subtypes ──/);
    assert.match(allDump.stdout, /%h\b/);
    assert.match(allDump.stdout, /%c\b/);
    assert.match(allDump.stdout, /line \d+:/);
    // Readable numbers (2, 1), never raw IEEE-754 uint64 bits
    assert.doesNotMatch(allDump.stdout, /num\(46\d{17}\)/);
    assert.match(allDump.stdout, /facts:\s+\d+ active/);
    assert.match(allDump.stdout, /subtypes:\s+\d+ ✓/);
    assert.match(allDump.stdout, /── effects, frames & callee assumptions ──/);
    assert.match(allDump.stdout, /callee assumptions:/);
    assert.match(allDump.stdout, /moveTo/);
    assert.match(allDump.stdout, /── deterministic work \(`UnitWork`\) ──/);
    assert.match(allDump.stdout, /steps \(runs\)/);
    assert.match(allDump.stdout, /subtype \(core, fast%\)/);
    assert.match(allDump.stdout, /── external contracts relied on ──/);
    assert.match(allDump.stdout, /── rules used ──/);

    // 7. Discriminated union narrowing (-dcalculus -dfacts): SSA tag test and merge phi params
    const unionFile = join(root, "pipeline/examples/field-equality-union.ts");
    const unionOut = runCliProc([unionFile, "--fn", "kindOf", "-dcalculus", "-dfacts"], 0, env);
    assert.match(unionOut.stdout, /✓ verified/);
    assert.match(unionOut.stdout, /── calculus & facts ──/);
    assert.match(unionOut.stdout, /if \(%\d+ === "a"\) → n\d+ else → n\d+\(%mode\.1 = %mode\)/);
    assert.match(unionOut.stdout, /n\d+\(%mode\.1\):/);
    assert.match(unionOut.stdout, /return %mode\.1/);
    assert.doesNotMatch(unionOut.stdout, /test\(==="a"/);

    // 8. --explain --json emits structured JSON containing inspections
    const jsonIns = runCliProc([statedFile, "--fn", "pairAt", "--explain", "--json"], 0, env);
    const parsedIns: unknown = JSON.parse(jsonIns.stdout);
    assert.ok(
      typeof parsedIns === "object" && parsedIns !== null && "inspections" in parsedIns && Array.isArray(parsedIns.inspections),
      "expected --explain --json to include inspections array",
    );

    // 9. Refused function still prints SSA calculus + partial walk facts + STOPPED AT node
    const badProj = join(workDir, "bad-proj");
    mkdirSync(badProj, { recursive: true });
    writeFileSync(
      join(badProj, "tsconfig.json"),
      JSON.stringify({
        compilerOptions: { strict: true, target: "ES2022", module: "NodeNext", moduleResolution: "NodeNext", noEmit: true },
        include: ["*.ts"],
      }, null, 2),
    );
    const badFile = join(badProj, "oob.ts");
    writeFileSync(
      badFile,
      [
        "export function oob(xs: readonly number[], i: number): number {",
        "  if (i < 0) return 0;",
        "  return xs[i];",
        "}",
        "",
      ].join("\n"),
    );
    const refused = runCliProc([badFile, "--project", badProj, "-dcalculus", "-dfacts", "-dwork"], 1, env);
    assert.match(refused.stdout, /✗ unverified/);
    assert.match(refused.stdout, /── calculus & facts ──/);
    assert.match(refused.stdout, /function oob@\d+\s+\(xs:/);
    assert.match(refused.stdout, /facts on entry:\s+\d+ active/);
    assert.match(refused.stdout, /✗ STOPPED AT n\d+: refused: expression at node \d+: %\d+/);
    assert.match(refused.stdout, /expected: number/);
    assert.match(refused.stdout, /subtype \[var %\d+\]: undefined \| number <: number ✗ \(undefined\)/);
    assert.doesNotMatch(refused.stdout, /Verification\.Tm\./);
    assert.match(refused.stdout, /── deterministic work \(`UnitWork`\) ──/);

    // 10. Faithfulness: -dlowering prints clean ANF; default -dcalculus/-dfacts renders
    //     LLVM-style SSA assembly without De Bruijn slot clutter; --raw-slots exposes raw #i slots.
    const helloFile = join(badProj, "hello.ts");
    writeFileSync(
      helloFile,
      [
        "export function greet(name: string): string {",
        '  return "hello, " + name;',
        "}",
        "",
      ].join("\n"),
    );
    const helloOut = runCliProc([helloFile, "--project", badProj, "-dlowering", "-dcalculus", "-dfacts"], 0, env);
    assert.doesNotMatch(helloOut.stdout, /\bobserve\b/);
    assert.match(helloOut.stdout, /function greet\(name\)/);
    assert.match(helloOut.stdout, /function greet@\d+\s+\(name: string\) => string/);
    const topLevelTemps = helloOut.stdout.match(/^        %\d+ = /gm) ?? [];
    assert.equal(topLevelTemps.length, 0, `expected 0 ANF temporaries for atomic operands, got ${topLevelTemps.length}:\n${helloOut.stdout}`);
    assert.match(helloOut.stdout, /^        "hello, " \+ name$/m);
    assert.doesNotMatch(helloOut.stdout, /%eval@/);
    assert.doesNotMatch(helloOut.stdout, /\[havoc\]/);
    assert.match(helloOut.stdout, /body greet\(%name\)/);
    assert.match(helloOut.stdout, /n1:\s+%1 = "hello, " : "hello, "\s+→ n0/);
    assert.match(helloOut.stdout, /n0:\s+%2 = \(%1 \+ %name\) : string;\s+return %2/);
    assert.match(helloOut.stdout, /slen\(%2\) \+ -slen\(%1\) \+ -slen\(%name\) ≤ 0/);
    assert.doesNotMatch(helloOut.stdout, /\bv\d+:/);
    assert.doesNotMatch(helloOut.stdout, /\[push result as #0/);
    const allBeforeRules = allDump.stdout.split("── rules used ──")[0] ?? "";
    assert.doesNotMatch(allBeforeRules, /Verification\./);

    // 10b. --raw-slots preserves the De Bruijn slot view with explicit push & slot args.
    const helloRaw = runCliProc([helloFile, "--project", badProj, "-dcalculus", "-dfacts", "--raw-slots"], 0, env);
    assert.match(helloRaw.stdout, /\[push result as #0; → n0\(#1, #0, #1\)\]/);
    assert.match(helloRaw.stdout, /names:\s+#0:result=v\d+\s+#1:name=v\d+/);
    assert.match(helloRaw.stdout, /names:\s+result=v\d+\s+#0=v\d+\s+#1=v\d+\s+#2:name=v\d+/);
    assert.doesNotMatch(helloRaw.stdout, /names:\s+#0:name=/);

    // 11. Exception handlers bind the caught SSA register (`throws %e → n0`), and
    //     show explicit push in `--raw-slots`.
    const tryFile = join(root, "pipeline/examples/try-catch.ts");
    const tryOut = runCliProc([tryFile, "--fn", "rethrow", "-dcalculus", "-dfacts"], 0, env);
    assert.match(tryOut.stdout, /throws %e → n0/);
    const tryRaw = runCliProc([tryFile, "--fn", "rethrow", "-dcalculus", "-dfacts", "--raw-slots"], 0, env);
    assert.match(tryRaw.stdout, /throws \(push err as #0\) → n0\(#0, #0, #1\)/);

    // 12. Per-unit prototype demand (#498 Stage 2), single-node entry-stub folding,
    //     and clean array/contracts rendering.
    const demandFile = join(root, "pipeline/examples/demand-driven-prototypes.ts");
    const demandOut = runCliProc([demandFile, "-dcalculus"], 0, env);
    assert.match(demandOut.stdout, /body len\(%x\)/);
    assert.match(demandOut.stdout, /body len\(%x\).*\(entry n0, 1 nodes; visited 1\/1\)/);
    assert.match(demandOut.stdout, /body greet\(%name, %len\)/);
    assert.match(demandOut.stdout, /body readField\(%o\)/);
    assert.match(demandOut.stdout, /body computedString\(%s, %k, %String\.prototype\)/);
    assert.match(demandOut.stdout, /body firstChar\(%s, %String\.prototype, %Array\.prototype\)/);
    assert.match(demandOut.stdout, /%String\.prototype\.charAt/);
    assert.match(demandOut.stdout, /: \[1, 2\]/);
    const demandColor = runCliProc([demandFile, "-dcalculus", "-dcontracts", "--color"], 0, env);
    assert.match(demandColor.stdout, /\x1b\[33m-\x1b\[0m Assumed values \[supplied by TScert\]:/);
    assert.doesNotMatch(demandColor.stdout, /\x1b\[1;31m-\x1b\[0m \x1b\[31mAssumed values/);
    assert.doesNotMatch(demandColor.stdout, /sym\x1b\[36m#\d+\x1b\[0m/);

    // 13. Refusal trace, stopped-node entry facts, and edge fact projection:
    //     string indexing `s[6 + len(name)]` shows projected facts across edges,
    //     entry facts at the stopped node, and `elemStr ⇒ string | undefined` with
    //     failing subtype witness `(undefined)` in text, raw-slots, color, and JSON.
    const strIdxFile = join(badProj, "str-index-refusal.ts");
    writeFileSync(
      strIdxFile,
      [
        "/** @ensures safeInteger(result) && result === x.length */",
        "function len(x: string): number {",
        "  return x.length;",
        "}",
        "",
        "export function greet(name: string): string {",
        '  const s = "hello, " + name;',
        "  return s[6 + len(name)];",
        "}",
        "",
      ].join("\n"),
    );
    const strIdxAll = runCliProc([strIdxFile, "--project", badProj, "--fn", "greet", "-dall"], 1, env);
    assert.match(strIdxAll.stdout, /✗ greet@\d+\s+\[unverified\]/);
    assert.match(strIdxAll.stdout, /edge → n3\s+\(\+2 -4\)/);
    assert.match(strIdxAll.stdout, /\+ -slen\(%name\) \+ slen\(%s\) ≤ 7/);
    assert.match(strIdxAll.stdout, /- slen\(%2\) ≤ 7/);
    assert.match(strIdxAll.stdout, /edge → n0\s+\(\+2 -8\)/);
    assert.match(strIdxAll.stdout, /\+ slen\(%name\) \+ -%6 ≤ -6/);
    assert.match(strIdxAll.stdout, /facts on entry:\s+5 active/);
    assert.match(strIdxAll.stdout, /✗ STOPPED AT n0: refused: expression at node 0: %s\[%6\]/);
    assert.match(strIdxAll.stdout, /expected: string/);
    assert.match(strIdxAll.stdout, /subtypes:\s+3 ✓/);
    assert.match(strIdxAll.stdout, /subtype \[elemStr on %s\[%6\]\]: string \| undefined <: string ✗ \(undefined\)/);
    assert.match(strIdxAll.stdout, /── rules used ──/);
    assert.match(strIdxAll.stdout, /rule elemStr\s+\[typing · Verification\.ProgramTyping\.HasTyWith\.elemStr\]/);
    assert.match(strIdxAll.stdout, /Γ ⊢_G a\[i\] : T \| U/);

    const strIdxRaw = runCliProc([strIdxFile, "--project", badProj, "--fn", "greet", "-dcalculus", "-dfacts", "--raw-slots"], 1, env);
    assert.match(strIdxRaw.stdout, /facts on entry:\s+5 active/);
    assert.match(strIdxRaw.stdout, /edge → n3\(.*?\)\s+\(\+2 -4\)/);
    assert.match(strIdxRaw.stdout, /subtype \[elemStr on v\d+\[v\d+\]\]: string \| undefined <: string ✗ \(undefined\)/);

    const strIdxColor = runCliProc([strIdxFile, "--project", badProj, "--fn", "greet", "--explain", "--color"], 1, env);
    assert.match(strIdxColor.stdout, /\x1b\[.*expected:/);
    assert.match(strIdxColor.stdout, /\x1b\[.*subtype /);
    assert.match(strIdxColor.stdout, /\[elemStr on %s\[%6\]\]/);
    assert.match(strIdxColor.stdout, /✗/);

    const strIdxJson = runCliProc([strIdxFile, "--project", badProj, "--fn", "greet", "--explain", "--json"], 1, env);
    const parsedStrIdx: unknown = JSON.parse(strIdxJson.stdout);
    assert.ok(
      typeof parsedStrIdx === "object" &&
        parsedStrIdx !== null &&
        "inspections" in parsedStrIdx &&
        Array.isArray(parsedStrIdx.inspections),
      "expected --explain --json to include inspections array",
    );
    const greetIns = parsedStrIdx.inspections.find(
      (x: unknown): x is Record<string, unknown> =>
        typeof x === "object" && x !== null && "unit" in x && typeof x.unit === "string" && x.unit.startsWith("greet@"),
    );
    assert.ok(greetIns !== undefined && Array.isArray(greetIns["walks"]), "expected greet inspection walk");
    const firstWalk: unknown = greetIns["walks"][0];
    assert.ok(typeof firstWalk === "object" && firstWalk !== null, "expected walk object");
    const stopDetail: unknown = "stopDetail" in firstWalk ? firstWalk.stopDetail : null;
    assert.ok(
      typeof stopDetail === "object" &&
        stopDetail !== null &&
        "phase" in stopDetail &&
        stopDetail.phase === "expression" &&
        "expected" in stopDetail &&
        stopDetail.expected === "string" &&
        "subtypes" in stopDetail &&
        Array.isArray(stopDetail.subtypes) &&
        stopDetail.subtypes.length > 0,
      `expected structured stopDetail in JSON, got ${JSON.stringify(stopDetail)}`,
    );
    const failingSub = stopDetail.subtypes.find(
      (s: unknown): s is Record<string, unknown> =>
        typeof s === "object" &&
        s !== null &&
        "ok" in s &&
        s.ok === false &&
        "source" in s &&
        s.source === "string | undefined" &&
        "target" in s &&
        s.target === "string" &&
        "witness" in s &&
        s.witness === "undefined" &&
        "origin" in s &&
        typeof s.origin === "string" &&
        s.origin.startsWith("elemStr on ") &&
        "speculative" in s &&
        s.speculative === false,
    );
    assert.ok(
      failingSub !== undefined,
      `expected non-speculative elemStr string | undefined <: string (undefined) in JSON, got ${JSON.stringify(stopDetail.subtypes)}`,
    );
    const walkNodes: unknown = "nodes" in firstWalk ? firstWalk.nodes : [];
    assert.ok(Array.isArray(walkNodes));
    const node0 = walkNodes.find(
      (n: unknown): n is Record<string, unknown> =>
        typeof n === "object" && n !== null && "id" in n && n.id === 0,
    );
    assert.ok(
      node0 !== undefined && Array.isArray(node0["factsEntry"]) && node0["factsEntry"].length === 5,
      `expected 5 entry facts at stopped node 0, got ${JSON.stringify(node0)}`,
    );
    const walkEdges: unknown = "edges" in firstWalk ? firstWalk.edges : [];
    assert.ok(
      Array.isArray(walkEdges) &&
        walkEdges.some(
          (e: unknown) =>
            typeof e === "object" &&
            e !== null &&
            "factsAdded" in e &&
            Array.isArray(e.factsAdded) &&
            e.factsAdded.length > 0 &&
            "factsDropped" in e &&
            Array.isArray(e.factsDropped) &&
            e.factsDropped.length > 0,
        ),
      "expected edge projection factsAdded/factsDropped in JSON",
    );

    // 14. Refused `@ensures` postcondition and refused bounds-checked array write:
    //     postcondition premises show `result` with ✓/✗, bounds premises decompose
    //     missing arithmetic bounds, and `-dsubtypes` shows the passing element subtype.
    const premFile = join(badProj, "premise-refusals.ts");
    writeFileSync(
      premFile,
      [
        "/** @ensures safeInteger(result) && result >= 10 */",
        "export function badPost(x: string): number {",
        "  return x.length;",
        "}",
        "",
        "export function oobWrite(xs: number[], i: number): void {",
        "  if (i >= 0) {",
        "    xs[i] = 1;",
        "  }",
        "}",
        "",
      ].join("\n"),
    );
    const premOut = runCliProc([premFile, "--project", badProj, "-dcalculus", "-dfacts", "-dsubtypes"], 1, env);
    assert.match(premOut.stdout, /✗ STOPPED AT n0: refused: return at node 0: the postcondition/);
    assert.match(premOut.stdout, /premise \[postcondition\]: int\(result\) ✓/);
    assert.match(premOut.stdout, /premise \[postcondition\]: -result ≤ -10 ✗/);
    assert.match(premOut.stdout, /✗ STOPPED AT n\d+: refused: expression at node \d+: %xs\.\[\] := /);
    assert.match(premOut.stdout, /subtype \[boundedWrite\]: 1 <: number ✓/);
    assert.match(premOut.stdout, /premise \[bounds\]: int\(%i\) ✗/);
    assert.match(premOut.stdout, /premise \[bounds\]: %i ≤ len\(%xs\) ✗/);
    assert.doesNotMatch(premOut.stdout, /Verification\.Tm\./);

    // 15. `-dsubtypes` shows succeeding (`✓`) as well as failing (`✗`) subtype checks per node
    //     with provenance `[origin]`, pruning speculative `pool` retries and discarded branches.
    const pairSubs = runCliProc([statedFile, "--fn", "pairAt", "-dsubtypes"], 0, env);
    assert.match(pairSubs.stdout, /── subtypes ──/);
    assert.match(pairSubs.stdout, /subtypes:\s+\d+ ✓/);
    assert.match(pairSubs.stdout, /subtype \[receiver \(undefined\)\]: undefined <: value ✓/);
    assert.match(pairSubs.stdout, /subtype \[arg #\d+ \(%\d+\)\]: 1 <: number ✓/);
    assert.match(pairSubs.stdout, /subtype \[arg #\d+ \(%\d+\)\]: number\[\] <: readonly number\[\] ✓/);
    assert.match(pairSubs.stdout, /subtype \[call result\]: number <: number ✓/);
    assert.doesNotMatch(pairSubs.stdout, /✗/);
    assert.doesNotMatch(pairSubs.stdout, /subtype.*null <: number ✓/);
    assert.doesNotMatch(pairSubs.stdout, /subtype.*null \| number\[\] <: null ✓/);

    const widenFile = join(badProj, "widen.ts");
    writeFileSync(
      widenFile,
      [
        "export function widen(b: boolean): string | number {",
        '  if (b) return "yes";',
        "  return 42;",
        "}",
        "",
      ].join("\n"),
    );
    const widenSubs = runCliProc([widenFile, "--project", badProj, "-dcalculus", "-dsubtypes", "--color"], 0, env);
    assert.match(widenSubs.stdout, /── calculus & subtypes ──/);
    assert.match(widenSubs.stdout, /subtype .*?\[var %\d+\].*?"yes".*?<:.*?string \| number.*?✓/);
    assert.match(widenSubs.stdout, /subtype .*?\[var %\d+\].*?42.*?<:.*?string \| number.*?✓/);
    assert.doesNotMatch(widenSubs.stdout, /✗/);
    assert.doesNotMatch(widenSubs.stdout, /true \| false.*<:.*true/);
    assert.doesNotMatch(widenSubs.stdout, /true \| false.*<:.*string \| number/);

    const strSubs = runCliProc([strIdxFile, "--project", badProj, "--fn", "greet", "-dcalculus", "-dsubtypes"], 1, env);
    assert.match(strSubs.stdout, /── calculus & subtypes ──/);
    assert.match(strSubs.stdout, /subtype \[receiver \(undefined\)\]: undefined <: value ✓/);
    assert.match(strSubs.stdout, /subtype \[arg #0 \(%name\)\]: string <: string ✓/);
    assert.match(strSubs.stdout, /subtype \[call result\]: number <: number ✓/);
    assert.match(strSubs.stdout, /subtype \[var %s\]: string <: string ✓/);
    assert.match(strSubs.stdout, /subtype \[var %6\]: number <: number ✓/);
    const calcSubSection = strSubs.stdout.split("── calculus & subtypes ──")[1] ?? "";
    const failingMatches =
      calcSubSection.match(/subtype \[elemStr on %s\[%6\]\]: string \| undefined <: string ✗ \(undefined\)/g) ?? [];
    assert.strictEqual(
      failingMatches.length,
      1,
      `expected stopped-node failing subtype once in calculus section, got ${failingMatches.length}`,
    );
    // Speculative `pool` retries on operands must not pollute the refusal trace.
    assert.doesNotMatch(strSubs.stdout, /number <: never ✗/);
    assert.doesNotMatch(strSubs.stdout, /number <: 6 ✗/);
    assert.doesNotMatch(strSubs.stdout, /string <: never ✗/);
    assert.doesNotMatch(strSubs.stdout, /string <: "hello, " ✗/);
    assert.doesNotMatch(strSubs.stdout, /subtype.*number <: string ✓/);

    // 16. Closure refusal under `--explain` rewrites `vK` to SSA register names via `member.codes`.
    const closureFile = join(badProj, "closure-refusal.ts");
    writeFileSync(
      closureFile,
      [
        "export function makeWriter(xs: number[]): (i: number) => void {",
        "  return (i: number): void => {",
        "    xs[i] = 1;",
        "  };",
        "}",
        "",
      ].join("\n"),
    );
    const closureExplain = runCliProc([closureFile, "--project", badProj, "--explain"], 1, env);
    assert.match(closureExplain.stdout, /premise \[bounds\]: int\(%i\) ✗/);
    assert.match(closureExplain.stdout, /premise \[bounds\]: %i ≤ len\(%xs\) ✗/);
    assert.doesNotMatch(closureExplain.stdout, /premise \[bounds\]: .*\bv\d+\b/);

    // 17. Accepted nodes with branch narrowing and bounded array reads emit zero phantom `✗` checks.
    const prunedFile = join(badProj, "pruned-accepted.ts");
    writeFileSync(
      prunedFile,
      [
        "export function narrowOrRead(xs: readonly number[], x: string | undefined): number {",
        "  if (x !== undefined) return x.length;",
        "  if (xs.length > 0) return xs[0];",
        "  return 0;",
        "}",
        "",
      ].join("\n"),
    );
    const prunedOut = runCliProc([prunedFile, "--project", badProj, "-dcalculus", "-dsubtypes"], 0, env);
    assert.match(prunedOut.stdout, /✓ verified/);
    assert.doesNotMatch(prunedOut.stdout, /✗/);
    assert.doesNotMatch(prunedOut.stdout, /subtype: /);

    // 18. Direct call refusal attributes the failing argument check to `[arg #0]` cleanly.
    const badArgFile = join(badProj, "bad-call-arg.ts");
    writeFileSync(
      badArgFile,
      [
        "function takeStr(s: string): number {",
        "  return s.length;",
        "}",
        "export function callWithMaybe(x: string | undefined): number {",
        "  return takeStr(x);",
        "}",
        "",
      ].join("\n"),
    );
    const badArgOut = runCliProc(
      [badArgFile, "--project", badProj, "--fn", "callWithMaybe", "-dcalculus", "-dsubtypes"],
      1,
      env,
    );
    assert.match(badArgOut.stdout, /subtype \[receiver \(undefined\)\]: undefined <: value ✓/);
    assert.match(badArgOut.stdout, /subtype \[arg #0 \(%x\)\]: undefined \| string <: string ✗ \(undefined\)/);
    assert.match(badArgOut.stdout, /── rules used ──/);
    assert.match(badArgOut.stdout, /rule undef\s+\[typing · Verification\.ProgramTyping\.HasTyWith\.undef\]/);
    assert.match(badArgOut.stdout, /rule var\s+\[typing · Verification\.ProgramTyping\.HasTyWith\.var\]/);

    // 19. `--rule` and `--rules` export and inspect rules directly from the verifier catalog.
    const ruleElemStr = runCliProc(["--rule", "elemStr"], 0, env);
    assert.match(ruleElemStr.stdout, /rule elemStr\s+\[typing · Verification\.ProgramTyping\.HasTyWith\.elemStr\]/);
    assert.match(ruleElemStr.stdout, /Answers_G\(S, isStr, true\)/);
    assert.match(ruleElemStr.stdout, /Γ ⊢_G a\[i\] : T \| U/);
    assert.match(ruleElemStr.stdout, /evidence: Verification\.ProgramCertificates\.Rule\.elemStr/);
    assert.match(ruleElemStr.stdout, /proved by: Verification\.ProgramTyping\.HasTyUsing\.sound/);

    const ruleIfTag = runCliProc(["--rule", "ifTag"], 0, env);
    assert.match(ruleIfTag.stdout, /evidence: Verification\.ProgramCertificates\.Rule\.ifTrue/);
    assert.match(ruleIfTag.stdout, /evidence: Verification\.ProgramCertificates\.Rule\.ifFalse/);

    const ruleMakeKey = runCliProc(["--rule", "makeKey"], 0, env);
    assert.match(ruleMakeKey.stdout, /Γ ⊢_G makeKey\(k, a\) : R/);

    const ruleAdd = runCliProc(["--rule", "Add"], 0, env);
    assert.match(ruleAdd.stdout, /-M ≤ left \+ right ≤ M/);
    assert.match(ruleAdd.stdout, /result = left \+ right/);

    const ruleElemStrColor = runCliProc(["--rule=elemStr", "--color"], 0, env);
    assert.match(ruleElemStrColor.stdout, /\x1b\[/);
    assert.match(ruleElemStrColor.stdout, /elemStr/);

    const ruleElemStrJson = runCliProc(["--rule", "elemStr", "--json"], 0, env);
    const parsedRule: unknown = JSON.parse(ruleElemStrJson.stdout);
    assert.ok(parsedRule !== null && typeof parsedRule === "object" && "rules" in parsedRule);

    const ruleStep = runCliProc(["--rule", "boundedRead"], 0, env);
    assert.match(ruleStep.stdout, /rule boundedRead\s+\[step · Verification\.HeapExpressionRules\.StepEvidence\.boundedRead\]/);
    assert.match(ruleStep.stdout, /proved by: Verification\.HeapExpressionRules\.Checker\.sound/);

    const ruleOwnIndex = runCliProc(["--rule", "ownIndexRead"], 0, env);
    assert.match(ruleOwnIndex.stdout, /rule ownIndexRead\s+\[step · Verification\.HeapExpressionRules\.StepEvidence\.ownIndexRead\]/);
    assert.match(ruleOwnIndex.stdout, /proved by: Verification\.HeapExpressionRules\.Checker\.sound/);

    const ruleArith = runCliProc(["--rule", "strRead"], 0, env);
    assert.match(ruleArith.stdout, /rule Str-Read\s+\[arithmetic\/strings · Verification\.ArithmeticRules\.strRead\]/);
    assert.match(ruleArith.stdout, /proved by: Verification\.ArithmeticRules\.strRead_sound/);

    const rulesList = runCliProc(["--rules"], 0, env);
    assert.match(rulesList.stdout, /── TScert rules \(\d+ rules · \d+ declarations\) ──/);
    assert.match(rulesList.stdout, /Expression typing \(HasTyWith\)/);
    assert.match(rulesList.stdout, /elemStr/);
    assert.match(rulesList.stdout, /boundedRead/);
    assert.match(rulesList.stdout, /Str-Read/);
    assert.doesNotMatch(rulesList.stdout, /\*\*Graph code\.\*\*/);

    const rulesFilter = runCliProc(["--rules", "typing"], 0, env);
    assert.match(rulesFilter.stdout, /Expression typing \(HasTyWith\) \(\d+\)/);
    assert.doesNotMatch(rulesFilter.stdout, /Heap step evidence/);
    assert.doesNotMatch(rulesFilter.stdout, /Overload selection & binder inference/);

    const rulesOverload = runCliProc(["--rules", "overload"], 0, env);
    assert.match(rulesOverload.stdout, /Overload selection & binder inference \(untrusted proposals \/ lowering selection, checked by SinglePass\)/);
    assert.match(rulesOverload.stdout, /Overload selection defining equations & constants/);
    assert.match(rulesOverload.stdout, /generalArrayFilter/);
    assert.match(rulesOverload.stdout, /fullMatch/);
    assert.match(rulesOverload.stdout, /recordAndMethod/);
    assert.match(rulesOverload.stdout, /coversAndReceives/);
    assert.match(rulesOverload.stdout, /pickMethodOverload/);
    assert.match(rulesOverload.stdout, /matchBinderFuel/);
    assert.doesNotMatch(rulesOverload.stdout, /Expression typing \(HasTyWith\)/);

    const ruleFullMatch = runCliProc(["--rule", "fullMatch"], 0, env);
    assert.match(ruleFullMatch.stdout, /policy fullMatch\s+\[overload\/overload-tiers #1 · Verification\.SourceElaboration\.Synthesis\.OverloadTier\.fullMatch\]/);
    assert.match(ruleFullMatch.stdout, /trust: untrusted proposal \(checked by SinglePass\)/);
    assert.match(ruleFullMatch.stdout, /t\.actualsAfter/);
    assert.match(ruleFullMatch.stdout, /matchesOverloadTier\(t, fullMatch\)/);

    const ruleFromDefault = runCliProc(["--rule", "fromDefault"], 0, env);
    assert.match(ruleFromDefault.stdout, /hinted\.lookup\(b\) = none/);
    assert.match(ruleFromDefault.stdout, /isClosedUnder\(binders, substitute\(σ, D\)\)/);
    assert.match(ruleFromDefault.stdout, /isClosedUnder\(binders, A\) ≜/);

    const rulePredicateLookup = runCliProc(["--rule", "canRefineFreshArray"], 0, env);
    assert.match(rulePredicateLookup.stdout, /policy freshArrayContext/);
    assert.match(rulePredicateLookup.stdout, /inst\.effect\.schema\.normal\.freshResult/);

    const ruleHelperLookup = runCliProc(["--rule", "pickMethodOverload"], 0, env);
    assert.match(ruleHelperLookup.stdout, /definition pickMethodOverload\s+\[overload\/binder-matching/);
    assert.match(ruleHelperLookup.stdout, /pickMethodOverload_G\(generalArray, paramCalls, actualCalls\) ≜/);

    const ruleConstLookup = runCliProc(["--rule", "matchBinderFuel"], 0, env);
    assert.match(ruleConstLookup.stdout, /definition matchBinderFuel\s+\[overload\/binder-matching/);
    assert.match(ruleConstLookup.stdout, /matchBinderFuel = 6/);

    const ruleRecordMethodJson = runCliProc(["--rule", "recordAndMethod", "--json"], 0, env);
    const rmParsed: unknown = JSON.parse(ruleRecordMethodJson.stdout);
    assert.ok(rmParsed !== null && typeof rmParsed === "object" && "rules" in rmParsed && Array.isArray(rmParsed.rules));
    assert.equal(rmParsed.rules.length, 1);
    const rmRule: unknown = rmParsed.rules[0];
    assert.ok(rmRule !== null && typeof rmRule === "object");
    assert.equal("name" in rmRule ? rmRule.name : undefined, "recordAndMethod");
    assert.equal("group" in rmRule ? rmRule.group : undefined, "binder-matching");
    assert.equal("rank" in rmRule ? rmRule.rank : undefined, 7);
    assert.match("trust" in rmRule && typeof rmRule.trust === "string" ? rmRule.trust : "", /untrusted proposal/);
    assert.ok("implementations" in rmRule && Array.isArray(rmRule.implementations) && rmRule.implementations.includes("Verification.SourceElaboration.Synthesis.matchBinder"));

    const ruleLoweringPref = runCliProc(["--rule", "coversAndReceives"], 0, env);
    assert.match(ruleLoweringPref.stdout, /policy coversAndReceives\s+\[overload\/lowering-preference #1 · Verification\.SourceElaboration\.SignaturePreference\.coversAndReceives\]/);
    assert.match(ruleLoweringPref.stdout, /implemented by:.*Verification\.SourceElaboration\.selectSignature/);
    assert.match(ruleLoweringPref.stdout, /actualsCovered\(As, p\)/);
    assert.match(ruleLoweringPref.stdout, /receiverCovered\(Rr, p\)/);

    const unknownRule = runCliProc(["--rule", "elemSt"], 1, env);
    assert.match(unknownRule.stderr, /unknown rule 'elemSt'/);
    assert.match(unknownRule.stderr, /Did you mean:.*elemStr/);

    const emptyRule = runCliProc(["--rule", "   "], 1, env);
    assert.match(emptyRule.stderr, /requires a non-empty rule name/);

    const legacyExplain = runCliProc(["pipeline/examples/object-has-own-legacy-refused.ts", "--explain"], 1, env);
    assert.match(legacyExplain.stdout, /✗ unsupported/);
    assert.match(legacyExplain.stdout, /\[source\] gate: Object\.prototype\.hasOwnProperty\.call is discouraged/);
    assert.match(legacyExplain.stdout, /reason: discouraged \(prefer-object-has-own; use Object\.hasOwn\(obj, key\)\)/);

    const otherExplain = runCliProc(["pipeline/examples/object-has-own-other-refused.ts", "--explain"], 1, env);
    assert.match(otherExplain.stdout, /✗ unsupported/);
    assert.match(otherExplain.stdout, /reason: unknown/);

    // 20. `formatRulesUsedSection` degrades gracefully if catalog export fails,
    //     and `leanPropToKatex` formats arbitrary graph subscripts uniformly.
    const unavailable = formatRulesUsedSection(["elemStr"], "/nonexistent-tscert-verifier", false);
    assert.match(unavailable, /── rules used ──/);
    assert.match(unavailable, /\(unavailable:/);

    assert.equal(leanPropToKatex("Γ ⊢_{G'} t : A"), "\\Gamma \\vdash_{G'} t \\mathrel{:} A");
    assert.equal(leanPropToKatex("Γ ⊢_H t : A"), "\\Gamma \\vdash_H t \\mathrel{:} A");
    assert.equal(leanPropToKatex("A <:_{G'} B"), "A \\mathrel{<:_{G'}} B");
    assert.equal(leanPropToKatex("A <:_H B"), "A \\mathrel{<:_H} B");
    assert.equal(leanPropToKatex("A ≡_{G'} C"), "A \\equiv_{G'} C");
    assert.equal(leanPropToKatex("Answers_H(x)"), "\\mathrm{Answers}_H(x)");
    assert.equal(leanPropToKatex("| _ => false"), "\\mid \\_ \\Rightarrow \\mathrm{false}");
    assert.equal(leanPropToKatex("if ∀ x ∈ xs, x ≠ none"), "\\mathrm{if}\\ \\forall x \\in \\mathrm{xs},\\ x \\ne \\mathrm{none}");
    assert.equal(leanPropToKatex("x => ∃ y ∈ xs, y = x"), "x \\Rightarrow \\exists y \\in \\mathrm{xs},\\ y = x");
    const wrappedHelper = renderHelperMathBlock(
      {
        group: "test",
        name: "h",
        declaration: "Test.h",
        lhs: "h(As, a)",
        rhs: "∀ (fst, snd) ∈ As.zip(a.arguments), let rows := fst.toList.flatMap(fun A => f(A)) in ∀ val ∈ rows.find?(fun x => x ≠ none), wanted ≠ []",
        isConst: false,
        doc: "test",
      },
      70,
    );
    assert.match(wrappedHelper, /\\mathrm\{arguments\}\), \\\\/);

    process.stdout.write(
      "cli-inspection: --lang, --rule, --rules, --help, --explain, --fn, -dlowering/-dcalculus/-dfacts/-dsubtypes/-deffects/-dwork/-dcontracts/-dall, --raw-slots, --json, refused-unit STOPPED trace, edge fact projection, and refusal classifications all passed\n",
    );
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
}

main();
