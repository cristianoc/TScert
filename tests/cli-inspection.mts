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

    // 6. Focused --fn pairAt -dall shows lowering, calculus, facts, effects, work, contracts
    const allDump = runCliProc([statedFile, "--fn", "pairAt", "-dall"], 0, env);
    assert.match(allDump.stdout, /── lowering \(source execution CFG & operand plans\) ──/);
    assert.match(allDump.stdout, /── calculus & facts ──/);
    assert.match(allDump.stdout, /#0:h/);
    assert.match(allDump.stdout, /#1:c/);
    assert.match(allDump.stdout, /line \d+:/);
    // Readable numbers (2, 1), never raw IEEE-754 uint64 bits
    assert.doesNotMatch(allDump.stdout, /num\(46\d{17}\)/);
    assert.match(allDump.stdout, /facts:\s+\d+ active/);
    assert.match(allDump.stdout, /── effects, frames & callee assumptions ──/);
    assert.match(allDump.stdout, /callee assumptions:/);
    assert.match(allDump.stdout, /moveTo/);
    assert.match(allDump.stdout, /── deterministic work \(`UnitWork`\) ──/);
    assert.match(allDump.stdout, /steps \(runs\)/);
    assert.match(allDump.stdout, /subtype \(core, fast%\)/);
    assert.match(allDump.stdout, /── external contracts relied on ──/);

    // 7. Discriminated union narrowing (-dcalculus -dfacts)
    const unionFile = join(root, "pipeline/examples/field-equality-union.ts");
    const unionOut = runCliProc([unionFile, "--fn", "kindOf", "-dcalculus", "-dfacts"], 0, env);
    assert.match(unionOut.stdout, /✓ verified/);
    assert.match(unionOut.stdout, /── calculus & facts ──/);
    assert.match(unionOut.stdout, /test ==="a":/);
    assert.doesNotMatch(unionOut.stdout, /test\(==="a"/);

    // 8. --explain --json emits structured JSON containing inspections
    const jsonIns = runCliProc([statedFile, "--fn", "pairAt", "--explain", "--json"], 0, env);
    const parsedIns: unknown = JSON.parse(jsonIns.stdout);
    assert.ok(
      typeof parsedIns === "object" && parsedIns !== null && "inspections" in parsedIns && Array.isArray(parsedIns.inspections),
      "expected --explain --json to include inspections array",
    );

    // 9. Refused function still prints lowered calculus + partial walk facts + STOPPED AT node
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
    assert.match(refused.stdout, /✗ STOPPED AT n\d+: refused: expression at node \d+: #0/);
    assert.doesNotMatch(refused.stdout, /✗ STOPPED AT n\d+:.*Verification\.Tm\./);
    assert.match(refused.stdout, /── deterministic work \(`UnitWork`\) ──/);

    // 10. Faithfulness: -dlowering prints clean ANF (no observe wrappers, no fabricated
    //     subexpression duplicates), binds function params in header, and shifts post-step `names:`.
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
    const topLevelLets = helloOut.stdout.match(/^        let /gm) ?? [];
    assert.equal(topLevelLets.length, 0, `expected 0 ANF let temporaries for atomic operands, got ${topLevelLets.length}:\n${helloOut.stdout}`);
    assert.match(helloOut.stdout, /^        eval "hello, " \+ name$/m);
    assert.match(helloOut.stdout, /names:\s+#0=v\d+\s+#1:name=v\d+/);
    assert.doesNotMatch(helloOut.stdout, /names:\s+#0:name=/);
    assert.doesNotMatch(allDump.stdout, /Verification\./);

    process.stdout.write("cli-inspection: --lang, --help, --explain, --fn, -dlowering/-dcalculus/-dfacts/-deffects/-dwork/-dcontracts/-dall, --json, and refused-unit STOPPED trace all passed\n");
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
}

main();
