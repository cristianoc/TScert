import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { fieldOf } from "../tools/thrown.mts";

const [file] = process.argv.slice(2);
assert.ok(file, "usage: node tests/installed-cli.mts PACKAGE.tgz");
const tarball = resolve(file);
const scratch = mkdtempSync(join(tmpdir(), "tscert-consumer-"));
const cwd = join(scratch, "project");
try {
  mkdirSync(cwd);
  writeFileSync(join(cwd, "package.json"), '{"private":true}\n');
  const installed = spawnSync("npm", ["install", "--no-audit", "--no-fund", "--ignore-scripts", tarball], {
    cwd, stdio: "inherit",
  });
  if (installed.error) throw installed.error;
  assert.equal(installed.status, 0);

  const bin = join(cwd, "node_modules/.bin/tscert");
  const help = spawnSync(bin, ["--help"], { cwd, encoding: "utf8" });
  if (help.error) throw help.error;
  assert.equal(help.status, 0, help.stderr);
  assert.match(help.stdout, /A verified result applies/);
  assert.match(help.stdout, /AGENT-GUIDE\.md/);
  const guide = readFileSync(join(cwd, "node_modules", "@cristianoc", "tscert", "AGENT-GUIDE.md"), "utf8");
  assert.match(guide, /^# TScert Agent Guide/m);

  writeFileSync(join(cwd, "tsconfig.json"), JSON.stringify({
    compilerOptions: {
      strict: true,
      target: "es2022",
      module: "esnext",
      moduleResolution: "bundler",
      types: ["@cristianoc/tscert/effects"],
    },
    include: ["*.ts"],
  }));
  writeFileSync(join(cwd, "accepted.ts"),
    "export function count(xs: readonly number[]): Effects<{}, number> { return xs.length; }\n");
  writeFileSync(join(cwd, "refused.ts"),
    "export function wrong(): number { return 'wrong'; }\n");

  function runWith(command: string, args: string[], code: number, extraEnv: NodeJS.ProcessEnv = {}): string {
    const result = spawnSync(command, args, {
      cwd, encoding: "utf8", env: {
        ...process.env,
        TSCERT_STAGE_STORE: join(scratch, "stage-store"),
        XDG_CACHE_HOME: join(scratch, "cache"),
        TMPDIR: scratch,
        ...extraEnv,
      },
    });
    if (result.error) throw result.error;
    assert.equal(result.status, code, result.stderr || result.stdout);
    return result.stdout;
  }

  function run(args: string[], code: number, extraEnv: NodeJS.ProcessEnv = {}): string {
    return runWith(bin, args, code, extraEnv);
  }

  for (const [source, status, code] of [["accepted.ts", "verified", 0], ["refused.ts", "unverified", 1]] as const) {
    const verdict: unknown = JSON.parse(run([source, "--project", "."], code));
    assert.equal(fieldOf(verdict, "status"), status);
    console.log(`installed tscert: ${source} ${status}`);
  }

  function batch(sources: string[], code: number, extraEnv?: NodeJS.ProcessEnv): unknown[] {
    const stdout = run(["--batch", ...sources, "--project", "."], code, extraEnv);
    return stdout.trimEnd().split("\n").map((line): unknown => JSON.parse(line));
  }
  run(["--batch"], 2);
  const sources = ["accepted.ts", "refused.ts", "missing.ts", "accepted.ts"];
  const results = batch(sources, 1);
  assert.deepEqual(results.map((r) => fieldOf(r, "source")), sources);
  assert.deepEqual(results.map((r) => fieldOf(r, "status")), ["verified", "unverified", "error", "verified"]);
  const directories = results.map((r) => fieldOf(r, "artifacts"));
  assert.equal(new Set(directories).size, results.length);
  for (const index of [0, 1, 3]) {
    const artifacts = directories[index];
    assert.ok(typeof artifacts === "string");
    const log = readFileSync(join(artifacts, "invocations.jsonl"), "utf8");
    const attempts = log.trimEnd().split("\n").map((line): unknown => JSON.parse(line));
    const parse = attempts.filter((e) => fieldOf(e, "event") === "end")
      .map((e) => fieldOf(e, "record")).find((r) => fieldOf(r, "stage") === "parse");
    assert.equal(fieldOf(parse, "execution"), "replayed", `warm parse of ${sources[index]}`);
  }

  assert.deepEqual(batch(["accepted.ts"], 0).map((r) => fieldOf(r, "status")), ["verified"]);
  // A package with a legacy main field leaves a Node resolution unobserved.
  // Resolve it during the first collection so later inputs must use fresh processes.
  const legacy = join(cwd, "node_modules", "retirement-fixture");
  mkdirSync(legacy);
  writeFileSync(join(legacy, "package.json"), '{"main":"index.js"}\n');
  writeFileSync(join(legacy, "index.js"), "export {};\n");

  const trace = join(scratch, "retirement.log");
  const preload = join(scratch, "retire.mjs");
  const installedModule = (name: string): string =>
    JSON.stringify(pathToFileURL(join(cwd, "node_modules", "@cristianoc", "tscert", "tools", name)).href);
  writeFileSync(preload, String.raw`
    import assert from "node:assert/strict";
    import { appendFileSync } from "node:fs";
    import { join } from "node:path";
    import { injectSessionFaultForTests } from ${installedModule("declaration-session.mjs")};
    import { nodeResolve, processRetirement } from ${installedModule("files.mjs")};
    const trace = ${JSON.stringify(trace)};
    const args = process.argv.slice(2);
    if (args[0] === "--batch") {
      appendFileSync(trace, "started " + process.pid + "\n");
      if (args.indexOf("--project") > 2) {
        injectSessionFaultForTests({ kind: "during", during() {
          injectSessionFaultForTests(null);
          nodeResolve("retirement-fixture", join(process.cwd(), "accepted.ts"));
          assert.match(processRetirement() ?? "", /states no exports/);
          appendFileSync(trace, "retired " + process.pid + "\n");
        } });
      }
    }
  `);
  const retirementSources = ["accepted.ts", "refused.ts", "accepted.ts"];
  const afterRetirement = batch(retirementSources, 1, {
    NODE_OPTIONS: [process.env.NODE_OPTIONS, `--import=${pathToFileURL(preload).href}`].filter(Boolean).join(" "),
  });
  assert.deepEqual(afterRetirement.map((r) => fieldOf(r, "source")), retirementSources);
  assert.deepEqual(afterRetirement.map((r) => fieldOf(r, "status")), ["verified", "unverified", "verified"]);
  const [started, retired, ...replacements] = readFileSync(trace, "utf8").trimEnd().split("\n");
  assert.match(started, /^started \d+$/);
  assert.equal(retired, started.replace("started ", "retired "));
  assert.equal(replacements.length, 2);
  for (const replacement of replacements) assert.match(replacement, /^started \d+$/);
  assert.equal(new Set([started, ...replacements]).size, 3, "each remaining source runs in a fresh process");
  console.log("installed tscert: forced batch retirement");

  writeFileSync(join(cwd, "accepted.ts"), "export function count(): number { return 'wrong'; }\n");
  assert.deepEqual(batch(["accepted.ts", "refused.ts"], 1).map((r) => fieldOf(r, "status")), ["unverified", "unverified"]);
  console.log("installed tscert: ordered batch verdicts, warm replay and changed source");

  // Unified proved CLI with `@cristianoc/tscert/effects`: bounded effect
  // variables (`AtMost`) and stated `Effects` (including typed-array writes).
  const effectsDir = join(cwd, "effects-proj");
  mkdirSync(effectsDir);
  writeFileSync(join(effectsDir, "tsconfig.json"), JSON.stringify({
    compilerOptions: {
      strict: true,
      target: "es2022",
      module: "esnext",
      moduleResolution: "bundler",
      types: ["@cristianoc/tscert/effects"],
    },
    include: ["*.ts"],
  }));
  writeFileSync(join(effectsDir, "effects-accepted.ts"), [
    "type Visitor<E extends Footprint> = (v: number) => Effects<E, void>;",
    'export function walk<E extends AtMost<{ "xs[*]": "keep"; else: "any" }>>(xs: number[], onItem: Visitor<E>): number {',
    "  let sum = 0;",
    "  for (let i = 0; i < xs.length; i++) {",
    "    onItem(xs[i]!);",
    "    sum += xs[i]!;",
    "  }",
    "  return sum;",
    "}",
    "export function collect(xs: number[]): number[] {",
    "  const out: number[] = [];",
    '  walk<{ "out[*]": "extend" }>(xs, (v) => { out.push(v); });',
    "  return out;",
    "}",
    'export function fillEnds(ends: Int32Array): Effects<{ "ends[*]": "grow" }, number> {',
    "  if (ends.length > 0) ends[0] = 1;",
    "  return ends.length;",
    "}",
    "",
  ].join("\n"));
  writeFileSync(join(effectsDir, "effects-refused.ts"), [
    "type Visitor<E extends Footprint> = (v: number) => Effects<E, void>;",
    'export function walk<E extends AtMost<{ "xs[*]": "keep"; else: "any" }>>(xs: number[], onItem: Visitor<E>): number {',
    "  let sum = 0;",
    "  for (let i = 0; i < xs.length; i++) {",
    "    onItem(xs[i]!);",
    "    sum += xs[i]!;",
    "  }",
    "  return sum;",
    "}",
    "export function badMutate(xs: number[]): number {",
    '  return walk<{ "xs[*]": "extend" }>(xs, (v) => { xs.push(v); });',
    "}",
    "",
  ].join("\n"));

  const effAccPath = join("effects-proj", "effects-accepted.ts");
  const effRefPath = join("effects-proj", "effects-refused.ts");
  const effAccJson: unknown = JSON.parse(run([effAccPath, "--project", "effects-proj"], 0));
  assert.equal(fieldOf(effAccJson, "status"), "verified");
  const effRefJson: unknown = JSON.parse(run([effRefPath, "--project", "effects-proj"], 1));
  assert.equal(fieldOf(effRefJson, "status"), "unverified");
  console.log("installed tscert: bounded AtMost and stated Effects verified and refused");

  // Shipped user-contract auditing toolkit (AUDITING-CONTRACTS.md, `tscert contracts`,
  // `@cristianoc/tscert/contract-test`, `--adopt`, `--contracts`).
  const auditGuide = readFileSync(join(cwd, "node_modules", "@cristianoc", "tscert", "AUDITING-CONTRACTS.md"), "utf8");
  assert.match(auditGuide, /^# Auditing Foreign Contracts for TScert/m);
  const auditDir = join(cwd, "audit-proj");
  const contractsDir = join(auditDir, "contracts");
  mkdirSync(contractsDir, { recursive: true });
  writeFileSync(join(auditDir, "tsconfig.json"), JSON.stringify({
    compilerOptions: {
      strict: true, target: "es2022", module: "esnext", moduleResolution: "bundler",
      types: ["@cristianoc/tscert/effects"],
    },
    include: ["*.ts"],
  }));
  writeFileSync(join(auditDir, "format.mjs"), "export function format(x) { return String(x); }\n");
  writeFileSync(join(auditDir, "format.d.mts"), "export declare function format(x: number): string;\n");
  writeFileSync(join(auditDir, "total.ts"), [
    "declare function format(x: number): string;",
    "export function total(xs: number[]): number {",
    "  let n = 0;",
    "  for (let i = 0; i < xs.length; i++) { format(xs[i]!); n += xs[i]!; }",
    "  return n;",
    "}",
    "",
  ].join("\n"));
  run(["contracts", "scaffold", "--source", "audit-proj/total.ts", "--name", "format",
    "--impl", "audit-proj/format.mjs", "--out", "audit-proj/contracts/format.d.ts"], 0);
  writeFileSync(join(contractsDir, "format.contract.test.mts"), [
    'import { checkContract, type ContractTarget } from "@cristianoc/tscert/contract-test";',
    'import { format } from "../format.mjs";',
    'const target: ContractTarget = { ambient: "format" };',
    'const samples: readonly (readonly [number])[] = [[0], [7]];',
    'checkContract(new URL("./format.d.ts", import.meta.url).pathname, target, samples, (args: readonly unknown[]): string => format(Number(args[0])));',
    "",
  ].join("\n"));
  // Prove shipped `@cristianoc/tscert/contract-test` `.d.mts` declarations compile under strict TypeScript.
  writeFileSync(join(auditDir, "tsconfig.contract-test.json"), JSON.stringify({
    compilerOptions: {
      strict: true, noEmit: true, target: "es2022", module: "nodenext", moduleResolution: "nodenext",
    },
    files: ["contracts/format.contract.test.mts"],
  }));
  const tscBin = join(cwd, "node_modules", ".bin", "tsc");
  runWith(tscBin, ["-p", "audit-proj/tsconfig.contract-test.json"], 0);
  const scafText = readFileSync(join(contractsDir, "format.d.ts"), "utf8")
    .replace(/\* @spec .*/, "* @spec Pure string conversion of number.\n * @tests ./format.contract.test.mts")
    .replace("\ndeclare function format(x: number): string;", "\ndeclare function format(x: number): Effects<{}, string>;");
  writeFileSync(join(contractsDir, "format.d.ts"), scafText);
  run(["contracts", "check", "audit-proj/contracts/format.d.ts"], 0);
  run(["contracts", "pin", "audit-proj/contracts/format.d.ts", "--check"], 0);
  run(["contracts", "test", "audit-proj/contracts/format.d.ts"], 0);
  const adoptedOut: unknown = JSON.parse(
    run(["audit-proj/total.ts", "--project", "audit-proj", "--adopt", "audit-proj/contracts/format.d.ts", "--contracts"], 0),
  );
  assert.equal(fieldOf(adoptedOut, "status"), "verified");
  console.log("installed tscert: user contract audit toolkit (scaffold, check, pin, test, strict .d.mts, --adopt)");
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
