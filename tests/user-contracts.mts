#!/usr/bin/env node
/** End-to-end tests for user-audited foreign contracts
 * (`docs/drafts/user-contract-audits.md`, `docs/AUDITING-CONTRACTS.md`):
 *
 *  1. The `total` worked example (refused without adoption, verified with
 *     `tscert.contracts.json` and `--adopt`, attributed to user in `--contracts`
 *     JSON/text/`--contracts=ts`).
 *  2. Property 10 ("Movable contracts"): moving a real built-in TScert library
 *     contract (`node:path` `basename`) from TScert's built-ins to user space
 *     yields byte-for-byte identical `Fragment` JSON and identical verdicts,
 *     differing ONLY in `--contracts` supplier attribution.
 *  3. Property 5 (Explicit adoption & safe sharing): a dependency in
 *     `node_modules/` shipping contracts is never auto-adopted; adopting from
 *     `node_modules/` requires `sha256` in `tscert.contracts.json`.
 *  4. Property 4 & Scope diagnostics: malformed contract, unknown tag,
 *     unrepresented `@requires`/`@ensures` clause, stale `@reviewed`, stale
 *     `@pin`, stale `@package`, forbidden language-level tags (`@lowering`,
 *     `@intrinsic`, `Intrinsics`, `@openRead`), accidental overlap without
 *     `@override`, `@override` on non-`@lowering` vs. `@lowering` built-ins.
 *  5. Property 8: caller `@requires` enforced on a user-adopted contract
 *     (positive passes, negative refused).
 *  6. Property 1: user CLI toolkit (`tscert contracts scaffold`, `check`,
 *     `pin --check/--write`, `test`) and `checkContract` Node harness
 *     (including failure on mutated pure array / violated `@ensures`).
 *  7. Stage-store cache invalidation when an adopted contract or `@pin` file
 *     changes.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import {
  check, contractsDeclarations, contractsOf, contractsText, invocationLog, readFragmentFile,
  type Outcome,
} from "../pipeline/verify-source.mts";
import { checkContract } from "../tools/contract-harness.mts";
import {
  defaultBuiltinContracts, mergeActiveContracts, type BuiltinContractSet,
} from "../tools/user-contracts.mts";
import { fieldOf } from "../tools/thrown.mts";

const repo = resolve(import.meta.dirname, "..");
const verifyCli = join(repo, "pipeline", "verify-source.mts");
const resolvable = join(repo, "tools", "resolvable.d.ts");
const harnessUrl = pathToFileURL(join(repo, "tools", "contract-harness.mts")).href;

function sha256(text: string): string {
  return createHash("sha256").update(text).digest("hex");
}

function makeProjectDir(root: string, name: string, extraCompilerOptions: Record<string, unknown> = {}): string {
  const dir = join(root, name);
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, "tsconfig.json"), JSON.stringify({
    compilerOptions: {
      strict: true,
      noEmit: true,
      target: "es2022",
      module: "esnext",
      moduleResolution: "bundler",
      ...extraCompilerOptions,
    },
    files: [resolvable],
    include: ["*.ts"],
  }, null, 2) + "\n");
  return dir;
}

function runCli(args: readonly string[], cwd: string, env: NodeJS.ProcessEnv = {}): { status: number; stdout: string; stderr: string } {
  const res = spawnSync(process.execPath, [verifyCli, ...args], {
    cwd,
    encoding: "utf8",
    env: { ...process.env, ...env },
  });
  if (res.error) throw res.error;
  return { status: res.status ?? -1, stdout: res.stdout, stderr: res.stderr };
}

function parseExecution(artifacts: string): unknown {
  const log = readFileSync(join(artifacts, invocationLog), "utf8");
  const lines = log.trimEnd().split("\n").map((l): unknown => JSON.parse(l));
  const parseEnd = lines
    .filter((e) => fieldOf(e, "event") === "end")
    .map((e) => fieldOf(e, "record"))
    .find((r) => fieldOf(r, "stage") === "parse");
  return fieldOf(parseEnd, "execution");
}

const scratch = mkdtempSync(join(tmpdir(), "tscert-user-contracts-"));
const storeDir = join(scratch, "stage-store");
const isolatedEnv: NodeJS.ProcessEnv = { TSCERT_STAGE_STORE: storeDir };

try {
  // -------------------------------------------------------------------------
  // 1. Worked example `total` (ambient contract, manifest & --adopt, --contracts)
  // -------------------------------------------------------------------------
  {
    const dir = makeProjectDir(scratch, "total-example");
    const totalTs = join(dir, "total.ts");
    const formatJs = join(dir, "format.mjs");
    const contractDts = join(dir, "format.d.ts");

    const formatImpl = "export function format(x) { return String(x); }\n";
    writeFileSync(formatJs, formatImpl);
    writeFileSync(totalTs, [
      "declare function format(x: number): string;",
      "export function total(xs: number[]): number {",
      "  let n = 0;",
      "  for (let i = 0; i < xs.length; i++) {",
      "    format(xs[i]!);",
      "    n += xs[i]!;",
      "  }",
      "  return n;",
      "}",
      "",
    ].join("\n"));

    // Without adoption: refused because ambient `format` may mutate `xs`.
    const before = runCli([totalTs, "--project", dir], dir, isolatedEnv);
    assert.equal(before.status, 1, "total must be refused without an audited contract");
    const beforeJson: unknown = JSON.parse(before.stdout);
    assert.equal(fieldOf(beforeJson, "status"), "unverified");

    // Author contract with @origin ambient, @pin, @reviewed, @tests.
    const testMts = join(dir, "format.contract.test.mts");
    writeFileSync(testMts, [
      `import { checkContract } from ${JSON.stringify(harnessUrl)};`,
      `import { format } from "./format.mjs";`,
      `checkContract(new URL("./format.d.ts", import.meta.url).pathname, { ambient: "format" }, [[0], [42], [-1]], ([x]) => format(x));`,
      "",
    ].join("\n"));
    const contractText = [
      "/**",
      " * @origin ambient",
      " * @spec Converts a primitive number to its string; mutates no heap state on return or throw.",
      ` * @pin ./format.mjs sha256:${sha256(formatImpl)}`,
      " * @tests ./format.contract.test.mts",
      " * @reviewed declare function format(x: number): string;",
      " */",
      "declare function format(x: number): Effects<{}, string>;",
      "",
    ].join("\n");
    writeFileSync(contractDts, contractText);

    // Adopt via --adopt CLI flag + inspect --contracts.
    const withAdopt = runCli([totalTs, "--project", dir, "--adopt", contractDts, "--contracts"], dir, isolatedEnv);
    assert.equal(withAdopt.status, 0, withAdopt.stderr || withAdopt.stdout);
    const adoptedJson: unknown = JSON.parse(withAdopt.stdout);
    assert.equal(fieldOf(adoptedJson, "status"), "verified");
    assert.match(withAdopt.stderr, /supplied by user project — not verified or endorsed by TScert/);
    assert.match(withAdopt.stderr, /checked @pin: \.\/format\.mjs sha256:/);
    assert.match(withAdopt.stderr, /@tests \(not run by verification; user-recorded\): \.\/format\.contract\.test\.mts/);

    // Verify JSON contracts attribution directly.
    const contractsObj = fieldOf(adoptedJson, "contracts");
    const entries = fieldOf(contractsObj, "entries");
    assert.ok(Array.isArray(entries));
    const formatEntry = entries.find((e: unknown) => fieldOf(e, "name") === "format");
    assert.ok(formatEntry, "format entry present in --contracts JSON");
    assert.equal(fieldOf(formatEntry, "supplier"), "user");
    assert.equal(fieldOf(formatEntry, "spec"), "userContracts");
    const uc = fieldOf(formatEntry, "userContract");
    assert.ok(uc && typeof uc === "object");
    assert.equal(fieldOf(uc, "overrides"), null);

    // Adopt via tscert.contracts.json manifest + inspect --contracts=ts.
    writeFileSync(join(dir, "tscert.contracts.json"), JSON.stringify({ contracts: ["format.d.ts"] }, null, 2) + "\n");
    const withManifest = runCli([totalTs, "--project", dir, "--contracts=ts"], dir, isolatedEnv);
    assert.equal(withManifest.status, 0, withManifest.stderr || withManifest.stdout);
    assert.match(withManifest.stderr, /supplied by user project — not verified or endorsed by TScert/);
    assert.match(withManifest.stderr, /declare function format/);

    // Verify warm stage-store replay, then cache invalidation on contract edit AND @pin edit!
    const warm1 = runCli([totalTs, "--project", dir], dir, isolatedEnv);
    assert.equal(warm1.status, 0);
    const warm1Artifacts = String(fieldOf(JSON.parse(warm1.stdout), "artifacts"));
    assert.equal(parseExecution(warm1Artifacts), "replayed", "second identical run replays parse stage");

    // Edit the @pin JS file -> invalidates cache and fails closed with @pin mismatch!
    writeFileSync(formatJs, "export function format(x) { return String(x + 1); }\n");
    const afterPinEdit = runCli([totalTs, "--project", dir], dir, isolatedEnv);
    assert.equal(afterPinEdit.status, 1, "editing pinned JS file must invalidate cache and fail");
    const afterPinJson: unknown = JSON.parse(afterPinEdit.stdout);
    assert.equal(fieldOf(afterPinJson, "status"), "unsupported");
    assert.match(String(fieldOf(afterPinJson, "detail")), /@pin mismatch for \.\/format\.mjs/);
    const afterPinArtifacts = String(fieldOf(afterPinJson, "artifacts"));
    assert.equal(parseExecution(afterPinArtifacts), "executed", "pin edit must miss parse cache");

    // Restore JS file, edit contract to drop Effects<{}> -> invalidates cache and refuses total!
    writeFileSync(formatJs, formatImpl);
    writeFileSync(contractDts, contractText.replace("Effects<{}, string>", "string"));
    const afterContractEdit = runCli([totalTs, "--project", dir], dir, isolatedEnv);
    assert.equal(afterContractEdit.status, 1, "weakening contract must invalidate cache and refuse total");
    assert.equal(fieldOf(JSON.parse(afterContractEdit.stdout), "status"), "unverified");
    console.log("user contracts [1/7]: total example, --contracts attribution, and stage-store invalidation");
  }

  // -------------------------------------------------------------------------
  // 2. Property 10: Movable contracts (node:path basename moved to user space)
  // -------------------------------------------------------------------------
  {
    const dir = makeProjectDir(scratch, "movable-contract", {
      types: ["node"],
      typeRoots: [join(repo, "tools", "node_modules", "@types")],
    });
    const usePathTs = join(dir, "use-path.ts");
    writeFileSync(usePathTs, [
      'import { basename } from "node:path";',
      "export function totalNames(paths: string[]): number {",
      "  let n = 0;",
      "  for (let i = 0; i < paths.length; i++) {",
      "    const b = basename(paths[i]!);",
      "    n += b.length + paths[i]!.length;",
      "  }",
      "  return n;",
      "}",
      "",
    ].join("\n"));

    // Extract the exact built-in `basename` contract from TScert's own `tools/contracts/node-modules.d.ts`!
    const builtinNodeModules = readFileSync(join(repo, "tools", "contracts", "node-modules.d.ts"), "utf8");
    const pathBlockMatch = /declare module "node:path" \{[\s\S]*?\n\}/.exec(builtinNodeModules);
    assert.ok(pathBlockMatch, "locate node:path block in tools/contracts/node-modules.d.ts");
    const basenameDeclMatch = /\/\*\*(?:(?!\/\*\*)[\s\S])*?\*\/\s*export function basename\([^;]+;/.exec(pathBlockMatch[0]);
    assert.ok(basenameDeclMatch, "locate basename contract in tools/contracts/node-modules.d.ts");

    const movedContractPath = join(dir, "moved-path-basename.d.ts");
    writeFileSync(movedContractPath, `declare module "node:path" {\n  ${basenameDeclMatch[0]}\n}\n`);

    const tsconfig = join(dir, "tsconfig.json");
    // Run A: built-in TScert contract.
    const runBuiltin = check(usePathTs, tsconfig, false, undefined, true, { omitted: [], select: null });
    try {
      assert.equal(runBuiltin.status, "verified", "built-in node:path basename verifies");
      const builtinFragment = readFileSync(join(runBuiltin.artifacts, "fragment.json"), "utf8");
      const builtinDoc = readFragmentFile(join(runBuiltin.artifacts, "fragment.json")).declarations;
      const builtinContracts = contractsOf(runBuiltin.contractReads ?? [], builtinDoc, runBuiltin.contractProvenance);
      const builtinBasename = builtinContracts.entries.find((e) => e.name === "basename");
      assert.ok(builtinBasename, "basename reported in built-in run");
      assert.equal(builtinBasename.supplier, "tscert");
      assert.equal(builtinBasename.spec, "libraryModules");

      // Run B: remove `node:path` `basename` from BuiltinContractSet and supply the exact same contract as user-adopted!
      const base = defaultBuiltinContracts();
      const withoutBasename: BuiltinContractSet = {
        ...base,
        modules: base.modules.filter((m) => !(m.module === "path" && m.name === "basename")),
      };
      const movedActive = mergeActiveContracts(
        [{ path: movedContractPath, display: "moved-path-basename.d.ts", source: "cli" }],
        withoutBasename,
      );
      const runUser = check(usePathTs, tsconfig, false, undefined, true, {
        omitted: [],
        select: null,
        adopted: [movedContractPath],
        activeContracts: movedActive,
      });
      try {
        assert.equal(runUser.status, "verified", "user-moved node:path basename verifies identically");
        const userFragment = readFileSync(join(runUser.artifacts, "fragment.json"), "utf8");
        assert.equal(userFragment, builtinFragment, "Property 10: Fragment JSON is byte-for-byte identical when moving contract");
        assert.deepEqual(runUser.units, runBuiltin.units, "Property 10: unit verdicts are identical");

        const userDoc = readFragmentFile(join(runUser.artifacts, "fragment.json")).declarations;
        const userContracts = contractsOf(runUser.contractReads ?? [], userDoc, runUser.contractProvenance);
        const userBasename = userContracts.entries.find((e) => e.name === "basename");
        assert.ok(userBasename, "basename reported in user-moved run");
        assert.equal(userBasename.supplier, "user");
        assert.equal(userBasename.spec, "userContracts");
        assert.equal(userBasename.userContract?.file, "moved-path-basename.d.ts");
        assert.deepEqual(userBasename.type, builtinBasename.type, "stated contract type is identical");

        const textOut = contractsText(userContracts);
        assert.match(textOut, /supplied by user project — not verified or endorsed by TScert/);
        assert.match(textOut, /contract: moved-path-basename\.d\.ts:/);
        const tsOut = contractsDeclarations(runUser.contractReads ?? [], userDoc, runUser.contractProvenance);
        assert.match(tsOut, /supplied by user project — not verified or endorsed by TScert/);
      } finally {
        runUser[Symbol.dispose]();
      }
    } finally {
      runBuiltin[Symbol.dispose]();
    }
    console.log("user contracts [2/7]: Property 10 movable contract (identical Fragment & verdicts, attribution differs)");
  }

  // -------------------------------------------------------------------------
  // 3. Property 5: Explicit adoption & safe sharing from node_modules/
  // -------------------------------------------------------------------------
  {
    const dir = makeProjectDir(scratch, "dep-sharing");
    const pkgDir = join(dir, "node_modules", "mini-fmt");
    mkdirSync(join(pkgDir, "contracts"), { recursive: true });
    writeFileSync(join(pkgDir, "package.json"), JSON.stringify({
      name: "mini-fmt",
      version: "1.2.3",
      types: "./index.d.ts",
      main: "./index.mjs",
    }, null, 2) + "\n");
    writeFileSync(join(pkgDir, "index.d.ts"), "export declare function fmt(n: number): string;\n");
    writeFileSync(join(pkgDir, "index.mjs"), "export function fmt(n) { return String(n); }\n");

    const depContract = [
      "/**",
      " * @package mini-fmt@1.2.3",
      " */",
      'declare module "mini-fmt" {',
      "  /**",
      "   * @spec Pure number-to-string conversion; mutates no heap state.",
      "   * @reviewed export declare function fmt(n: number): string;",
      "   */",
      "  export function fmt(n: number): Effects<{}, string>;",
      "}",
      "",
    ].join("\n");
    const depContractFile = join(pkgDir, "contracts", "mini-fmt.d.ts");
    writeFileSync(depContractFile, depContract);
    // Dependency ships its own tscert.contracts.json — MUST NEVER be auto-adopted!
    writeFileSync(join(pkgDir, "tscert.contracts.json"), JSON.stringify({ contracts: ["contracts/mini-fmt.d.ts"] }) + "\n");

    const appTs = join(dir, "app.ts");
    writeFileSync(appTs, [
      'import { fmt } from "mini-fmt";',
      "export function sumFmt(xs: number[]): number {",
      "  let n = 0;",
      "  for (let i = 0; i < xs.length; i++) {",
      "    fmt(xs[i]!);",
      "    n += xs[i]!;",
      "  }",
      "  return n;",
      "}",
      "",
    ].join("\n"));

    // Without project adoption: MUST fail (dependency contract is NOT auto-adopted).
    const unAdopted = runCli([appTs, "--project", dir], dir, isolatedEnv);
    assert.equal(unAdopted.status, 1, "dependency contract in node_modules must never auto-adopt");
    assert.equal(fieldOf(JSON.parse(unAdopted.stdout), "status"), "unverified");

    // Adopting from node_modules/ WITHOUT sha256: MUST be refused.
    writeFileSync(join(dir, "tscert.contracts.json"), JSON.stringify({
      contracts: ["node_modules/mini-fmt/contracts/mini-fmt.d.ts"],
    }) + "\n");
    const noSha = runCli([appTs, "--project", dir], dir, isolatedEnv);
    assert.equal(noSha.status, 1, "adopting node_modules contract without sha256 must be refused");
    assert.match(String(fieldOf(JSON.parse(noSha.stdout), "detail")), /requires a pinned "sha256"/);

    // Adopting from node_modules/ WITH exact sha256: succeeds and reports @package!
    writeFileSync(join(dir, "tscert.contracts.json"), JSON.stringify({
      contracts: [{ path: "node_modules/mini-fmt/contracts/mini-fmt.d.ts", sha256: sha256(depContract) }],
    }) + "\n");
    const pinnedOk = runCli([appTs, "--project", dir, "--contracts"], dir, isolatedEnv);
    assert.equal(pinnedOk.status, 0, pinnedOk.stderr || pinnedOk.stdout);
    assert.equal(fieldOf(JSON.parse(pinnedOk.stdout), "status"), "verified");
    assert.match(pinnedOk.stderr, /checked @package: mini-fmt@1\.2\.3/);

    // Bumping installed package version in package.json -> @package pin mismatch!
    writeFileSync(join(pkgDir, "package.json"), JSON.stringify({
      name: "mini-fmt",
      version: "1.2.4",
      types: "./index.d.ts",
      main: "./index.mjs",
    }, null, 2) + "\n");
    const stalePkg = runCli([appTs, "--project", dir], dir, isolatedEnv);
    assert.equal(stalePkg.status, 1, "package version bump must fail @package pin");
    assert.match(String(fieldOf(JSON.parse(stalePkg.stdout), "detail")), /@package pin mismatch/);

    // Restore package version, then tamper with dependency contract -> manifest sha256 mismatch!
    writeFileSync(join(pkgDir, "package.json"), JSON.stringify({
      name: "mini-fmt",
      version: "1.2.3",
      types: "./index.d.ts",
      main: "./index.mjs",
    }, null, 2) + "\n");
    writeFileSync(depContractFile, `${depContract}// tampered\n`);
    const tampered = runCli([appTs, "--project", dir], dir, isolatedEnv);
    assert.equal(tampered.status, 1, "tampered shared contract must fail manifest sha256");
    assert.match(String(fieldOf(JSON.parse(tampered.stdout), "detail")), /sha256 mismatch/);
    console.log("user contracts [3/7]: explicit adoption, no auto-adopt from node_modules, sha256 & @package pins");
  }

  // -------------------------------------------------------------------------
  // 4. Diagnostics, Scope exclusions, Overlap/@override, Unrepresented clauses
  // -------------------------------------------------------------------------
  {
    const dir = makeProjectDir(scratch, "diagnostics");
    const contractsDir = join(dir, "contracts");
    mkdirSync(contractsDir, { recursive: true });
    const simpleTs = join(dir, "simple.ts");
    writeFileSync(simpleTs, [
      "declare function f(x: number): string;",
      "export function useF(x: number): string { return f(x); }",
      "",
    ].join("\n"));

    const expectAdoptRefusal = (label: string, content: string, pattern: RegExp): void => {
      const file = join(contractsDir, `${label}.d.ts`);
      writeFileSync(file, content);
      const res = runCli([simpleTs, "--project", dir, "--adopt", file], dir, isolatedEnv);
      assert.equal(res.status, 1, `${label} must be refused`);
      const detail = String(fieldOf(JSON.parse(res.stdout), "detail"));
      assert.match(detail, pattern, `${label}: unexpected diagnostic: ${detail}`);
    };

    // Malformed: missing @spec
    expectAdoptRefusal("missing-spec", [
      "/**",
      " * @origin ambient",
      " * @reviewed declare function f(x: number): string;",
      " */",
      "declare function f(x: number): Effects<{}, string>;",
    ].join("\n"), /missing.*@spec|spec/i);

    // Malformed: unknown tag
    expectAdoptRefusal("unknown-tag", [
      "/**",
      " * @origin ambient",
      " * @spec Pure.",
      " * @bogusTag nope",
      " * @reviewed declare function f(x: number): string;",
      " */",
      "declare function f(x: number): Effects<{}, string>;",
    ].join("\n"), /unknown.*@bogusTag|bogusTag/i);

    // Stale @reviewed text
    expectAdoptRefusal("stale-reviewed", [
      "/**",
      " * @origin ambient",
      " * @spec Pure.",
      " * @reviewed declare function f(x: string): string;",
      " */",
      "declare function f(x: number): Effects<{}, string>;",
    ].join("\n"), /@reviewed|does not match/i);

    // Unrepresented @requires clause refused (Property 8)
    expectAdoptRefusal("bad-requires", [
      "/**",
      " * @origin ambient",
      " * @spec Pure.",
      " * @requires Math.sin(x) === 0",
      " * @reviewed declare function f(x: number): string;",
      " */",
      "declare function f(x: number): Effects<{}, string>;",
    ].join("\n"), /Math\.sin\(x\) === 0|an atom compares/i);

    // Forbidden language-level constructs (Scope)
    expectAdoptRefusal("forbidden-lowering", [
      "/**",
      " * @origin ambient",
      " * @spec Pure.",
      " * @lowering test",
      " * @reviewed declare function f(x: number): string;",
      " */",
      "declare function f(x: number): Effects<{}, string>;",
    ].join("\n"), /@lowering|language-level/);

    expectAdoptRefusal("forbidden-intrinsics", [
      "interface Intrinsics {",
      "  /**",
      "   * @spec Not allowed.",
      "   * @intrinsic %Fake%",
      "   */",
      "  fake(): Effects<{}, void>;",
      "}",
    ].join("\n"), /Intrinsics|@intrinsic|language-level/);

    expectAdoptRefusal("forbidden-openread", [
      "type OpenReadTest = {",
      "  /**",
      "   * @openRead",
      "   */",
      "  readonly foo: string;",
      "};",
    ].join("\n"), /@openRead|language-level/);

    // Overlap with TScert built-in refused without @override
    expectAdoptRefusal("accidental-overlap", [
      "declare namespace Math {",
      "  /**",
      "   * @spec ECMA-262 sec-math.abs",
      "   * @reviewed abs(x: number): number;",
      "   */",
      "  function abs(x: number): Effects<{}, number>;",
      "}",
    ].join("\n"), /overlaps built-in|overlaps TScert's built-in/);

    // @override allowed on non-@lowering built-in (`Math.abs`) and surfaces `overrides:` in --contracts!
    const overrideMathFile = join(contractsDir, "override-math.d.ts");
    writeFileSync(overrideMathFile, [
      "declare namespace Math {",
      "  /**",
      "   * @override",
      "   * @spec User-audited Math.abs override.",
      "   * @reviewed abs(x: number): number;",
      "   */",
      "  function abs(x: number): Effects<{}, number>;",
      "}",
      "",
    ].join("\n"));
    const useAbsTs = join(dir, "use-abs.ts");
    writeFileSync(useAbsTs, "export function absVal(x: number): number { return Math.abs(x); }\n");
    const overrideRun = runCli([useAbsTs, "--project", dir, "--adopt", overrideMathFile, "--contracts"], dir, isolatedEnv);
    assert.equal(overrideRun.status, 0, overrideRun.stderr || overrideRun.stdout);
    assert.match(overrideRun.stderr, /overrides:/);

    // @override REFUSED on a @lowering built-in (`Array.isArray`)
    expectAdoptRefusal("override-lowering", [
      "declare const Array: {",
      "  /**",
      "   * @override",
      "   * @spec Attempt to override lowering built-in.",
      "   * @reviewed isArray(arg: any): arg is any[];",
      "   */",
      "  isArray(arg: unknown): boolean;",
      "};",
    ].join("\n"), /@lowering|cannot override/);

    console.log("user contracts [4/7]: malformed, stale pins, Scope exclusions, and overlap/@override diagnostics");
  }

  // -------------------------------------------------------------------------
  // 5. Property 8: Caller @requires enforced on a user-adopted contract
  // -------------------------------------------------------------------------
  {
    const dir = makeProjectDir(scratch, "caller-requires");
    const contractFile = join(dir, "clamped.d.ts");
    writeFileSync(contractFile, [
      "/**",
      " * @origin ambient",
      " * @spec Pure lookup on non-negative safe integer index.",
      " * @requires safeInteger(n) && 0 <= n",
      " * @reviewed declare function nonNegLabel(n: number): string;",
      " */",
      "declare function nonNegLabel(n: number): Effects<{}, string>;",
      "",
    ].join("\n"));

    const goodCaller = join(dir, "good.ts");
    writeFileSync(goodCaller, [
      "declare function nonNegLabel(n: number): string;",
      "export function ok(xs: number[]): string {",
      "  return nonNegLabel(xs.length);",
      "}",
      "",
    ].join("\n"));
    const badCaller = join(dir, "bad.ts");
    writeFileSync(badCaller, [
      "declare function nonNegLabel(n: number): string;",
      "export function bad(n: number): string {",
      "  return nonNegLabel(n);",
      "}",
      "",
    ].join("\n"));

    const goodRes = runCli([goodCaller, "--project", dir, "--adopt", contractFile], dir, isolatedEnv);
    assert.equal(goodRes.status, 0, goodRes.stderr || goodRes.stdout);
    assert.equal(fieldOf(JSON.parse(goodRes.stdout), "status"), "verified");

    const badRes = runCli([badCaller, "--project", dir, "--adopt", contractFile], dir, isolatedEnv);
    assert.equal(badRes.status, 1, "caller violating user contract @requires must be refused");
    assert.equal(fieldOf(JSON.parse(badRes.stdout), "status"), "unverified");
    console.log("user contracts [5/7]: caller @requires checked on user-adopted contract (positive + negative)");
  }

  // -------------------------------------------------------------------------
  // 6. Property 1: CLI toolkit (`scaffold`, `check`, `pin`, `test`) & harness
  // -------------------------------------------------------------------------
  {
    const dir = makeProjectDir(scratch, "cli-toolkit");
    const src = join(dir, "src.ts");
    const impl = join(dir, "impl.mjs");
    const outDts = join(dir, "src.contract.d.ts");
    writeFileSync(src, "declare function doubleInt(n: number): number;\nexport function f(): number { return doubleInt(3); }\n");
    writeFileSync(impl, "export function doubleInt(n) { return n * 2; }\n");

    // scaffold --source --impl --out
    const scaf = runCli(["contracts", "scaffold", "--source", src, "--name", "doubleInt", "--impl", impl, "--out", outDts], dir);
    assert.equal(scaf.status, 0, scaf.stderr || scaf.stdout);
    const scafText = readFileSync(outDts, "utf8");
    assert.match(scafText, /@origin ambient/);
    assert.match(scafText, /@reviewed declare function doubleInt\(n: number\): number;/);
    assert.match(scafText, /@pin impl\.mjs sha256:/);

    // Refine scaffolded contract with Effects, @requires, @ensures, @tests
    const testScript = join(dir, "doubleInt.test.mts");
    writeFileSync(testScript, [
      `import { checkContract } from ${JSON.stringify(harnessUrl)};`,
      `import { doubleInt } from "./impl.mjs";`,
      `checkContract(new URL("./src.contract.d.ts", import.meta.url).pathname, { ambient: "doubleInt" }, [[0], [1], [5]], ([n]) => doubleInt(n));`,
      "",
    ].join("\n"));
    const refined = scafText
      .replace(/\* @spec .*/, "* @spec Doubles a non-negative integer without mutating any heap state.\n * @requires safeInteger(n) && 0 <= n\n * @ensures safeInteger(result) && 0 <= result\n * @tests ./doubleInt.test.mts")
      .replace("\ndeclare function doubleInt(n: number): number;", "\ndeclare function doubleInt(n: number): Effects<{}, number>;");
    writeFileSync(outDts, refined);

    // contracts check
    const chk = runCli(["contracts", "check", outDts], dir);
    assert.equal(chk.status, 0, chk.stderr || chk.stdout);
    assert.match(chk.stdout, /Strict TypeScript typecheck against TScert contract types: OK/);
    assert.match(chk.stdout, /TScert does not prove the outside JavaScript satisfies the contract/);

    // contracts pin --check (clean)
    const pinOk = runCli(["contracts", "pin", outDts, "--check"], dir);
    assert.equal(pinOk.status, 0, pinOk.stderr || pinOk.stdout);

    // Edit impl -> pin --check fails -> pin --write updates -> pin --check passes
    writeFileSync(impl, "export function doubleInt(n) { return n + n; }\n");
    const pinDrift = runCli(["contracts", "pin", outDts, "--check"], dir);
    assert.equal(pinDrift.status, 1, "pin --check must fail after impl edit");
    assert.match(pinDrift.stderr, /sha256 mismatch/);

    const pinWrite = runCli(["contracts", "pin", outDts, "--write"], dir);
    assert.equal(pinWrite.status, 0, pinWrite.stderr || pinWrite.stdout);
    assert.match(pinWrite.stdout, /re-audit every updated implementation/);

    const pinFixed = runCli(["contracts", "pin", outDts, "--check"], dir);
    assert.equal(pinFixed.status, 0, pinFixed.stderr || pinFixed.stdout);

    // contracts test
    const testRun = runCli(["contracts", "test", outDts], dir);
    assert.equal(testRun.status, 0, testRun.stderr || testRun.stdout);
    assert.match(testRun.stdout, /PASS/);
    assert.match(testRun.stdout, /evidence for your audit, not proof/);

    // Direct harness failure checks: (a) violated @ensures, (b) mutated array under pure Effects<{}>
    assert.throws(
      () => checkContract(outDts, { ambient: "doubleInt" }, [[3]], () => -1),
      /doubleInt/,
      "checkContract must fail when implementation violates @ensures",
    );
    const pureArrContract = join(dir, "pure-arr.d.ts");
    writeFileSync(pureArrContract, [
      "/**",
      " * @origin ambient",
      " * @spec Pure array reader.",
      " * @reviewed declare function sumArr(xs: number[]): number;",
      " */",
      "declare function sumArr(xs: number[]): Effects<{}, number>;",
      "",
    ].join("\n"));
    assert.throws(
      () => checkContract(pureArrContract, { ambient: "sumArr" }, [[[1, 2, 3]]], ([xs]) => { xs.push(4); return 6; }),
      /violating frame/,
      "checkContract must fail when implementation mutates an array claimed pure",
    );

    // scaffold --package
    const pkgDir = join(dir, "node_modules", "toy-lib");
    mkdirSync(pkgDir, { recursive: true });
    writeFileSync(join(pkgDir, "package.json"), JSON.stringify({ name: "toy-lib", version: "2.0.0", types: "./index.d.ts" }) + "\n");
    writeFileSync(join(pkgDir, "index.d.ts"), "export declare function greet(name: string): string;\n");
    const pkgScaf = runCli(["contracts", "scaffold", "--package", "toy-lib", "--from", dir], dir);
    assert.equal(pkgScaf.status, 0, pkgScaf.stderr || pkgScaf.stdout);
    assert.match(pkgScaf.stdout, /@package toy-lib@2\.0\.0/);
    assert.match(pkgScaf.stdout, /declare module "toy-lib"/);
    assert.match(pkgScaf.stdout, /@reviewed export declare function greet\(name: string\): string;/);

    console.log("user contracts [6/7]: CLI toolkit (scaffold, check, pin, test) and checkContract harness");
  }

  console.log("user contracts [7/7]: all checks passed");
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
