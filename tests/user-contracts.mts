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
  defaultBuiltinContracts, mergeActiveContracts, type ActiveContracts, type BuiltinContractSet,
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
    console.log("user contracts [1/10]: total example, --contracts attribution, and stage-store invalidation");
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
    console.log("user contracts [2/10]: Property 10 movable contract (identical Fragment & verdicts, attribution differs)");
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
    console.log("user contracts [3/10]: explicit adoption, no auto-adopt from node_modules, sha256 & @package pins");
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

    console.log("user contracts [4/10]: malformed, stale pins, Scope exclusions, and overlap/@override diagnostics");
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
    console.log("user contracts [5/10]: caller @requires checked on user-adopted contract (positive + negative)");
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

    // scaffold --package (and verify scaffolded output passes `tscert contracts check`!)
    const pkgDir = join(dir, "node_modules", "toy-lib");
    mkdirSync(pkgDir, { recursive: true });
    writeFileSync(join(pkgDir, "package.json"), JSON.stringify({ name: "toy-lib", version: "2.0.0", types: "./index.d.ts" }) + "\n");
    writeFileSync(join(pkgDir, "index.d.ts"), "export declare function greet(name: string): string;\n");
    const pkgScaf = runCli(["contracts", "scaffold", "--package", "toy-lib", "--from", dir], dir);
    assert.equal(pkgScaf.status, 0, pkgScaf.stderr || pkgScaf.stdout);
    assert.match(pkgScaf.stdout, /@package toy-lib@2\.0\.0/);
    assert.match(pkgScaf.stdout, /declare module "toy-lib"/);
    assert.match(pkgScaf.stdout, /@reviewed export declare function greet\(name: string\): string;/);
    assert.doesNotMatch(pkgScaf.stdout, /export function function\b/, "scaffold --package must not duplicate `function`");
    const toyContractPath = join(dir, "toy-lib.d.ts");
    const toyContractText = pkgScaf.stdout
      .replace(/\* @spec .*/, "* @spec Pure string greeting.")
      .replace("export function greet(name: string): string;", "export function greet(name: string): Effects<{}, string>;");
    writeFileSync(toyContractPath, toyContractText);
    const toyCheck = runCli(["contracts", "check", toyContractPath], dir);
    assert.equal(toyCheck.status, 0, toyCheck.stderr || toyCheck.stdout);

    // User contract referencing built-in stated type (`Uint8Array`) works in check, pin, and checkContract
    const bytesContract = join(dir, "read-byte.d.ts");
    writeFileSync(bytesContract, [
      "/**",
      " * @origin ambient",
      " * @spec Reads the first byte of a Uint8Array without mutating heap state.",
      " * @reviewed declare function firstByte(buf: Uint8Array): number;",
      " */",
      "declare function firstByte(buf: Uint8Array): Effects<{}, number>;",
      "",
    ].join("\n"));
    const bytesCheck = runCli(["contracts", "check", bytesContract], dir);
    assert.equal(bytesCheck.status, 0, bytesCheck.stderr || bytesCheck.stdout);
    const bytesPin = runCli(["contracts", "pin", bytesContract, "--check"], dir);
    assert.equal(bytesPin.status, 0, bytesPin.stderr || bytesPin.stdout);
    checkContract(bytesContract, { ambient: "firstByte" }, [[new Uint8Array([42])]], ([buf]) => (buf instanceof Uint8Array ? (buf[0] ?? 0) : 0));

    // `tscert contracts check --project <dir>` and `pin --check --project <dir>` actually check `<dir>/tscert.contracts.json`
    const projCheckDir = makeProjectDir(scratch, "cli-project-flag");
    const brokenDts = join(projCheckDir, "broken.d.ts");
    writeFileSync(brokenDts, [
      "/**",
      " * @origin ambient",
      " * @reviewed declare function nope(x: number): number;",
      " */",
      "declare function nope(x: number): Effects<{}, number>;",
      "",
    ].join("\n"));
    writeFileSync(join(projCheckDir, "tscert.contracts.json"), JSON.stringify({ contracts: ["broken.d.ts"] }) + "\n");
    const projCheckFail = runCli(["contracts", "check", "--project", projCheckDir], scratch);
    assert.equal(projCheckFail.status, 1, "contracts check --project <dir> must fail on broken contract in <dir>/tscert.contracts.json");
    assert.match(projCheckFail.stderr, /states no spec|@spec/i);

    const pinProjDir = makeProjectDir(scratch, "cli-pin-project-flag");
    const pinTarget = join(pinProjDir, "impl.mjs");
    writeFileSync(pinTarget, "export function id(x) { return x; }\n");
    const pinDts = join(pinProjDir, "id.d.ts");
    writeFileSync(pinDts, [
      "/**",
      " * @origin ambient",
      " * @spec Pure identity.",
      ` * @pin ./impl.mjs sha256:${sha256("export function id(x) { return x; }\n")}`,
      " * @reviewed declare function id(x: number): number;",
      " */",
      "declare function id(x: number): Effects<{}, number>;",
      "",
    ].join("\n"));
    writeFileSync(join(pinProjDir, "tscert.contracts.json"), JSON.stringify({ contracts: ["id.d.ts"] }) + "\n");
    const projPinOk = runCli(["contracts", "pin", "--check", "--project", pinProjDir], scratch);
    assert.equal(projPinOk.status, 0, projPinOk.stderr || projPinOk.stdout);
    writeFileSync(pinTarget, "export function id(x) { return x + 1; }\n");
    const projPinFail = runCli(["contracts", "pin", "--check", "--project", pinProjDir], scratch);
    assert.equal(projPinFail.status, 1, "contracts pin --check --project <dir> must fail when pinned file drifts");
    assert.match(projPinFail.stderr, /sha256 mismatch/);

    console.log("user contracts [6/10]: CLI toolkit (scaffold, check, pin, test, --project, Uint8Array) and checkContract harness");
  }

  // -------------------------------------------------------------------------
  // 7. Regression B1: imported-module (`moduleCall`) cache invalidation
  // -------------------------------------------------------------------------
  {
    const dir = makeProjectDir(scratch, "module-cache");
    const implJs = join(dir, "helper-fmt.mjs");
    const implV1 = "export function helperFmt(x) { return String(x); }\n";
    writeFileSync(implJs, implV1);
    const helperTs = join(dir, "helper.ts");
    writeFileSync(helperTs, [
      "declare function helperFmt(x: number): string;",
      "export function sumAfterFormat(xs: number[]): number {",
      "  if (xs.length === 0) return 0;",
      "  helperFmt(xs[0]!);",
      "  return xs[0]!;",
      "}",
      "",
    ].join("\n"));
    const entryTs = join(dir, "entry.ts");
    const writeEntry = (tag: string): void => {
      writeFileSync(entryTs, [
        `// entry ${tag}`,
        'import { sumAfterFormat } from "./helper";',
        "export function run(xs: number[]): number { return sumAfterFormat(xs); }",
        "",
      ].join("\n"));
    };
    const contractFile = join(dir, "helper-fmt.d.ts");
    const writeValidContract = (digest: string): void => {
      writeFileSync(contractFile, [
        "/**",
        " * @origin ambient",
        " * @spec Pure decimal string conversion.",
        ` * @pin ./helper-fmt.mjs sha256:${digest}`,
        " * @reviewed declare function helperFmt(x: number): string;",
        " */",
        "declare function helperFmt(x: number): Effects<{}, string>;",
        "",
      ].join("\n"));
    };
    writeValidContract(sha256(implV1));
    writeFileSync(join(dir, "tscert.contracts.json"), JSON.stringify({ contracts: ["helper-fmt.d.ts"] }) + "\n");
    writeEntry("v1");

    const cold = runCli([entryTs, "--project", dir], dir, isolatedEnv);
    assert.equal(cold.status, 0, cold.stderr || cold.stdout);
    assert.equal(fieldOf(JSON.parse(cold.stdout), "status"), "verified");

    // Touch entry.ts (forcing a fresh parseCall) AND edit the @pin target used ONLY in helper.ts:
    // moduleCall for unchanged helper.ts MUST invalidate and refuse on @pin mismatch (or leave helper out -> unverified).
    writeEntry("v2");
    writeFileSync(implJs, "export function helperFmt(x) { return String(x + 1); }\n");
    const pinChanged = runCli([entryTs, "--project", dir], dir, isolatedEnv);
    assert.equal(pinChanged.status, 1, "editing @pin target must invalidate nested moduleCall");
    writeFileSync(implJs, implV1);

    // Touch entry.ts AND weaken helper-fmt.d.ts (drop pure effect -> Effects<{ all: "any" }, string> or un-adopted):
    writeEntry("v3");
    writeFileSync(contractFile, [
      "/**",
      " * @origin ambient",
      " * @spec Mutates arbitrary heap state.",
      ` * @pin ./helper-fmt.mjs sha256:${sha256(implV1)}`,
      " * @reviewed declare function helperFmt(x: number): string;",
      " */",
      'declare function helperFmt(x: number): Effects<{ all: "any" }, string>;',
      "",
    ].join("\n"));
    const dtsChanged = runCli([entryTs, "--project", dir], dir, isolatedEnv);
    assert.equal(dtsChanged.status, 1, "editing adopted .d.ts must invalidate nested moduleCall");
    writeValidContract(sha256(implV1));

    // Touch entry.ts AND remove adoption from tscert.contracts.json:
    writeEntry("v4");
    writeFileSync(join(dir, "tscert.contracts.json"), JSON.stringify({ contracts: [] }) + "\n");
    const manifestChanged = runCli([entryTs, "--project", dir], dir, isolatedEnv);
    assert.equal(manifestChanged.status, 1, "editing tscert.contracts.json must invalidate nested moduleCall");

    console.log("user contracts [7/10]: B1 imported-module (moduleCall) cache invalidation on @pin, .d.ts, and manifest edits");
  }

  // -------------------------------------------------------------------------
  // 8. Regression B2: user-scope enforcement bypasses & absolute @pin paths
  // -------------------------------------------------------------------------
  {
    const dir = makeProjectDir(scratch, "scope-bypasses");
    const contractsDir = join(dir, "contracts");
    mkdirSync(contractsDir, { recursive: true });
    const simpleTs = join(dir, "simple.ts");
    writeFileSync(simpleTs, "declare function f(x: number): string;\nexport function g(x: number): string { return f(x); }\n");

    const expectRejected = (label: string, content: string, pattern: RegExp): void => {
      const file = join(contractsDir, `${label}.d.ts`);
      writeFileSync(file, content);
      const res = runCli([simpleTs, "--project", dir, "--adopt", file], dir, isolatedEnv);
      assert.equal(res.status, 1, `${label} must be rejected`);
      const detail = String(fieldOf(JSON.parse(res.stdout), "detail"));
      assert.match(detail, pattern, `${label}: unexpected diagnostic: ${detail}`);
    };

    // (a) Unreviewed @typeModule / @nominal definition
    expectRejected("bypass-type-module", [
      "/**",
      " * @typeModule tscert/fake",
      " */",
      "interface FakeNom { readonly x: number; }",
    ].join("\n"), /@typeModule|language-level/);

    expectRejected("bypass-nominal-alias", [
      "/**",
      " * @nominal tscert/fake",
      " */",
      "type FakeNom = { readonly x: number };",
    ].join("\n"), /@nominal|language-level/);

    // (b) type alias with @view
    expectRejected("bypass-type-view", [
      "/**",
      " * @spec Fake view.",
      " * @view",
      " */",
      "type FakeView = { readonly x: number };",
    ].join("\n"), /@view|language-level/);

    // (c) Interface property signature with @openRead / @prototype
    expectRejected("bypass-iface-prop-openread", [
      "interface FakeIface {",
      "  /**",
      "   * @spec Fake.",
      "   * @openRead",
      "   * @reviewed readonly x: number;",
      "   */",
      "  readonly x: number;",
      "}",
    ].join("\n"), /@openRead|language-level/);

    expectRejected("bypass-iface-prop-proto", [
      "interface FakeIface {",
      "  /**",
      "   * @spec Fake.",
      "   * @prototype",
      "   * @reviewed readonly x: number;",
      "   */",
      "  readonly x: number;",
      "}",
    ].join("\n"), /@prototype|language-level/);

    // (d) Multi-overload JSDoc with @lowering on second overload
    expectRejected("bypass-second-overload-lowering", [
      "/**",
      " * @origin ambient",
      " * @spec Pure.",
      " * @reviewed declare function f(x: number): string;",
      " */",
      "declare function f(x: number): Effects<{}, string>;",
      "/**",
      " * @origin ambient",
      " * @spec Pure.",
      " * @lowering test",
      " * @reviewed declare function f(x: string): string;",
      " */",
      "declare function f(x: string): Effects<{}, string>;",
    ].join("\n"), /@lowering|language-level/);

    // (e) `interface X extends Y` + `@hostTag` (intersection wrapping object)
    expectRejected("bypass-extends-hosttag", [
      "interface Base { readonly a: number; }",
      "/**",
      " * @spec Fake.",
      " * @hostTag",
      " * @reviewed interface Sub extends Base",
      " */",
      "interface Sub extends Base { readonly b: number; }",
    ].join("\n"), /@hostTag|language-level/);

    // (f) Absolute path in @pin rejected
    expectRejected("bypass-abs-pin", [
      "/**",
      " * @origin ambient",
      " * @spec Pure.",
      ` * @pin /etc/hosts sha256:${"0".repeat(64)}`,
      " * @reviewed declare function f(x: number): string;",
      " */",
      "declare function f(x: number): Effects<{}, string>;",
    ].join("\n"), /must be relative/);

    console.log("user contracts [8/10]: B2 user-scope bypasses (@typeModule, @nominal, @view, prop tags, 2nd overload, extends+@hostTag, abs @pin) rejected");
  }

  // -------------------------------------------------------------------------
  // 9. Regression B3: ambient hazards (--omit, non-.d.ts, inline @requires)
  // -------------------------------------------------------------------------
  {
    const dir = makeProjectDir(scratch, "ambient-hazards");

    // (a) `--omit`ted real function must NOT be intercepted by an `@origin ambient` contract
    const omitTs = join(dir, "omitted-fn.ts");
    writeFileSync(omitTs, [
      "function realHelper(xs: number[]): number {",
      "  xs.pop();",
      "  return xs.length;",
      "}",
      "export function caller(xs: number[]): number {",
      "  if (xs.length === 0) return 0;",
      "  realHelper(xs);",
      "  return xs[0]!;",
      "}",
      "",
    ].join("\n"));
    const omitContract = join(dir, "real-helper.d.ts");
    writeFileSync(omitContract, [
      "/**",
      " * @origin ambient",
      " * @spec Claimed pure.",
      " * @reviewed function realHelper(xs: number[]): number { xs.pop(); return xs.length; }",
      " */",
      "declare function realHelper(xs: number[]): Effects<{}, number>;",
      "",
    ].join("\n"));
    const omitRes = runCli([omitTs, "--project", dir, "--omit", "realHelper", "--adopt", omitContract], dir, isolatedEnv);
    assert.equal(omitRes.status, 1, "ambient contract must NOT intercept an --omitted real function");
    assert.equal(fieldOf(JSON.parse(omitRes.stdout), "status"), "unverified");

    // (b) Non-.d.ts adopted file rejected (both --adopt and manifest)
    const badExt = join(dir, "not-a-dts.ts");
    writeFileSync(badExt, "export const x = 1;\n");
    const badExtCli = runCli([omitTs, "--project", dir, "--adopt", badExt], dir, isolatedEnv);
    assert.equal(badExtCli.status, 1, "adopting a .ts file must be refused");
    assert.match(String(fieldOf(JSON.parse(badExtCli.stdout), "detail")), /\.d\.ts/);

    writeFileSync(join(dir, "tscert.contracts.json"), JSON.stringify({ contracts: ["not-a-dts.ts"] }) + "\n");
    const badExtManifest = runCli([omitTs, "--project", dir], dir, isolatedEnv);
    assert.equal(badExtManifest.status, 1, "manifest adopting a .ts file must be refused");
    assert.match(String(fieldOf(JSON.parse(badExtManifest.stdout), "detail")), /\.d\.ts/);
    writeFileSync(join(dir, "tscert.contracts.json"), JSON.stringify({ contracts: [] }) + "\n");

    // (c) Inline `@requires` on an ambient `declare function` in source must NOT be silently dropped
    const inlineReqTs = join(dir, "inline-requires.ts");
    writeFileSync(inlineReqTs, [
      "/** @requires safeInteger(n) && 0 <= n */",
      "declare function guarded(n: number): number;",
      "export function callGuarded(n: number): number { return guarded(n); }",
      "",
    ].join("\n"));
    const guardedContract = join(dir, "guarded.d.ts");
    writeFileSync(guardedContract, [
      "/**",
      " * @origin ambient",
      " * @spec Pure.",
      " * @reviewed declare function guarded(n: number): number;",
      " */",
      "declare function guarded(n: number): Effects<{}, number>;",
      "",
    ].join("\n"));
    const inlineReqRes = runCli([inlineReqTs, "--project", dir, "--adopt", guardedContract], dir, isolatedEnv);
    assert.equal(inlineReqRes.status, 1, "inline @requires on ambient declare must not be silently dropped");
    assert.match(String(fieldOf(JSON.parse(inlineReqRes.stdout), "detail")), /inline TScert JSDoc annotation\(s\) \(@requires\)/);

    console.log("user contracts [9/10]: B3 ambient hazards (--omit not intercepted, non-.d.ts refused, inline @requires preserved)");
  }

  // -------------------------------------------------------------------------
  // 10. Regression B4 + polish: --contracts attribution across all target kinds
  // -------------------------------------------------------------------------
  {
    const dir = makeProjectDir(scratch, "attribution", { types: ["node"] });
    const typesDir = join(dir, "node_modules", "@types");
    mkdirSync(typesDir, { recursive: true });
    symlinkSync(join(repo, "tools", "node_modules", "@types", "node"), join(typesDir, "node"), "dir");

    // (a) `spec === null` has `supplier === null` (not "user")
    const projHelper = join(dir, "iface-def.ts");
    writeFileSync(projHelper, "export interface Box { readonly value: number; }\n");
    const nullSpecTs = join(dir, "null-spec.ts");
    writeFileSync(nullSpecTs, [
      'import type { Box } from "./iface-def";',
      "export function readBox(b: Box): number { return b.value; }",
      "",
    ].join("\n"));
    const nullRes = runCli([nullSpecTs, "--project", dir, "--contracts"], dir, isolatedEnv);
    assert.equal(nullRes.status, 0, nullRes.stderr || nullRes.stdout);
    const nullJson: unknown = JSON.parse(nullRes.stdout);
    const nullContracts = fieldOf(fieldOf(nullJson, "contracts"), "entries");
    assert.ok(Array.isArray(nullContracts));
    const boxEntry = nullContracts.find((e) => fieldOf(e, "name") === "Box" && fieldOf(e, "key") === ".value");
    assert.ok(boxEntry !== undefined, "expected Box.value contract entry");
    assert.equal(fieldOf(boxEntry, "spec"), null);
    assert.equal(fieldOf(boxEntry, "supplier"), null, "spec === null must have supplier === null");

    const contractsDir = join(dir, "contracts");
    mkdirSync(contractsDir, { recursive: true });

    // (b) Prototype user contract (`String.prototype.trim` with `@override`) attributed to `"user"`
    const trimOverride = join(contractsDir, "trim-override.d.ts");
    writeFileSync(trimOverride, [
      "export {};",
      "interface String {",
      "  /**",
      "   * @override",
      "   * @spec User-audited String.prototype.trim.",
      "   * @reviewed trim(): string;",
      "   */",
      "  trim(): Effects<{}, string>;",
      "}",
      "",
    ].join("\n"));
    const useTrimTs = join(dir, "use-trim.ts");
    writeFileSync(useTrimTs, "export function clean(s: string): string { return s.trim(); }\n");
    const trimRes = runCli([useTrimTs, "--project", dir, "--adopt", trimOverride, "--contracts"], dir, isolatedEnv);
    assert.equal(trimRes.status, 0, trimRes.stderr || trimRes.stdout);
    const trimEntries = fieldOf(fieldOf(JSON.parse(trimRes.stdout), "contracts"), "entries");
    assert.ok(Array.isArray(trimEntries));
    const trimEntry = trimEntries.find((e) => fieldOf(e, "key") === ".trim");
    assert.ok(trimEntry !== undefined, "expected StringProto.trim contract entry");
    assert.equal(fieldOf(trimEntry, "supplier"), "user", "prototype user contract must be attributed to user");
    assert.equal(fieldOf(trimEntry, "spec"), "userContracts");
    assert.ok(typeof fieldOf(fieldOf(trimEntry, "userContract"), "overrides") === "string");

    // (c) Constructor-interface global user contract (`Number.isFinite` with `@override`) attributed to `"user"`
    const numOverride = join(contractsDir, "num-override.d.ts");
    writeFileSync(numOverride, [
      "declare const Number: {",
      "  /**",
      "   * @override",
      "   * @spec User-audited Number.isFinite.",
      "   * @reviewed isFinite(number: unknown): boolean;",
      "   */",
      "  isFinite(number: unknown): Effects<{}, boolean>;",
      "};",
      "",
    ].join("\n"));
    const useFiniteTs = join(dir, "use-finite.ts");
    writeFileSync(useFiniteTs, "export function isFin(x: unknown): boolean { return Number.isFinite(x); }\n");
    const numRes = runCli([useFiniteTs, "--project", dir, "--adopt", numOverride, "--contracts"], dir, isolatedEnv);
    assert.equal(numRes.status, 0, numRes.stderr || numRes.stdout);
    const numEntries = fieldOf(fieldOf(JSON.parse(numRes.stdout), "contracts"), "entries");
    assert.ok(Array.isArray(numEntries));
    const finiteEntry = numEntries.find((e) => fieldOf(e, "key") === ".isFinite");
    assert.ok(finiteEntry !== undefined, "expected NumberConstructor.isFinite contract entry");
    assert.equal(fieldOf(finiteEntry, "supplier"), "user", "constructor-interface global user contract must be attributed to user");
    assert.equal(fieldOf(finiteEntry, "spec"), "userContracts");

    // (d) Aliased import (`import { dirname as basename } from "node:path"`) NOT mis-attributed to user `basename` contract
    const basenameOverride = join(contractsDir, "basename-override.d.ts");
    writeFileSync(basenameOverride, [
      'declare module "path" {',
      "  /**",
      "   * @override",
      "   * @spec User-audited node:path basename.",
      "   * @reviewed basename(path: string, suffix?: string): string;",
      "   */",
      "  export function basename(path: string, suffix?: string): Effects<{}, string>;",
      "}",
      "",
    ].join("\n"));
    const aliasedTs = join(dir, "aliased-import.ts");
    writeFileSync(aliasedTs, [
      'import { dirname as basename } from "node:path";',
      "export function dir(p: string): string { return basename(p); }",
      "",
    ].join("\n"));
    const aliasedRes = runCli([aliasedTs, "--project", dir, "--adopt", basenameOverride, "--contracts"], dir, isolatedEnv);
    assert.equal(aliasedRes.status, 0, aliasedRes.stderr || aliasedRes.stdout);
    const aliasedEntries = fieldOf(fieldOf(JSON.parse(aliasedRes.stdout), "contracts"), "entries");
    assert.ok(Array.isArray(aliasedEntries));
    const dirnameEntry = aliasedEntries.find((e) => fieldOf(e, "specifier") === "node:path");
    assert.ok(dirnameEntry !== undefined, "expected node:path contract entry");
    assert.equal(fieldOf(dirnameEntry, "supplier"), "tscert", "aliased import `dirname as basename` must not match user `basename` contract");
    assert.equal(fieldOf(dirnameEntry, "spec"), "libraryModules");

    // (e) Default-object import (`import path from "node:path"; path.basename(p)`) works with moved contract via ActiveContracts
    const defaultObjTs = join(dir, "default-obj.ts");
    writeFileSync(defaultObjTs, [
      'import path from "node:path";',
      "export function base(p: string): string { return path.basename(p); }",
      "",
    ].join("\n"));
    const movedPathContract = join(contractsDir, "moved-path-default.d.ts");
    writeFileSync(movedPathContract, [
      'declare module "path" {',
      "  /**",
      "   * @spec Moved node:path basename contract.",
      "   * @reviewed basename(path: string, suffix?: string): string;",
      "   */",
      "  export function basename(path: string, suffix?: string): Effects<{}, string>;",
      "}",
      "",
    ].join("\n"));
    const builtin = defaultBuiltinContracts();
    const withoutPath: BuiltinContractSet = {
      ...builtin,
      modules: builtin.modules.filter((m) => m.module !== "path"),
    };
    const movedActive = mergeActiveContracts(
      [{ path: movedPathContract, display: "moved-path-default.d.ts", source: "cli" }],
      withoutPath,
    );
    const defaultOut = check(defaultObjTs, join(dir, "tsconfig.json"), false, undefined, true, {
      omitted: [],
      select: null,
      adopted: [movedPathContract],
      activeContracts: movedActive,
    });
    try {
      assert.equal(defaultOut.status, "verified");
      const defaultDoc = readFragmentFile(join(defaultOut.artifacts, "fragment.json")).declarations;
      const defaultContracts = contractsOf(defaultOut.contractReads ?? [], defaultDoc, defaultOut.contractProvenance ?? []);
      const defaultBaseEntry = defaultContracts.entries.find((e) => e.specifier === "node:path" && e.name === "path.basename");
      assert.ok(defaultBaseEntry !== undefined, "expected path.basename contract entry");
      assert.equal(defaultBaseEntry.supplier, "user");
      assert.equal(defaultBaseEntry.spec, "userContracts");
    } finally {
      defaultOut[Symbol.dispose]();
    }

    console.log("user contracts [10/11]: B4 attribution (null supplier, prototype, constructor-interface global, aliased import, default-object import)");
  }

  // -------------------------------------------------------------------------
  // 11. General bypassed-annotation refusal across ALL contract substitution sites
  // -------------------------------------------------------------------------
  {
    const dir = makeProjectDir(scratch, "bypassed-annotations");
    const contractsDir = join(dir, "contracts");
    mkdirSync(contractsDir, { recursive: true });

    // (a) Exact `head([])` scenario: local `.d.ts` `export declare function` with `@requires xs.length > 0`
    writeFileSync(join(dir, "head.d.ts"), [
      "/** @requires xs.length > 0 */",
      "export declare function head(xs: string[]): string;",
      "",
    ].join("\n"));
    const useHeadTs = join(dir, "use-head.ts");
    writeFileSync(useHeadTs, [
      'import { head } from "./head";',
      "export function bad(): string { return head([]); }",
      "",
    ].join("\n"));
    // Without adoption: refused (unverified because [] violates @requires xs.length > 0)
    const headNoAdopt = runCli([useHeadTs, "--project", dir], dir, isolatedEnv);
    assert.equal(headNoAdopt.status, 1, "head([]) without adoption must be refused");
    assert.equal(fieldOf(JSON.parse(headNoAdopt.stdout), "status"), "unverified");

    // With adopted module contract omitting @requires: MUST be refused naming @requires!
    const headContract = join(contractsDir, "head-contract.d.ts");
    writeFileSync(headContract, [
      'declare module "./head" {',
      "  /**",
      "   * @spec Pure first-element read.",
      "   * @reviewed export declare function head(xs: string[]): string;",
      "   */",
      "  export function head(xs: string[]): Effects<{}, string>;",
      "}",
      "",
    ].join("\n"));
    const headBypass = runCli([useHeadTs, "--project", dir, "--adopt", headContract], dir, isolatedEnv);
    assert.equal(headBypass.status, 1, "adopting module contract over @requires .d.ts must be refused");
    assert.match(String(fieldOf(JSON.parse(headBypass.stdout), "detail")), /inline TScert JSDoc annotation\(s\) \(@requires\)/);

    // (b) `export declare const head: (xs: string[]) => string;` with `/** @requires xs.length > 0 */`
    writeFileSync(join(dir, "head-const.d.ts"), [
      "/** @requires xs.length > 0 */",
      "export declare const headConst: (xs: string[]) => string;",
      "",
    ].join("\n"));
    const useHeadConstTs = join(dir, "use-head-const.ts");
    writeFileSync(useHeadConstTs, [
      'import { headConst } from "./head-const";',
      "export function bad(): string { return headConst([]); }",
      "",
    ].join("\n"));
    const headConstContract = join(contractsDir, "head-const-contract.d.ts");
    writeFileSync(headConstContract, [
      'declare module "./head-const" {',
      "  /**",
      "   * @spec Pure first-element read.",
      "   * @reviewed export declare const headConst: (xs: string[]) => string;",
      "   */",
      "  export function headConst(xs: string[]): Effects<{}, string>;",
      "}",
      "",
    ].join("\n"));
    const headConstBypass = runCli([useHeadConstTs, "--project", dir, "--adopt", headConstContract], dir, isolatedEnv);
    assert.equal(headConstBypass.status, 1, "adopting module contract over @requires export declare const must be refused");
    assert.match(String(fieldOf(JSON.parse(headConstBypass.stdout), "detail")), /inline TScert JSDoc annotation\(s\) \(@requires\)/);

    // (c) `viaInterface` callable (`export declare const headViaIface: HeadFn` with `@requires` on call signature)
    writeFileSync(join(dir, "head-iface.d.ts"), [
      "export interface HeadFn {",
      "  /** @requires xs.length > 0 */",
      "  (xs: string[]): string;",
      "}",
      "export declare const headViaIface: HeadFn;",
      "",
    ].join("\n"));
    const useHeadIfaceTs = join(dir, "use-head-iface.ts");
    writeFileSync(useHeadIfaceTs, [
      'import { headViaIface } from "./head-iface";',
      "export function bad(): string { return headViaIface([]); }",
      "",
    ].join("\n"));
    const headIfaceContract = join(contractsDir, "head-iface-contract.d.ts");
    writeFileSync(headIfaceContract, [
      'declare module "./head-iface" {',
      "  /**",
      "   * @spec Pure first-element read via callable interface.",
      "   * @reviewed (xs: string[]): string;",
      "   */",
      "  export function headViaIface(xs: string[]): Effects<{}, string>;",
      "}",
      "",
    ].join("\n"));
    const headIfaceBypass = runCli([useHeadIfaceTs, "--project", dir, "--adopt", headIfaceContract], dir, isolatedEnv);
    assert.equal(headIfaceBypass.status, 1, "adopting module contract over viaInterface @requires call signature must be refused");
    assert.match(String(fieldOf(JSON.parse(headIfaceBypass.stdout), "detail")), /inline TScert JSDoc annotation\(s\) \(@requires\)/);

    // (d) `/** @stable */` on an imported `.d.ts` constant substituted by a user contract
    writeFileSync(join(dir, "cfg.d.ts"), [
      "/** @stable */",
      "export declare const cfg: { readonly count: number };",
      "",
    ].join("\n"));
    const useCfgTs = join(dir, "use-cfg.ts");
    writeFileSync(useCfgTs, [
      'import { cfg } from "./cfg";',
      "export function getCount(): number { return cfg.count; }",
      "",
    ].join("\n"));
    const cfgContract = join(contractsDir, "cfg-contract.d.ts");
    writeFileSync(cfgContract, [
      'declare module "./cfg" {',
      "  /**",
      "   * @spec Constant config object.",
      "   * @reviewed export declare const cfg: { readonly count: number };",
      "   */",
      "  export const cfg: { readonly count: number };",
      "}",
      "",
    ].join("\n"));
    const cfgBypass = runCli([useCfgTs, "--project", dir, "--adopt", cfgContract], dir, isolatedEnv);
    assert.equal(cfgBypass.status, 1, "adopting constant contract over @stable export declare const must be refused");
    assert.match(String(fieldOf(JSON.parse(cfgBypass.stdout), "detail")), /inline TScert JSDoc annotation\(s\) \(@stable\)/);

    // (e) `/** @invariant ... */` and nested `/** @stable */` on stated types substituted via `graphStatedType`
    writeFileSync(join(dir, "stable-box.d.ts"), [
      "export interface StableBox {",
      "  /** @stable */",
      "  readonly count: number;",
      "}",
      "",
    ].join("\n"));
    const useStableBoxTs = join(dir, "use-stable-box.ts");
    writeFileSync(useStableBoxTs, [
      'import type { StableBox } from "./stable-box";',
      "export function readCount(b: StableBox): number { return b.count; }",
      "",
    ].join("\n"));
    writeFileSync(join(dir, "non-neg-box.d.ts"), [
      "/** @invariant 0 <= this.n */",
      "export interface NonNegBox {",
      "  readonly n: number;",
      "}",
      "",
    ].join("\n"));
    const useBoxTs = join(dir, "use-box.ts");
    writeFileSync(useBoxTs, [
      'import type { NonNegBox } from "./non-neg-box";',
      "export function readN(b: NonNegBox): number { return b.n; }",
      "",
    ].join("\n"));
    const zeroSpan: [number, number] = [0, 0];
    const baseContracts = defaultBuiltinContracts();
    const withStatedTypes: ActiveContracts = {
      ...baseContracts,
      types: [
        ...baseContracts.types,
        {
          name: "StableBox",
          parts: [{ origin: "project", heading: "export interface StableBox {" }],
          definition: {
            declaration: { module: "test/stable-box", name: "StableBox", span: zeroSpan },
            parameters: [],
            bases: [],
            expression: {
              k: "object",
              fields: [{ name: "count", optional: false, readonly: true, type: { k: "atom", name: "number", span: zeroSpan }, span: zeroSpan }],
              stringIndex: null,
              calls: [],
              span: zeroSpan,
            },
          },
        },
        {
          name: "NonNegBox",
          parts: [{ origin: "project", heading: "export interface NonNegBox {" }],
          definition: {
            declaration: { module: "test/non-neg-box", name: "NonNegBox", span: zeroSpan },
            parameters: [],
            bases: [],
            expression: {
              k: "object",
              fields: [{ name: "n", optional: false, readonly: true, type: { k: "atom", name: "number", span: zeroSpan }, span: zeroSpan }],
              stringIndex: null,
              calls: [],
              span: zeroSpan,
            },
          },
        },
      ],
      userEntries: new Set<object>(),
      overrides: new Map<object, string>(),
      adoptedFiles: [],
    };
    const stableBoxOut = check(useStableBoxTs, join(dir, "tsconfig.json"), false, undefined, false, {
      omitted: [], select: null, adopted: [], activeContracts: withStatedTypes,
    });
    try {
      assert.equal(stableBoxOut.status, "unsupported", "stated-type contract over nested @stable property must be refused");
      assert.match(stableBoxOut.detail, /inline TScert JSDoc annotation\(s\) \(@stable\)/);
    } finally {
      stableBoxOut[Symbol.dispose]();
    }
    const nonNegBoxOut = check(useBoxTs, join(dir, "tsconfig.json"), false, undefined, false, {
      omitted: [], select: null, adopted: [], activeContracts: withStatedTypes,
    });
    try {
      assert.equal(nonNegBoxOut.status, "unsupported", "stated-type contract over @invariant interface must be refused");
      assert.match(nonNegBoxOut.detail, /inline TScert JSDoc annotation\(s\) \(@invariant\)/);
    } finally {
      nonNegBoxOut[Symbol.dispose]();
    }

    // (f) `/** @requires ... */` on a global declaration AND a global interface member in a project `.d.ts`
    const globalDir = makeProjectDir(scratch, "bypassed-global");
    const globalContractsDir = join(globalDir, "contracts");
    mkdirSync(globalContractsDir, { recursive: true });
    writeFileSync(join(globalDir, "global-head.d.ts"), [
      "/** @requires xs.length > 0 */",
      "declare function gHead(xs: string[]): string;",
      "interface GTools {",
      "  /** @requires xs.length > 0 */",
      "  first(xs: string[]): string;",
      "}",
      "declare const GTools: GTools;",
      "",
    ].join("\n"));
    const useGlobalTs = join(globalDir, "use-ghead.ts");
    writeFileSync(useGlobalTs, [
      "export function bad(): string { return gHead([]); }",
      "",
    ].join("\n"));
    const gHeadContract = join(globalContractsDir, "ghead-contract.d.ts");
    writeFileSync(gHeadContract, [
      "/**",
      " * @origin project",
      " * @spec Pure global head.",
      " * @reviewed declare function gHead(xs: string[]): string;",
      " */",
      "declare function gHead(xs: string[]): Effects<{}, string>;",
      "",
    ].join("\n"));
    const gHeadBypass = runCli([useGlobalTs, "--project", globalDir, "--adopt", gHeadContract], globalDir, isolatedEnv);
    assert.equal(gHeadBypass.status, 1, "adopting global contract over @requires global declare must be refused");
    assert.match(String(fieldOf(JSON.parse(gHeadBypass.stdout), "detail")), /inline TScert JSDoc annotation\(s\) \(@requires\)/);

    const useGlobalMemberTs = join(globalDir, "use-gmember.ts");
    writeFileSync(useGlobalMemberTs, [
      "export function bad(): string { return GTools.first([]); }",
      "",
    ].join("\n"));
    const gMemberContract = join(globalContractsDir, "gmember-contract.d.ts");
    writeFileSync(gMemberContract, [
      "declare const GTools: {",
      "  /**",
      "   * @origin project",
      "   * @spec Pure global interface method.",
      "   * @reviewed first(xs: string[]): string;",
      "   */",
      "  first(xs: string[]): Effects<{}, string>;",
      "};",
      "",
    ].join("\n"));
    const gMemberBypass = runCli([useGlobalMemberTs, "--project", globalDir, "--adopt", gMemberContract], globalDir, isolatedEnv);
    assert.equal(gMemberBypass.status, 1, "adopting global member contract over @requires interface method must be refused");
    assert.match(String(fieldOf(JSON.parse(gMemberBypass.stdout), "detail")), /inline TScert JSDoc annotation\(s\) \(@requires\)/);

    // (f) Merged prototype augmentation with inline `@requires` refused by `mergeRefusal`
    const protoDir = makeProjectDir(scratch, "bypassed-proto-merge");
    writeFileSync(join(protoDir, "aug.d.ts"), [
      "interface String {",
      "  /** @requires 0 < this.length */",
      "  trim(): string;",
      "}",
      "",
    ].join("\n"));
    const useAugTs = join(protoDir, "use-aug.ts");
    writeFileSync(useAugTs, "export function clean(s: string): string { return s.trim(); }\n");
    const protoBypass = runCli([useAugTs, "--project", protoDir], protoDir, isolatedEnv);
    assert.equal(protoBypass.status, 1, "merged prototype augmentation with inline @requires must be refused");
    assert.match(String(fieldOf(JSON.parse(protoBypass.stdout), "detail")), /@requires/);

    // (g) Positive & negative control: clean `clean-head.d.ts` (no inline JSDoc tags) with `@requires` in the adopted contract
    writeFileSync(join(dir, "clean-head.d.ts"), [
      "export declare function cleanHead(xs: string[]): string;",
      "",
    ].join("\n"));
    const cleanHeadContract = join(contractsDir, "clean-head-contract.d.ts");
    writeFileSync(cleanHeadContract, [
      'declare module "./clean-head" {',
      "  /**",
      "   * @spec Pure first-element read on non-empty array.",
      "   * @requires 0 < xs.length",
      "   * @reviewed export declare function cleanHead(xs: string[]): string;",
      "   */",
      "  export function cleanHead(xs: string[]): Effects<{}, string>;",
      "}",
      "",
    ].join("\n"));
    const cleanGoodTs = join(dir, "clean-good.ts");
    writeFileSync(cleanGoodTs, [
      'import { cleanHead } from "./clean-head";',
      'export function ok(): string { return cleanHead(["a"]); }',
      "",
    ].join("\n"));
    const cleanBadTs = join(dir, "clean-bad.ts");
    writeFileSync(cleanBadTs, [
      'import { cleanHead } from "./clean-head";',
      "export function bad(): string { return cleanHead([]); }",
      "",
    ].join("\n"));
    const cleanGood = runCli([cleanGoodTs, "--project", dir, "--adopt", cleanHeadContract], dir, isolatedEnv);
    assert.equal(cleanGood.status, 0, cleanGood.stderr || cleanGood.stdout);
    assert.equal(fieldOf(JSON.parse(cleanGood.stdout), "status"), "verified");
    const cleanBad = runCli([cleanBadTs, "--project", dir, "--adopt", cleanHeadContract], dir, isolatedEnv);
    assert.equal(cleanBad.status, 1, "cleanHead([]) must be rejected by adopted contract @requires");
    assert.equal(fieldOf(JSON.parse(cleanBad.stdout), "status"), "unverified");

    console.log("user contracts [11/11]: general bypassed-annotation refusal (module fn, const fn, @stable prop, @invariant type, global fn, proto merge, clean control)");
  }

  console.log("user contracts: all 11 suites passed");
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
