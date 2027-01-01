/** User-facing CLI toolkit for authoring, checking, pinning, and testing
 * audited foreign contracts (`tscert contracts <scaffold|check|pin|test>`).
 *
 * Orchestration / presentation only (`unkeyed` in `pipeline/stage-execution.mts`).
 * Uses the exact same contract loader (`parseForeignContracts`), scope checks
 * (`assertUserContractScope`), pin verification (`verifyFilePins`,
 * `verifyPackagePin`), and merger (`mergeActiveContracts`) as verification. */
import { createHash } from "node:crypto";
import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, isAbsolute, join, relative, resolve } from "node:path";
import type { ContractMeta } from "../tools/builtin-trust.mts";
import { openCompiler, releaseCompiler } from "../tools/compiler-channel.mts";
import { findPackage } from "../tools/files.mts";
import { parseForeignContracts } from "../tools/foreign-contracts.mts";
import { syntax as ts } from "../tools/syntax.mts";
import { messageOf } from "../tools/thrown.mts";
import {
  contractsManifestName, defaultBuiltinContracts, loadSingleUserContract, mergeActiveContracts,
  parseContractManifestFile, resolveAdoptedContracts, verifyPackagePin, type AdoptedContractSpec,
} from "../tools/user-contracts.mts";

const repo = resolve(import.meta.dirname, "..");

const isRecord = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !Array.isArray(v);

function sha256File(filePath: string): string {
  return createHash("sha256").update(readFileSync(filePath)).digest("hex");
}

function locateTsc(): string {
  const tsRoot = findPackage("typescript", join(repo, "tools")) ?? findPackage("typescript", repo) ?? findPackage("typescript", process.cwd());
  if (tsRoot === null) throw Error("cannot locate typescript package to typecheck contracts");
  const bin = join(tsRoot, "bin", "tsc");
  if (!existsSync(bin)) throw Error(`typescript binary missing at ${bin}`);
  return bin;
}

function openAstParser(cwd: string): { openText: (absolute: string, text: string) => ts.SourceFile; close: () => void } {
  const contents = new Map<string, string>();
  const opened = new Set<string>();
  const api = openCompiler({
    cwd,
    fs: {
      readFile: (path: string): string | undefined => contents.get(path),
      fileExists: (path: string): boolean | undefined => contents.has(path) ? true : undefined,
    },
  });
  return {
    openText(absolute: string, text: string): ts.SourceFile {
      contents.set(absolute, text);
      const changed = opened.has(absolute);
      const snapshot = changed
        ? api.updateSnapshot({ openFiles: [absolute], fileChanges: { changed: [absolute] } })
        : api.updateSnapshot({ openFiles: [absolute] });
      opened.add(absolute);
      const project = snapshot.getDefaultProjectForFile(absolute);
      const file = project?.program.getSourceFile(absolute);
      if (!file) throw Error(`compiler produced no syntax tree for ${absolute}`);
      return file;
    },
    close(): void {
      releaseCompiler(api, null);
    },
  };
}

function findFlagValue(args: readonly string[], flag: string): string | undefined {
  const idx = args.indexOf(flag);
  if (idx < 0) return undefined;
  const val = args[idx + 1];
  if (val === undefined || val.startsWith("--")) {
    throw Error(`${flag} requires a value`);
  }
  return val;
}

function collectFlagValues(args: readonly string[], flag: string): string[] {
  const out: string[] = [];
  for (let i = 0; i < args.length; i++) {
    if (args[i] === flag) {
      const val = args[i + 1];
      if (val === undefined || val.startsWith("--")) throw Error(`${flag} requires a value`);
      out.push(val);
      i++;
    }
  }
  return out;
}

function positionalArgs(args: readonly string[], valueFlags: ReadonlySet<string>): string[] {
  const out: string[] = [];
  for (let i = 0; i < args.length; i++) {
    const a = args[i] ?? "";
    if (valueFlags.has(a)) {
      i++;
      continue;
    }
    if (a.startsWith("-")) continue;
    out.push(a);
  }
  return out;
}

function collectAllMeta(filePath: string): ContractMeta[] {
  const abs = resolve(filePath);
  const text = readFileSync(abs, "utf8");
  const parsed = parseForeignContracts(text, abs, { recordMeta: true });
  const metas: ContractMeta[] = [];
  for (const m of parsed.modules) if (m.meta) metas.push(m.meta);
  for (const g of parsed.globals) if (g.meta) metas.push(g.meta);
  for (const list of parsed.interfaces.values()) {
    for (const e of list) if (e.meta) metas.push(e.meta);
  }
  for (const t of parsed.types) if (t.meta) metas.push(t.meta);
  return metas;
}

function projectDirFromOptions(projectOpt: string | undefined, manifestOpt: string | undefined): string {
  if (manifestOpt !== undefined) return dirname(resolve(manifestOpt));
  if (projectOpt !== undefined) {
    const resolved = resolve(projectOpt);
    return resolved.endsWith(".json") ? dirname(resolved) : resolved;
  }
  return process.cwd();
}

function resolveTargetContracts(
    files: readonly string[],
    projectOpt: string | undefined,
    manifestOpt: string | undefined): { adopted: AdoptedContractSpec[]; manifestPath: string | null } {
  if (files.length > 0) {
    const adopted: AdoptedContractSpec[] = files.map((f) => ({
      path: resolve(f),
      display: f,
      source: "cli",
    }));
    const manifestPath = manifestOpt !== undefined ? resolve(manifestOpt) : null;
    return { adopted, manifestPath };
  }
  if (manifestOpt !== undefined) {
    const abs = resolve(manifestOpt);
    if (!existsSync(abs)) throw Error(`contract manifest not found: ${manifestOpt}`);
    return { adopted: parseContractManifestFile(abs), manifestPath: abs };
  }
  const projectDir = projectDirFromOptions(projectOpt, undefined);
  const candidate = join(projectDir, contractsManifestName);
  if (!existsSync(candidate)) {
    throw Error(`no contract files given and no ${contractsManifestName} found in ${projectDir}`);
  }
  return { adopted: resolveAdoptedContracts(projectDir, []), manifestPath: candidate };
}

function typecheckContracts(contractFiles: readonly string[]): { ok: boolean; output: string } {
  const tscBin = locateTsc();
  const scratch = mkdtempSync(join(tmpdir(), "tscert-contract-check-"));
  try {
    const configPath = join(scratch, "tsconfig.json");
    const resolvablePath = join(repo, "tools", "resolvable.d.ts");
    const helpersPath = join(repo, "tools", "contracts", "helpers.d.ts");
    const files = [resolvablePath, ...(existsSync(helpersPath) ? [helpersPath] : []), ...contractFiles.map((f) => resolve(f))];
    writeFileSync(configPath, JSON.stringify({
      compilerOptions: {
        target: "es2022",
        module: "preserve",
        moduleResolution: "bundler",
        allowImportingTsExtensions: true,
        noEmit: true,
        strict: true,
        exactOptionalPropertyTypes: true,
        skipLibCheck: false,
        skipDefaultLibCheck: true,
        lib: ["es2022", "esnext.disposable"],
        types: [],
      },
      files,
    }, null, 2) + "\n");
    const res = spawnSync(process.execPath, [tscBin, "-p", configPath], { encoding: "utf8" });
    if (res.error) throw res.error;
    const output = `${res.stdout}${res.stderr}`.trim();
    return { ok: res.status === 0, output };
  } finally {
    rmSync(scratch, { recursive: true, force: true });
  }
}

function runCheck(args: readonly string[]): void {
  const valueFlags = new Set(["--project", "--manifest"]);
  const projectOpt = findFlagValue(args, "--project");
  const manifestOpt = findFlagValue(args, "--manifest");
  const files = positionalArgs(args, valueFlags);
  const { adopted, manifestPath } = resolveTargetContracts(files, projectOpt, manifestOpt);
  if (adopted.length === 0) {
    process.stdout.write("No adopted contracts to check.\n");
    return;
  }

  // 1. Unified loader + Scope + @pin + manifest sha256 + overlap checks.
  for (const spec of adopted) loadSingleUserContract(spec);
  mergeActiveContracts(adopted, defaultBuiltinContracts());

  // 2. Verify @package pins against installed packages when resolvable.
  let checkedPackagePins = 0;
  let checkedFilePins = 0;
  let entryCount = 0;
  const projectDir = projectDirFromOptions(projectOpt, manifestOpt);
  for (const spec of adopted) {
    const metas = collectAllMeta(spec.path);
    entryCount += metas.length;
    const seenPkg = new Set<string>();
    for (const meta of metas) {
      checkedFilePins += (meta.filePins ?? []).length;
      const pkgPin = meta.packagePin;
      if (pkgPin !== undefined) {
        const key = `${pkgPin.name}@${pkgPin.version}`;
        if (!seenPkg.has(key)) {
          seenPkg.add(key);
          const pkgRoot = findPackage(pkgPin.name, dirname(spec.path)) ??
            findPackage(pkgPin.name, projectDir);
          if (pkgRoot === null) {
            throw Error(
              `${spec.display}:${meta.line}: @package ${key} could not be resolved from ${dirname(spec.path)} or ${projectDir}`,
            );
          }
          verifyPackagePin(join(pkgRoot, "package.json"), pkgPin, meta);
          checkedPackagePins++;
        }
      }
    }
  }

  // 3. Isolated strict TypeScript typecheck (same flags as tools/contracts/tsconfig.json).
  const tc = typecheckContracts(adopted.map((a) => a.path));
  if (!tc.ok) {
    throw Error(`TypeScript typecheck failed for contract file(s):\n${tc.output}`);
  }

  process.stdout.write(
    `Checked ${adopted.length} contract file(s) (${entryCount} entries` +
    (manifestPath ? `, manifest ${relative(process.cwd(), manifestPath) || manifestPath}` : "") +
    "):\n" +
    `  - Contract syntax, trust annotations, @requires/@ensures clauses, and user-scope rules: OK\n` +
    `  - Strict TypeScript typecheck against TScert contract types: OK\n` +
    `  - Checked pins: ${checkedFilePins} @pin file digest(s), ${checkedPackagePins} @package pin(s), ` +
    `${adopted.filter((a) => a.sha256 !== undefined).length} manifest sha256(s)\n` +
    `  - Overlap / duplicate checks against built-in and adopted contracts: OK\n` +
    `Note: these checks confirm the contract is well-formed and matches its pins.\n` +
    `TScert does not prove the outside JavaScript satisfies the contract; that rests on your audit.\n`,
  );
}

function escapeRegExp(s: string): string {
  return s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

function runPin(args: readonly string[]): void {
  const valueFlags = new Set(["--project", "--manifest"]);
  const projectOpt = findFlagValue(args, "--project");
  const manifestOpt = findFlagValue(args, "--manifest");
  const write = args.includes("--write");
  const files = positionalArgs(args, valueFlags);
  const { adopted, manifestPath } = resolveTargetContracts(files, projectOpt, manifestOpt);
  const projectDir = projectDirFromOptions(projectOpt, manifestOpt);

  const drifts: string[] = [];
  const updated: string[] = [];

  for (const spec of adopted) {
    const abs = resolve(spec.path);
    const dir = dirname(abs);
    let text = readFileSync(abs, "utf8");
    const metas = collectAllMeta(abs);
    let changed = false;

    // Deduplicate file pins per contract file.
    const seenFilePins = new Set<string>();
    for (const meta of metas) {
      for (const pin of meta.filePins ?? []) {
        const key = `${pin.path}\0${pin.sha256}`;
        if (seenFilePins.has(key)) continue;
        seenFilePins.add(key);
        const targetPath = isAbsolute(pin.path) ? pin.path : resolve(dir, pin.path);
        if (!existsSync(targetPath)) {
          drifts.push(`${spec.display}:${meta.line}: @pin target does not exist: ${pin.path}`);
          continue;
        }
        const actual = sha256File(targetPath);
        if (actual !== pin.sha256) {
          if (write) {
            const pattern = new RegExp(`(@pin\\s+${escapeRegExp(pin.path)}\\s+sha256:)${escapeRegExp(pin.sha256)}`, "g");
            text = text.replace(pattern, `$1${actual}`);
            changed = true;
            updated.push(`${spec.display}: updated @pin ${pin.path} sha256:${pin.sha256.slice(0, 12)} -> ${actual.slice(0, 12)}`);
          } else {
            drifts.push(
              `${spec.display}:${meta.line}: @pin ${pin.path} sha256 mismatch (recorded ${pin.sha256.slice(0, 12)}..., actual ${actual.slice(0, 12)}...)`,
            );
          }
        }
      }
      const pkgPin = meta.packagePin;
      if (pkgPin !== undefined) {
        const pkgRoot = findPackage(pkgPin.name, dir) ?? findPackage(pkgPin.name, projectDir);
        if (pkgRoot === null) {
          drifts.push(`${spec.display}:${meta.line}: @package ${pkgPin.name}@${pkgPin.version} not installed`);
          continue;
        }
        const pkgJson: unknown = JSON.parse(readFileSync(join(pkgRoot, "package.json"), "utf8"));
        const actualVersion = isRecord(pkgJson) && typeof pkgJson["version"] === "string" ? pkgJson["version"] : null;
        if (actualVersion !== null && actualVersion !== pkgPin.version) {
          if (write) {
            const pattern = new RegExp(
              `(@package\\s+)${escapeRegExp(pkgPin.name)}@${escapeRegExp(pkgPin.version)}`,
              "g",
            );
            text = text.replace(pattern, `$1${pkgPin.name}@${actualVersion}`);
            changed = true;
            updated.push(`${spec.display}: updated @package ${pkgPin.name}@${pkgPin.version} -> ${actualVersion}`);
          } else {
            drifts.push(
              `${spec.display}:${meta.line}: @package ${pkgPin.name} version mismatch (recorded ${pkgPin.version}, installed ${actualVersion})`,
            );
          }
        }
      }
    }

    if (write && changed) {
      writeFileSync(abs, text);
    }
  }

  // Check or update manifest sha256 entries.
  if (manifestPath !== null && existsSync(manifestPath)) {
    const raw: unknown = JSON.parse(readFileSync(manifestPath, "utf8"));
    if (isRecord(raw) && Array.isArray(raw["contracts"])) {
      const mDir = dirname(manifestPath);
      let manifestChanged = false;
      for (const entry of raw["contracts"]) {
        if (isRecord(entry) && typeof entry["path"] === "string" && typeof entry["sha256"] === "string") {
          const target = isAbsolute(entry["path"]) ? entry["path"] : resolve(mDir, entry["path"]);
          if (!existsSync(target)) {
            drifts.push(`${manifestPath}: adopted contract missing: ${entry["path"]}`);
            continue;
          }
          const actual = sha256File(target);
          if (actual !== entry["sha256"]) {
            if (write) {
              updated.push(`${manifestPath}: updated sha256 for ${entry["path"]} (${entry["sha256"].slice(0, 12)} -> ${actual.slice(0, 12)})`);
              entry["sha256"] = actual;
              manifestChanged = true;
            } else {
              drifts.push(
                `${manifestPath}: sha256 mismatch for ${entry["path"]} (recorded ${entry["sha256"].slice(0, 12)}..., actual ${actual.slice(0, 12)}...)`,
              );
            }
          }
        }
      }
      if (write && manifestChanged) {
        writeFileSync(manifestPath, JSON.stringify(raw, null, 2) + "\n");
      }
    }
  }

  if (write) {
    if (updated.length === 0 && drifts.length === 0) {
      process.stdout.write("All contract pins are already up to date.\n");
      return;
    }
    for (const line of updated) process.stdout.write(`${line}\n`);
    if (drifts.length > 0) {
      for (const d of drifts) process.stderr.write(`error: ${d}\n`);
      process.exitCode = 1;
      return;
    }
    process.stdout.write(
      "Reminder: re-audit every updated implementation or package version before adopting the updated pins.\n",
    );
    return;
  }

  if (drifts.length > 0) {
    for (const d of drifts) process.stderr.write(`${d}\n`);
    process.stderr.write(
      "Contract pins drifted. Re-audit the changed code, then run `tscert contracts pin --write` to update pins.\n",
    );
    process.exitCode = 1;
    return;
  }
  process.stdout.write(`All pins matched across ${adopted.length} contract file(s).\n`);
}

function findPackageTypesEntry(pkgRoot: string): string {
  const pkgJson: unknown = JSON.parse(readFileSync(join(pkgRoot, "package.json"), "utf8"));
  if (isRecord(pkgJson)) {
    const direct = typeof pkgJson["types"] === "string" ? pkgJson["types"]
      : typeof pkgJson["typings"] === "string" ? pkgJson["typings"] : null;
    if (direct !== null && existsSync(join(pkgRoot, direct))) return join(pkgRoot, direct);
    const exportsField = pkgJson["exports"];
    if (isRecord(exportsField)) {
      const rootExport = exportsField["."];
      if (isRecord(rootExport) && typeof rootExport["types"] === "string" && existsSync(join(pkgRoot, rootExport["types"]))) {
        return join(pkgRoot, rootExport["types"]);
      }
    }
  }
  const fallback = join(pkgRoot, "index.d.ts");
  if (existsSync(fallback)) return fallback;
  throw Error(`cannot locate .d.ts entry point in ${pkgRoot}`);
}

function formatReviewedLines(declText: string): string[] {
  const cleaned = declText.trim().replace(/\r\n/g, "\n");
  const lines = cleaned.split("\n");
  return lines.map((line, idx) => (idx === 0 ? ` * @reviewed ${line}` : ` *   ${line}`));
}

function auditChecklistComments(): string[] {
  return [
    " * Audit checklist before adopting (see AUDITING-CONTRACTS.md):",
    " *   1. Does the implementation invoke any callback or valueOf/toString/Symbol.toPrimitive hook?",
    " *   2. Can any arguments alias each other, or does it mutate reachable objects/arrays?",
    " *   3. What does it do on every normal return AND every thrown exception?",
    " *   4. Does it retain a reference to any argument beyond the call?",
  ];
}

function scaffoldFromSource(
    sourcePath: string,
    nameFilter: string | undefined,
    implPath: string | undefined,
    outPath: string | undefined): string {
  const absSource = resolve(sourcePath);
  const text = readFileSync(absSource, "utf8");
  const parser = openAstParser(dirname(absSource));
  const decls: { kind: "function" | "const"; name: string; raw: string; signature: string }[] = [];
  try {
    const tree = parser.openText(absSource, text);
    for (const stmt of tree.statements) {
      if (ts.isFunctionDeclaration(stmt) && stmt.name && !stmt.body) {
        const isAmbient = (stmt.modifiers ?? []).some((m) => m.kind === ts.SyntaxKind.DeclareKeyword);
        if (!isAmbient) continue;
        const name = stmt.name.text;
        if (nameFilter !== undefined && name !== nameFilter) continue;
        const raw = stmt.getText(tree).trim();
        decls.push({ kind: "function", name, raw, signature: raw });
      } else if (ts.isVariableStatement(stmt)) {
        const isAmbient = (stmt.modifiers ?? []).some((m) => m.kind === ts.SyntaxKind.DeclareKeyword);
        if (!isAmbient) continue;
        for (const d of stmt.declarationList.declarations) {
          if (ts.isIdentifier(d.name) && d.type) {
            const name = d.name.text;
            if (nameFilter !== undefined && name !== nameFilter) continue;
            const raw = stmt.getText(tree).trim();
            decls.push({ kind: "const", name, raw, signature: raw });
          }
        }
      }
    }
  } finally {
    parser.close();
  }
  if (decls.length === 0) {
    throw Error(
      `no ambient \`declare function\` or \`declare const\` declarations found in ${sourcePath}` +
      (nameFilter ? ` matching ${nameFilter}` : ""),
    );
  }
  const outDir = outPath ? dirname(resolve(outPath)) : process.cwd();
  const pinLine = implPath !== undefined
    ? ` * @pin ${relative(outDir, resolve(implPath)) || basenameOf(implPath)} sha256:${sha256File(resolve(implPath))}`
    : null;

  const blocks: string[] = [
    `// Audited foreign contract scaffold generated from ${sourcePath}.`,
    `// Replace the TODO @spec text and refine the Effects<..., R> / @requires / @ensures`,
    `// clauses after reading the outside implementation.`,
    "",
  ];
  for (const d of decls) {
    blocks.push(
      "/**",
      ...auditChecklistComments(),
      " *",
      ` * @origin ambient`,
      ` * @spec TODO: explain why ${d.name} satisfies this contract based on reading the implementation`,
      ...(pinLine ? [pinLine] : []),
      ...formatReviewedLines(d.raw),
      " */",
      d.signature.endsWith(";") ? d.signature : `${d.signature};`,
      "",
    );
  }
  return blocks.join("\n");
}

function basenameOf(p: string): string {
  const norm = p.replaceAll("\\", "/");
  const idx = norm.lastIndexOf("/");
  return idx >= 0 ? norm.slice(idx + 1) : norm;
}

function scaffoldFromPackage(
    pkgName: string,
    fromDir: string,
    exportFilter: string | undefined): string {
  const pkgRoot = findPackage(pkgName, resolve(fromDir));
  if (pkgRoot === null) throw Error(`package ${pkgName} does not resolve from ${fromDir}`);
  const realRoot = realpathSync(pkgRoot);
  const pkgJson: unknown = JSON.parse(readFileSync(join(realRoot, "package.json"), "utf8"));
  const version = isRecord(pkgJson) && typeof pkgJson["version"] === "string" ? pkgJson["version"] : "0.0.0";
  const dtsPath = findPackageTypesEntry(realRoot);
  const dtsText = readFileSync(dtsPath, "utf8");
  const parser = openAstParser(realRoot);
  const decls: { name: string; raw: string }[] = [];
  try {
    const tree = parser.openText(dtsPath, dtsText);
    for (const stmt of tree.statements) {
      if (ts.isFunctionDeclaration(stmt) && stmt.name) {
        const hasExport = (stmt.modifiers ?? []).some((m) => m.kind === ts.SyntaxKind.ExportKeyword);
        if (!hasExport) continue;
        const name = stmt.name.text;
        if (exportFilter !== undefined && name !== exportFilter) continue;
        decls.push({ name, raw: stmt.getText(tree).trim() });
      } else if (ts.isVariableStatement(stmt)) {
        const hasExport = (stmt.modifiers ?? []).some((m) => m.kind === ts.SyntaxKind.ExportKeyword);
        if (!hasExport) continue;
        for (const d of stmt.declarationList.declarations) {
          if (ts.isIdentifier(d.name) && d.type) {
            const name = d.name.text;
            if (exportFilter !== undefined && name !== exportFilter) continue;
            decls.push({ name, raw: stmt.getText(tree).trim() });
          }
        }
      }
    }
  } finally {
    parser.close();
  }
  if (decls.length === 0) {
    throw Error(`no exported function/const declarations found in ${dtsPath}` + (exportFilter ? ` matching ${exportFilter}` : ""));
  }
  const lines: string[] = [
    `// Audited foreign contract scaffold generated from ${pkgName}@${version} (${relative(realRoot, dtsPath)}).`,
    `// Replace TODO @spec entries and add Effects<..., R> / @requires / @ensures after auditing.`,
    "",
    "/**",
    ` * @package ${pkgName}@${version}`,
    " */",
    `declare module ${JSON.stringify(pkgName)} {`,
  ];
  for (const d of decls) {
    const bodyDecl = d.raw.replace(/^export\s+(declare\s+)?/, "export function ").replace(/^export function const\s+/, "export const ");
    lines.push(
      "  /**",
      ...auditChecklistComments().map((l) => `  ${l}`),
      "   *",
      `   * @spec TODO: explain why ${pkgName}.${d.name} satisfies this contract`,
      ...formatReviewedLines(d.raw).map((l) => `  ${l}`),
      "   */",
      `  ${bodyDecl.endsWith(";") ? bodyDecl : `${bodyDecl};`}`,
      "",
    );
  }
  lines.push("}", "");
  return lines.join("\n");
}

function scaffoldHostFamily(args: readonly string[]): string {
  const pkgName = findFlagValue(args, "--host-family");
  const fromDir = findFlagValue(args, "--from") ?? ".";
  const entry = findFlagValue(args, "--entry") ?? ".";
  const rootInterface = findFlagValue(args, "--root");
  const tagSpec = findFlagValue(args, "--tag");
  if (!pkgName || !rootInterface || !tagSpec) {
    throw Error(
      "usage: tscert contracts scaffold --host-family <pkg> --root <Interface> --tag <field>:<number|string>:<Enum> [--from <dir>] [--entry <subpath>] [--sync-entry <subpath>] [--marker <Name>] [--out <file.d.ts>]",
    );
  }
  const [tagField, tagKind, tagEnum] = tagSpec.split(":");
  if (!tagField || (tagKind !== "number" && tagKind !== "string") || !tagEnum) {
    throw Error(`invalid --tag ${tagSpec}; expected <field>:<number|string>:<Enum>`);
  }
  const pkgRoot = findPackage(pkgName, resolve(fromDir));
  if (pkgRoot === null) throw Error(`package ${pkgName} does not resolve from ${fromDir}`);
  const pkgJson: unknown = JSON.parse(readFileSync(join(pkgRoot, "package.json"), "utf8"));
  const version = isRecord(pkgJson) && typeof pkgJson["version"] === "string" ? pkgJson["version"] : "0.0.0";
  const marker = findFlagValue(args, "--marker") ?? `${rootInterface}Host`;
  const syncEntry = findFlagValue(args, "--sync-entry");
  const entrySpec = entry === "." ? pkgName : `${pkgName}${entry.slice(1)}`;
  const lines = [
    `// Host-family overlay scaffold for ${pkgName}@${version}.`,
    `import type * as host from ${JSON.stringify(entrySpec)};`,
    "",
    "/**",
    ` * @hostPackage ${pkgName}@${version}`,
    ` * @installation ${fromDir}`,
    ` * @guardsEntry ${entry}`,
    ...(syncEntry ? [` * @syncEntry ${syncEntry}`] : []),
    ` * @marker ${marker}`,
    ` * @tag ${tagField} ${tagKind} ${tagEnum}`,
    ` * @familyRoot ${rootInterface} interface`,
    " */",
    `export type ${marker}Overlay = host.${rootInterface};`,
    "",
  ];
  return lines.join("\n");
}

function runScaffold(args: readonly string[]): void {
  const sourceOpt = findFlagValue(args, "--source");
  const pkgOpt = findFlagValue(args, "--package");
  const hostFamilyOpt = findFlagValue(args, "--host-family");
  const outOpt = findFlagValue(args, "--out");
  let generated: string;
  if (hostFamilyOpt !== undefined) {
    generated = scaffoldHostFamily(args);
  } else if (sourceOpt !== undefined) {
    generated = scaffoldFromSource(sourceOpt, findFlagValue(args, "--name"), findFlagValue(args, "--impl"), outOpt);
  } else if (pkgOpt !== undefined) {
    generated = scaffoldFromPackage(pkgOpt, findFlagValue(args, "--from") ?? ".", findFlagValue(args, "--export"));
  } else {
    throw Error(
      "scaffold requires one of --source <file.ts>, --package <pkg>, or --host-family <pkg>",
    );
  }
  if (outOpt !== undefined) {
    writeFileSync(resolve(outOpt), generated);
    process.stdout.write(`Wrote contract scaffold to ${outOpt}\n`);
  } else {
    process.stdout.write(generated);
  }
}

function runTest(args: readonly string[]): void {
  const valueFlags = new Set(["--run"]);
  const explicitRuns = collectFlagValues(args, "--run");
  const files = positionalArgs(args, valueFlags);
  const testScripts: { script: string; cwd: string; label: string }[] = [];

  for (const runPath of explicitRuns) {
    const abs = resolve(runPath);
    testScripts.push({ script: abs, cwd: dirname(abs), label: runPath });
  }
  for (const contractFile of files) {
    const abs = resolve(contractFile);
    const dir = dirname(abs);
    const metas = collectAllMeta(abs);
    const seen = new Set<string>();
    for (const meta of metas) {
      for (const rel of meta.tests ?? []) {
        const script = isAbsolute(rel) ? rel : resolve(dir, rel);
        if (!seen.has(script)) {
          seen.add(script);
          testScripts.push({ script, cwd: dir, label: rel });
        }
      }
    }
  }
  if (testScripts.length === 0) {
    throw Error("no test scripts found: pass `@tests <path>` in the contract file or `--run <test.mts>`");
  }
  for (const item of testScripts) {
    if (!existsSync(item.script)) {
      throw Error(`contract test script not found: ${item.label} (resolved to ${item.script})`);
    }
    const res = spawnSync(process.execPath, [item.script], { cwd: item.cwd, stdio: "inherit" });
    if (res.error) throw res.error;
    if (res.status !== 0) {
      process.stderr.write(`Contract test failed (${item.label}, exit ${res.status ?? "signal"}).\n`);
      process.exitCode = 1;
      return;
    }
  }
  process.stdout.write(
    `Ran ${testScripts.length} contract test file(s) under Node: PASS.\n` +
    `Note: passing Node tests are evidence for your audit, not proof that the outside code satisfies the contract for all inputs.\n`,
  );
}

const helpText = `Usage: tscert contracts <subcommand> [options]

Subcommands:
  scaffold   Generate a starter .d.ts contract with @reviewed / @pin / @package pins
               --source <file.ts> [--name <sym>] [--impl <file.js>] [--out <file.d.ts>]
               --package <pkg> [--from <dir>] [--export <name>] [--out <file.d.ts>]
               --host-family <pkg> --root <Interface> --tag <field>:<number|string>:<Enum> [--out <file.d.ts>]

  check      Validate contract files using TScert's unified loader, trust/scope rules,
             pins (@pin, @package, manifest sha256), overlap checks, and strict tsc
               [<file.d.ts> ...] [--project <dir>] [--manifest <tscert.contracts.json>]

  pin        Check or update @pin file digests, @package versions, and manifest sha256s
               [<file.d.ts> ...] [--check | --write] [--project <dir>] [--manifest <tscert.contracts.json>]

  test       Run contract test scripts recorded via @tests (or --run) under Node
               [<file.d.ts> ...] [--run <test.mts>]

See AUDITING-CONTRACTS.md in this package for the full auditing workflow.
`;

/** Entry point for `tscert contracts ...`. */
export async function runContractsCli(args: readonly string[]): Promise<void> {
  const [sub, ...rest] = args;
  if (sub === undefined || sub === "--help" || sub === "-h" || sub === "help") {
    process.stdout.write(helpText);
    return;
  }
  try {
    if (sub === "check") runCheck(rest);
    else if (sub === "pin") runPin(rest);
    else if (sub === "scaffold") runScaffold(rest);
    else if (sub === "test") runTest(rest);
    else {
      process.stderr.write(`error: unknown contracts subcommand: ${sub}\n\n${helpText}`);
      process.exitCode = 2;
    }
  } catch (error) {
    process.stderr.write(`error: ${messageOf(error)}\n`);
    process.exitCode = 1;
  }
}
