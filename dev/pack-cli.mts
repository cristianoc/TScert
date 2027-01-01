import { execFileSync } from "node:child_process";
import { chmodSync, copyFileSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fieldOf } from "../tools/thrown.mts";

const repo = resolve(import.meta.dirname, "..");
const [version, directory = "_build/npm"] = process.argv.slice(2);
if (!version || !/^\d+\.\d+\.\d+(?:-[\w.-]+)?$/.test(version)) {
  throw Error("usage: node dev/pack-cli.mts VERSION [OUTPUT_DIR]");
}
if (process.platform !== "darwin" && process.platform !== "linux") {
  throw Error(`The CLI tarball supports macOS and Linux, received ${process.platform}`);
}

function manifestField(file: string, ...keys: string[]): string {
  let value: unknown = JSON.parse(readFileSync(join(repo, file), "utf8"));
  for (const key of keys) value = fieldOf(value, key);
  if (typeof value !== "string") throw Error(`Missing ${keys.join(".")} in ${file}`);
  return value;
}

const output = resolve(directory);
mkdirSync(output, { recursive: true });
const work = mkdtempSync(join(tmpdir(), "tscert-pack-"));
const artifact = join(work, "package");
try {
  const config = join(work, "tsconfig.json");
  writeFileSync(config, JSON.stringify({
    extends: join(repo, "tools/tsconfig.json"),
    compilerOptions: {
      noEmit: false, declaration: false, isolatedDeclarations: false,
      rewriteRelativeImportExtensions: true, rootDir: repo, outDir: artifact,
      typeRoots: [join(repo, "tools/node_modules/@types")],
    },
    include: [],
    files: [
      join(repo, "pipeline/verify-source.mts"),
      join(repo, "pipeline/contracts-cli.mts"),
      join(repo, "tools/contract-harness.mts"),
      join(repo, "dev/tscert-cli.mts"),
      join(repo, "tools/resolvable.d.ts"),
    ],
  }));
  execFileSync(process.execPath, [join(repo, "tools/node_modules/typescript/bin/tsc"), "-p", config], { stdio: "inherit" });

  // Emit TypeScript declarations for `@cristianoc/tscert/contract-test` into a staging directory
  // and ship only its minimal self-contained declaration closure (no internal compiler/Effects/Buffer types).
  const dtsOut = join(work, "dts");
  const dtsConfig = join(work, "tsconfig.dts.json");
  writeFileSync(dtsConfig, JSON.stringify({
    extends: join(repo, "tools/tsconfig.json"),
    compilerOptions: {
      noEmit: false, declaration: true, emitDeclarationOnly: true,
      rewriteRelativeImportExtensions: true, rootDir: repo, outDir: dtsOut,
      typeRoots: [join(repo, "tools/node_modules/@types")],
    },
    include: [],
    files: [
      join(repo, "tools/contract-harness.mts"),
      join(repo, "tools/resolvable.d.ts"),
    ],
  }));
  execFileSync(process.execPath, [join(repo, "tools/node_modules/typescript/bin/tsc"), "-p", dtsConfig], { stdio: "inherit" });
  for (const rel of ["tools/contract-harness.d.mts", "tools/declaration-types.d.mts", "tools/span.d.mts"]) {
    copyFileSync(join(dtsOut, rel), join(artifact, rel));
  }
  const typeGraphDts = readFileSync(join(dtsOut, "tools/type-graph.d.mts"), "utf8");
  const minimalTypeGraph = typeGraphDts
    .split("\n")
    .filter((line) => /^export type (ArrayPresence|ViewFormat)\b/.test(line))
    .join("\n") + "\n";
  if (!minimalTypeGraph.includes("ArrayPresence") || !minimalTypeGraph.includes("ViewFormat")) {
    throw Error("expected ArrayPresence and ViewFormat in emitted type-graph.d.mts");
  }
  writeFileSync(join(artifact, "tools/type-graph.d.mts"), minimalTypeGraph);

  mkdirSync(join(artifact, "native"));
  copyFileSync(join(repo, "lean/.lake/build/bin/verifier"), join(artifact, "native/verifier"));
  copyFileSync(join(repo, "pipeline/runner/_build/stage-runner"), join(artifact, "native/stage-runner"));
  chmodSync(join(artifact, "dev/tscert-cli.mjs"), 0o755);
  chmodSync(join(artifact, "pipeline/verify-source.mjs"), 0o755);
  copyFileSync(join(repo, "tools/resolvable.d.ts"), join(artifact, "tools/resolvable.d.ts"));
  mkdirSync(join(artifact, "tools/contracts"), { recursive: true });
  for (const name of readdirSync(join(repo, "tools/contracts"))) {
    if (name.endsWith(".d.ts") || name.endsWith(".audit.json"))
      copyFileSync(join(repo, "tools/contracts", name), join(artifact, "tools/contracts", name));
  }
  copyFileSync(join(repo, "LICENSE"), join(artifact, "LICENSE"));
  copyFileSync(join(repo, "README.md"), join(artifact, "README.md"));
  copyFileSync(join(repo, "docs/AGENT-GUIDE.md"), join(artifact, "AGENT-GUIDE.md"));
  copyFileSync(join(repo, "docs/AUDITING-CONTRACTS.md"), join(artifact, "AUDITING-CONTRACTS.md"));

  writeFileSync(join(artifact, "package.json"), JSON.stringify({
    name: "@cristianoc/tscert",
    version,
    description: "Verify TypeScript type and effect claims with TScert",
    license: "SEE LICENSE IN LICENSE",
    repository: { type: "git", url: "git+https://github.com/cristianoc/TScert.git" },
    homepage: "https://github.com/cristianoc/TScert#readme",
    bugs: { url: "https://github.com/cristianoc/TScert/issues" },
    keywords: ["typescript", "verification", "lean", "soundness", "effects", "tscert"],
    bin: {
      tscert: "dev/tscert-cli.mjs",
    },
    os: [process.platform],
    cpu: [process.arch],
    engines: { node: manifestField("package.json", "engines", "node") },
    dependencies: { typescript: manifestField("tools/package.json", "dependencies", "typescript") },
    exports: {
      "./effects": { types: "./tools/resolvable.d.ts" },
      "./contract-helpers": { types: "./tools/contracts/helpers.d.ts" },
      "./contract-test": { types: "./tools/contract-harness.d.mts", default: "./tools/contract-harness.mjs" },
      "./agent-guide": "./AGENT-GUIDE.md",
      "./auditing-contracts": "./AUDITING-CONTRACTS.md",
    },
  }, null, 2) + "\n");

  const name = execFileSync("npm", ["pack", "--pack-destination", work, "--cache", join(work, "cache"), "--loglevel=error"], {
    cwd: artifact, encoding: "utf8", stdio: ["ignore", "pipe", "inherit"],
  }).trim();
  const target = join(output, `tscert-${version}-${process.platform}-${process.arch}.tgz`);
  copyFileSync(join(work, name), target);
  console.log(target);
} finally {
  rmSync(work, { recursive: true, force: true });
}
