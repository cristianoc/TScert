#!/usr/bin/env node
// CLI entrypoint for `@cristianoc/tscert`: runs the proved verifier
// (`pipeline/verify-source.mts`).
import { realpathSync } from "node:fs";
import { runCli } from "../pipeline/verify-source.mts";

const entryPoint = (): boolean => {
  try {
    return process.argv[1] !== undefined && realpathSync(process.argv[1]) === realpathSync(import.meta.filename);
  } catch {
    return false;
  }
};

if (entryPoint()) {
  await runCli(process.argv.slice(2));
}
