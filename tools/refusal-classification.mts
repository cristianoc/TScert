/** Diagnostic classification of `unsupported` refusals. Purely explanatory
 * metadata: it never decides whether a program is accepted or refused. */
import { errorCause, ownDataProperty } from "./extern-runtime.mts";

export type DiscouragedCode = "prefer-object-has-own" | "prefer-initialized-array";

type DiscouragedEntry = {
  readonly code: DiscouragedCode;
  readonly alternative: string;
  readonly message: string;
};

/** Catalog of discouraged idioms and their preferred alternatives. */
const discouragedCatalog: readonly DiscouragedEntry[] = [
  {
    code: "prefer-initialized-array",
    alternative: "new Array<T>(n).fill(v) or Array.from({ length: n }, f)",
    message: "new Array(…) of a length makes holes: it is read only as the receiver of the standard `fill(v)`, " +
      "of one argument, called directly on it; creating arrays with holes is discouraged",
  },
  {
    code: "prefer-object-has-own",
    alternative: "Object.hasOwn(obj, key)",
    message: "Object.prototype.hasOwnProperty.call is discouraged; use Object.hasOwn(obj, key)",
  },
];

export type UnsupportedClassification =
  | { readonly reason: "unknown" }
  | {
      readonly reason: "discouraged";
      readonly code: DiscouragedCode;
      readonly alternative: string;
    };

export const unknownClassification: { readonly reason: "unknown" } = { reason: "unknown" };

function findDiscouragedEntry(value: unknown): DiscouragedEntry | undefined {
  for (const entry of discouragedCatalog) {
    if (entry.code === value) return entry;
  }
  return undefined;
}

function discouragedEntry(code: DiscouragedCode): DiscouragedEntry {
  const entry = findDiscouragedEntry(code);
  if (entry === undefined) throw Error(`unknown discouraged code: ${code}`);
  return entry;
}

/** Human-readable refusal message for a catalogued discouraged idiom. */
export function discouragedMessage(code: DiscouragedCode): string {
  return discouragedEntry(code).message;
}

/** Build the classification entry for a catalogued discouraged idiom. */
export function discouraged(
  code: DiscouragedCode,
): Extract<UnsupportedClassification, { readonly reason: "discouraged" }> {
  return { reason: "discouraged", code, alternative: discouragedEntry(code).alternative };
}

/** Identity-keyed table of classifications attached to refusal errors. */
const classifications = new WeakMap<object, UnsupportedClassification>();

/** Attach `classification` to `error` by object identity and return `error`. */
export function attachClassification<E extends Error>(
  error: E,
  classification: UnsupportedClassification,
): E {
  classifications.set(error, classification);
  return error;
}

/** Look up a classification on `thrown` or its `cause` chain. */
export function classificationOf(thrown: unknown): UnsupportedClassification | undefined {
  if (thrown === null || typeof thrown !== "object" || !(thrown instanceof Error)) return undefined;
  return classifications.get(thrown) ?? classificationOf(errorCause(thrown));
}

/** Decode a serialized `UnsupportedClassification` field by field. */
export function readClassification(value: unknown): UnsupportedClassification {
  if (typeof value !== "object" || value === null || Array.isArray(value))
    throw Error("invalid unsupported classification");
  const keys = Object.keys(value).sort().join();
  const reason = ownDataProperty(value, "reason");
  if (!reason.present) throw Error("invalid unsupported classification");
  if (reason.value === "unknown") {
    if (keys !== "reason") throw Error("invalid unsupported classification");
    return unknownClassification;
  }
  if (reason.value === "discouraged") {
    if (keys !== "alternative,code,reason") throw Error("invalid unsupported classification");
    const code = ownDataProperty(value, "code");
    const alternative = ownDataProperty(value, "alternative");
    const entry = code.present ? findDiscouragedEntry(code.value) : undefined;
    if (entry === undefined) throw Error("invalid unsupported classification");
    if (!alternative.present || alternative.value !== entry.alternative)
      throw Error("invalid unsupported classification");
    return discouraged(entry.code);
  }
  throw Error("invalid unsupported classification");
}
