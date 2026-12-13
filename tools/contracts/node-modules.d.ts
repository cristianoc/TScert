// Declarative contracts for Node built-in modules (`library-modules.mts`;
// SOURCE-CONTRACTS.md, "Library modules").
//
// Every exported function and constant is pinned verbatim against `@types/node`
// via `@reviewed` (repeatable for alternative pinned `@types/node` texts).
import type { Asserts, Guards } from "./helpers.d.ts";
import type {
  BigIntStats,
  Buffer,
  Dirent,
  Hash,
  Uint8Array,
  URL,
} from "./types.d.ts";

type StdioStream = "pipe" | "ignore" | "inherit";
type PipedStdio = readonly [StdioStream, "pipe", StdioStream];
type StringRecord = { readonly [k: string]: string | undefined };
type AssertMessage = string | undefined;
type AssertBlock = () => unknown;

declare module "node:assert/strict" {
  /**
   * @spec Node.js assert.ok
   * @lowering test
   * @reviewed function strict(value: unknown, message?: string | Error): asserts value;
   */
  function strict(value: unknown, message?: AssertMessage): Effects<{}, void>;
  /**
   * @spec Node.js assert.ok
   * @lowering test
   * @reviewed (value: unknown, message?: string | Error): asserts value;
   */
  function strict(value: unknown, message?: AssertMessage): Effects<{}, void>;

  namespace strict {
    /**
     * @spec Node.js assert.ok
     * @lowering test
     * @reviewed function ok(value: unknown, message?: string | Error): asserts value;
     */
    export function ok(
      value: unknown,
      message?: AssertMessage,
    ): Effects<{}, void>;

    /**
     * @spec Node.js assert.strictEqual
     * @memberName equal, strictEqual
     * @reviewed function strictEqual<T>(actual: unknown, expected: T, message?: string | Error): asserts actual is T;
     */
    export function strictEqual<T>(
      actual: unknown,
      expected: T,
      message?: AssertMessage,
    ): Effects<{}, void>;

    /**
     * @spec Node.js assert.notStrictEqual
     * @memberName notEqual, notStrictEqual
     * @reviewed function notStrictEqual(actual: unknown, expected: unknown, message?: string | Error): void;
     */
    export function notStrictEqual(
      actual: unknown,
      expected: unknown,
      message?: AssertMessage,
    ): Effects<{}, void>;

    /**
     * @spec Node.js assert.deepStrictEqual
     * @memberName deepEqual, deepStrictEqual
     * @reviewed function deepStrictEqual<T>(actual: unknown, expected: T, message?: string | Error): asserts actual is T;
     */
    export function deepStrictEqual(
      actual: unknown,
      expected: unknown,
      message?: AssertMessage,
    ): void;

    /**
     * @spec Node.js assert.notDeepStrictEqual
     * @memberName notDeepEqual, notDeepStrictEqual
     * @reviewed function notDeepStrictEqual(actual: unknown, expected: unknown, message?: string | Error): void;
     */
    export function notDeepStrictEqual(
      actual: unknown,
      expected: unknown,
      message?: AssertMessage,
    ): void;

    /**
     * @spec Node.js assert.match
     * @reviewed function match(value: string, regExp: RegExp, message?: string | Error): void;
     */
    export function match(
      value: string,
      regExp: unknown,
      message?: AssertMessage,
    ): void;

    /**
     * @spec Node.js assert.doesNotMatch
     * @reviewed function doesNotMatch(value: string, regExp: RegExp, message?: string | Error): void;
     */
    export function doesNotMatch(
      value: string,
      regExp: unknown,
      message?: AssertMessage,
    ): void;

    /**
     * @spec Node.js assert.throws
     * @reviewed function throws(block: () => unknown, message?: string | Error): void;
     */
    export function throws(block: AssertBlock, message?: AssertMessage): void;
    /**
     * @spec Node.js assert.throws; lib/assert.js expectedException
     * @passesOwnAllocations
     * @reviewed function throws(block: () => unknown, error: AssertPredicate, message?: string | Error): void;
     */
    export function throws(
      block: AssertBlock,
      error: unknown,
      message?: AssertMessage,
    ): void;

    /**
     * @spec Node.js assert.doesNotThrow
     * @reviewed function doesNotThrow(block: () => unknown, message?: string | Error): void;
     */
    export function doesNotThrow(
      block: AssertBlock,
      message?: AssertMessage,
    ): void;
    /**
     * @spec Node.js assert.doesNotThrow; lib/assert.js expectedException
     * @passesOwnAllocations
     * @reviewed function doesNotThrow(block: () => unknown, error: AssertPredicate, message?: string | Error): void;
     */
    export function doesNotThrow(
      block: AssertBlock,
      error: unknown,
      message?: AssertMessage,
    ): void;

    /**
     * @spec Node.js assert.ifError
     * @reviewed function ifError(value: unknown): asserts value is null | undefined;
     */
    export function ifError(
      value: unknown,
    ): Effects<{}, Asserts<0, null | undefined>>;

    /**
     * @spec Node.js assert.fail
     * @reviewed function fail(message?: string | Error): never;
     */
    export function fail(message?: AssertMessage): never;
  }

  export default strict;
}

declare module "node:module" {
  /**
   * @spec Node.js module.stripTypeScriptTypes; process.emitWarning
   * @stores other
   * @reviewed function stripTypeScriptTypes(code: string, options?: StripTypeScriptTypesOptions): string;
   */
  export function stripTypeScriptTypes(code: string): string;

  /**
   * @spec Node.js module.isBuiltin
   * @reviewed function isBuiltin(moduleName: string): boolean;
   */
  export function isBuiltin(moduleName: string): Effects<{}, boolean>;

  /**
   * @spec Node.js module.createRequire
   * @reviewed function createRequire(path: string | URL): NodeJS.Require;
   */
  export function createRequire(path: string): (id: string) => unknown;
}

declare module "node:child_process" {
  /**
   * Restricted synchronous form naming every option key read without invoking
   * client code; empty footprint on normal return and throw.
   * @spec Node.js child_process.execFileSync
   * @onThrow footprint
   * @reviewed function execFileSync(
   *         file: string,
   *         args: readonly string[],
   *         options: ExecFileSyncOptionsWithStringEncoding,
   *     ): string;
   */
  export function execFileSync(
    file: string,
    args: readonly string[],
    options: {
      readonly encoding: "utf8";
      readonly stdio: PipedStdio;
      readonly input?: string | undefined;
      readonly maxBuffer?: number | undefined;
      readonly env?: undefined;
      readonly shell?: false | undefined;
      readonly cwd?: string | undefined;
      readonly argv0?: string | undefined;
      readonly detached?: boolean | undefined;
      readonly uid?: number | undefined;
      readonly gid?: number | undefined;
      readonly windowsHide?: boolean | undefined;
      readonly windowsVerbatimArguments?: boolean | undefined;
      readonly timeout?: number | undefined;
      readonly killSignal?: string | number | undefined;
    },
  ): Effects<{ onThrow: true }, string>;

  /**
   * General synchronous form with piped stdout and string `env` record.
   * @spec Node.js child_process.execFileSync
   * @reviewed function execFileSync(
   *         file: string,
   *         args: readonly string[],
   *         options: ExecFileSyncOptionsWithStringEncoding,
   *     ): string;
   */
  export function execFileSync(
    file: string,
    args: readonly string[],
    options: {
      readonly encoding: "utf8";
      readonly input?: string | undefined;
      readonly maxBuffer?: number | undefined;
      readonly stdio?: PipedStdio | undefined;
      readonly env?: StringRecord | undefined;
    },
  ): string;

  /**
   * @spec Node.js child_process.spawnSync
   * @reviewed function spawnSync(
   *         command: string,
   *         args: readonly string[],
   *         options: SpawnSyncOptionsWithStringEncoding,
   *     ): SpawnSyncReturns<string>;
   */
  export function spawnSync(
    command: string,
    args: readonly string[],
    options: {
      readonly encoding: "utf8";
      readonly stdio?: undefined;
      readonly env?: undefined;
      readonly timeout?: number | undefined;
      readonly cwd?: string | undefined;
      readonly maxBuffer?: number | undefined;
      readonly input?: string | undefined;
    },
  ): {
    readonly pid: number;
    readonly status: number | null;
    readonly signal: string | null;
    readonly stdout: string | undefined;
    readonly stderr: string | undefined;
    readonly error?: unknown;
  };
}

declare module "node:fs" {
  /**
   * @spec Node.js fs.readdirSync
   * @reviewed export function readdirSync(
   *         path: PathLike,
   *         options: ObjectEncodingOptions & {
   *             withFileTypes: true;
   *             recursive?: boolean | undefined;
   *         },
   *     ): Dirent[];
   */
  export function readdirSync(
    path: string,
    options: {
      readonly withFileTypes: true;
      readonly encoding?: "utf8" | undefined;
      readonly recursive?: false | undefined;
      readonly signal?: undefined;
    },
  ): Dirent[];

  /**
   * @spec Node.js fs.readdirSync
   * @reviewed export function readdirSync(
   *         path: PathLike,
   *         options?:
   *             | {
   *                 encoding: BufferEncoding | null;
   *                 withFileTypes?: false | undefined;
   *                 recursive?: boolean | undefined;
   *             }
   *             | BufferEncoding
   *             | null,
   *     ): string[];
   */
  export function readdirSync(path: string): string[];

  /**
   * @spec Node.js fs.statSync
   * @reviewed (path: PathLike, options?: undefined): Stats;
   */
  export function statSync(path: string): {
    dev: number;
    mode: number;
    nlink: number;
    uid: number;
    gid: number;
    rdev: number;
    blksize: number;
    ino: number;
    size: number;
    blocks: number;
    atimeMs: number;
    mtimeMs: number;
    ctimeMs: number;
    birthtimeMs: number;
    isFile(): unknown;
    isDirectory(): unknown;
    isBlockDevice(): unknown;
    isCharacterDevice(): unknown;
    isSymbolicLink(): unknown;
    isFIFO(): unknown;
    isSocket(): unknown;
  };

  /**
   * @spec Node.js fs.statSync
   * @reviewed (
   *             path: PathLike,
   *             options: StatSyncOptions & {
   *                 bigint: true;
   *             },
   *         ): BigIntStats;
   */
  export function statSync(
    path: string,
    options: {
      readonly bigint: true;
      readonly throwIfNoEntry?: true | undefined;
    },
  ): BigIntStats;

  /**
   * @spec Node.js fs.writeFileSync
   * @reviewed export function writeFileSync(
   *         file: PathOrFileDescriptor,
   *         data: string | NodeJS.ArrayBufferView,
   *         options?: WriteFileOptions,
   *     ): void;
   */
  export function writeFileSync(file: string, data: string): undefined;

  /**
   * @spec Node.js fs.writeFileSync
   * @reviewed export function writeFileSync(
   *         file: PathOrFileDescriptor,
   *         data: string | NodeJS.ArrayBufferView,
   *         options?: WriteFileOptions,
   *     ): void;
   */
  export function writeFileSync(
    file: string,
    data: string,
    options: {
      readonly mode: number;
      readonly encoding?: "utf8" | undefined;
      readonly signal?: undefined;
      readonly flush?: boolean | undefined;
      readonly flag?: "w" | undefined;
    },
  ): undefined;

  /**
   * @spec Node.js fs.mkdirSync
   * @reviewed export function mkdirSync(
   *         path: PathLike,
   *         options: MakeDirectoryOptions & {
   *             recursive: true;
   *         },
   *     ): string | undefined;
   */
  export function mkdirSync(
    path: string,
    options: {
      readonly recursive: true;
      readonly mode?: number | undefined;
    },
  ): string | undefined;

  /**
   * @spec Node.js fs.chmodSync
   * @reviewed export function chmodSync(path: PathLike, mode: Mode): void;
   */
  export function chmodSync(path: string, mode: number): undefined;

  /**
   * @spec Node.js fs.readFileSync
   * @reviewed export function readFileSync(
   *         path: PathOrFileDescriptor,
   *         options:
   *             | {
   *                 encoding: BufferEncoding;
   *                 flag?: string | undefined;
   *             }
   *             | BufferEncoding,
   *     ): string;
   */
  export function readFileSync(path: string, encoding: "utf8"): string;

  /**
   * @spec Node.js fs.readFileSync
   * @reviewed export function readFileSync(
   *         path: PathOrFileDescriptor,
   *         options?: {
   *             encoding?: null | undefined;
   *             flag?: string | undefined;
   *         } | null,
   *     ): NonSharedBuffer;
   * @reviewed export function readFileSync(
   *         path: PathOrFileDescriptor,
   *         options?: {
   *             encoding?: null | undefined;
   *             flag?: string | undefined;
   *         } | null,
   *     ): Buffer;
   */
  export function readFileSync(path: string): Buffer;

  /**
   * @spec Node.js fs.existsSync
   * @reviewed export function existsSync(path: PathLike): boolean;
   */
  export function existsSync(path: string): boolean;

  /**
   * @spec Node.js fs.mkdtempSync
   * @reviewed export function mkdtempSync(prefix: string, options?: EncodingOption): string;
   */
  export function mkdtempSync(prefix: string): string;

  /**
   * @spec Node.js fs.rmSync
   * @reviewed export function rmSync(path: PathLike, options?: RmOptions): void;
   */
  export function rmSync(
    path: string,
    options: {
      readonly recursive: true;
      readonly force: true;
    },
  ): undefined;

  /**
   * @spec Node.js fs.realpathSync
   * @reviewed export function realpathSync(path: PathLike, options?: EncodingOption): string;
   */
  export function realpathSync(path: string): string;
}

declare module "node:crypto" {
  /**
   * @spec Node.js crypto.createHash
   * @reviewed function createHash(algorithm: string, options?: HashOptions): Hash;
   */
  export function createHash(algorithm: "sha256"): Hash;
}

declare module "node:path" {
  /**
   * @spec Node.js path.join
   * @reviewed join(...paths: string[]): string;
   */
  export function join(...paths: string[]): Effects<{}, string>;

  /**
   * @spec Node.js path.resolve
   * @reviewed resolve(...paths: string[]): string;
   */
  export function resolve(...paths: string[]): string;

  /**
   * @spec Node.js path.dirname
   * @onThrow footprint
   * @reviewed dirname(path: string): string;
   */
  export function dirname(path: string): Effects<{ onThrow: true }, string>;

  /**
   * @spec Node.js path.basename
   * @onThrow footprint
   * @reviewed basename(path: string, suffix?: string): string;
   */
  export function basename(
    path: string,
    suffix?: string,
  ): Effects<{ onThrow: true }, string>;

  /**
   * @spec Node.js path.relative
   * @reviewed relative(from: string, to: string): string;
   */
  export function relative(from: string, to: string): string;

  /**
   * @spec Node.js path.sep
   * @reviewed readonly sep: "\\" | "/";
   */
  export const sep: "\\" | "/";
}

declare module "node:os" {
  /**
   * @spec Node.js os.tmpdir
   * @reviewed function tmpdir(): string;
   */
  export function tmpdir(): string;

  /**
   * @spec Node.js os.availableParallelism
   * @reviewed function availableParallelism(): number;
   */
  export function availableParallelism(): Effects<{}, number>;

  /**
   * @spec Node.js os.userInfo
   * @reviewed function userInfo(options?: UserInfoOptionsWithStringEncoding): UserInfo<string>;
   * @reviewed function userInfo(options?: { encoding: BufferEncoding }): UserInfo<string>;
   */
  export function userInfo(): {
    username: string;
    uid: number;
    gid: number;
    shell: string | null;
    homedir: string;
  };
}

declare module "node:util/types" {
  /**
   * @spec Node.js util.types.isUint8Array
   * @reviewed function isUint8Array(object: unknown): object is Uint8Array;
   */
  export function isUint8Array(
    object: unknown,
  ): Effects<{}, Guards<0, Uint8Array>>;
}

declare module "node:url" {
  /**
   * @spec Node.js url.fileURLToPath
   * @reviewed function fileURLToPath(url: string | URL, options?: FileUrlToPathOptions): string;
   */
  export function fileURLToPath(url: string): Effects<{}, string>;

  /**
   * @spec Node.js url.pathToFileURL
   * @lowering serialized:%PathToFileURL:href%
   * @reviewed function pathToFileURL(path: string, options?: PathToFileUrlOptions): URL;
   */
  export function pathToFileURL(path: string): URL;
}
