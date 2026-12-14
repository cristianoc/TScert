// Declarative contracts for Node global values (`@types/node`), loaded into
// `globalsSpec` (`tools/library-globals.mts`; SOURCE-CONTRACTS.md, "Library
// globals", "Node's process", "Node's `Buffer` and `TextDecoder`", "Node's
// `URL`", "Module metadata").
//
// Every entry is pinned verbatim against `@types/node` via `@reviewed`.
import type { Self } from "./helpers.d.ts";
import type { Buffer, TextDecoder, Uint8Array, URL } from "./types.d.ts";

type Primitive = null | undefined | boolean | number | string | bigint | symbol;
type Signal = "SIGINT" | "SIGTERM" | "SIGHUP" | "SIGUSR1" | "SIGUSR2";

/**
 * @origin @types/node
 * @openRead close, kill, once, exitCode, signalCode
 */
declare const process: {
  /**
   * @spec Node.js process.argv
   * @reviewed argv: string[];
   */
  readonly argv: readonly string[];

  /**
   * @spec Node.js process.execPath
   * @reviewed execPath: string;
   */
  readonly execPath: string;

  /**
   * @spec Node.js process.pid
   * @reviewed readonly pid: number;
   */
  readonly pid: number;

  /**
   * @spec Node.js process.execArgv
   * @reviewed execArgv: string[];
   */
  readonly execArgv: readonly string[];

  /**
   * @spec Node.js process.platform
   * @reviewed readonly platform: Platform;
   */
  readonly platform: string;

  /**
   * @spec Node.js process.arch
   * @reviewed readonly arch: Architecture;
   */
  readonly arch: string;

  /**
   * @spec Node.js process.env
   * @reviewed env: ProcessEnv;
   */
  readonly env: { readonly [k: string]: string | undefined };

  /**
   * @spec Node.js process.exit
   * @reviewed exit(code?: number | string | null): never;
   * @reviewed exit(code?: number | string | null | undefined): never;
   */
  exit(code?: number): never;

  /**
   * @spec Node.js process.kill
   * @reviewed kill(pid: number, signal?: string | number): true;
   */
  kill(pid: number, signal: Signal): true;

  /**
   * @spec Node.js process, event 'exit', process.on
   * @callsArgs later
   * @reviewed on(event: "beforeExit", listener: BeforeExitListener): this;
   */
  on(event: "beforeExit", listener: (arg: number) => unknown): Self;
  /**
   * @spec Node.js process, event 'exit', process.on
   * @callsArgs later
   * @reviewed on(event: "exit", listener: ExitListener): this;
   */
  on(event: "exit", listener: (arg: number) => unknown): Self;
  /**
   * @spec Node.js process, event 'exit', process.on
   * @callsArgs later
   * @reviewed on(event: Signals, listener: SignalsListener): this;
   * @reviewed on(event: string | symbol, listener: (...args: any[]) => void): this;
   */
  on(event: Signal, listener: (arg: string) => unknown): Self;

  /**
   * @spec Node.js process, event 'exit', process.once
   * @callsArgs later
   * @reviewed once(event: "beforeExit", listener: BeforeExitListener): this;
   */
  once(event: "beforeExit", listener: (arg: number) => unknown): Self;
  /**
   * @spec Node.js process, event 'exit', process.once
   * @callsArgs later
   * @reviewed once(event: "exit", listener: ExitListener): this;
   */
  once(event: "exit", listener: (arg: number) => unknown): Self;
  /**
   * @spec Node.js process, event 'exit', process.once
   * @callsArgs later
   * @reviewed once(event: Signals, listener: SignalsListener): this;
   * @reviewed once(event: string | symbol, listener: (...args: any[]) => void): this;
   */
  once(event: Signal, listener: (arg: string) => unknown): Self;
};

/**
 * @globalName Buffer
 * @origin @types/node
 */
declare namespace BufferGlobal {
  /**
   * @spec Node.js buffer Buffer.from
   * @reviewed from(string: WithImplicitCoercion<string>, encoding?: BufferEncoding): Buffer<ArrayBuffer>;
   * @reviewed from(data: WithImplicitCoercion<Uint8Array | readonly number[] | string>): Buffer<ArrayBuffer>;
   */
  function from(input: string): Buffer;

  /**
   * @spec Node.js buffer Buffer.compare
   * @reviewed compare(buf1: Uint8Array, buf2: Uint8Array): -1 | 0 | 1;
   */
  function compare(buf1: Uint8Array, buf2: Uint8Array): Effects<{}, -1 | 0 | 1>;
}

/**
 * @globalName TextDecoder
 * @origin @types/node
 * @constructs
 * @spec WHATWG Encoding TextDecoder
 * @reviewed TextDecoder: typeof globalThis extends {
 *             onmessage: any;
 *             TextDecoder: infer TextDecoder;
 *         } ? TextDecoder
 *             : typeof _TextDecoder
 */
declare const TextDecoderGlobal: {
  new (
    label?: string,
    options?: {
      readonly fatal?: boolean | undefined;
      readonly ignoreBOM?: boolean | undefined;
    },
  ): TextDecoder;
};

/**
 * @globalName URL
 * @origin @types/node
 * @constructs
 * @spec WHATWG URL
 * @lowering serialized:%URL:href%
 * @reviewed URL: typeof globalThis extends {
 *             onmessage: any;
 *             URL: infer T;
 *         } ? T
 *             : typeof _URL
 */
declare const URLGlobal: {
  new (input: string, base?: string): Effects<{}, URL>;
};

/**
 * Node `import.meta` members (each lowers to its `%ImportMeta:*%` intrinsic).
 * @globalName import.meta
 * @origin @types/node
 */
declare namespace ImportMetaGlobal {
  /**
   * @spec Node.js import.meta.url
   * @lowering intrinsic:%ImportMeta:url%
   * @reviewed url: string;
   */
  const url: unknown;
  /**
   * @spec Node.js import.meta.dirname
   * @lowering intrinsic:%ImportMeta:dirname%
   * @reviewed dirname: string;
   */
  const dirname: unknown;
  /**
   * @spec Node.js import.meta.filename
   * @lowering intrinsic:%ImportMeta:filename%
   * @reviewed filename: string;
   */
  const filename: unknown;
  /**
   * @spec Node.js import.meta.resolve
   * @lowering intrinsic:%ImportMeta:resolve%
   * @reviewed resolve(specifier: string, parent?: string | URL): string;
   * @reviewed resolve(specifier: string, parent?: string | URL | undefined): string;
   */
  function resolve(specifier: string): unknown;
}

/** @origin @types/node */
declare namespace console {
  /**
   * @spec WHATWG Console.log(message?: any, ...optionalParams: any[]): void;
   * @host obligated each argument: the host formats every reachable key of an object argument
   * @reviewed log(message?: any, ...optionalParams: any[]): void;
   */
  function log(message?: Primitive, ...optionalParams: Primitive[]): undefined;

  /**
   * @spec WHATWG Console.error(message?: any, ...optionalParams: any[]): void;
   * @host obligated each argument: the host formats every reachable key of an object argument
   * @reviewed error(message?: any, ...optionalParams: any[]): void;
   */
  function error(
    message?: Primitive,
    ...optionalParams: Primitive[]
  ): undefined;
}

/**
 * @origin @types/node
 * @spec WHATWG HTML timers clearTimeout
 * @reviewed function clearTimeout(timeout: NodeJS.Timeout | string | number | undefined): void;
 * @reviewed function clearTimeout(timeoutId: NodeJS.Timeout | string | number | undefined): void;
 */
declare function clearTimeout(timeout: unknown): undefined;

/**
 * @origin @types/node
 * @spec WHATWG HTML timer initialization steps, setTimeout
 * @callsArgs later
 * @reviewed function setTimeout<TArgs extends any[]>(
 *             callback: (...args: TArgs) => void,
 *             delay?: number,
 *             ...args: TArgs
 *         ): NodeJS.Timeout;
 * @reviewed function setTimeout(callback: (_: void) => void, delay?: number): NodeJS.Timeout;
 * @reviewed function setTimeout<TArgs extends any[]>(
 *             callback: (...args: TArgs) => void,
 *             ms?: number,
 *             ...args: TArgs
 *         ): NodeJS.Timeout;
 * @reviewed function setTimeout(callback: (args: void) => void, ms?: number): NodeJS.Timeout;
 */
declare function setTimeout(callback: () => unknown, delay?: number): unknown;

/**
 * @origin @types/node
 * @spec WHATWG HTML structuredClone
 * @reviewed function structuredClone<T>(
 *             value: T,
 *             options?: { transfer?: Transferable[] },
 *         ): T;
 * @reviewed function structuredClone<T>(
 *         value: T,
 *         transfer?: { transfer: ReadonlyArray<import("worker_threads").TransferListItem> },
 *     ): T;
 */
declare function structuredClone(value: unknown): unknown;
