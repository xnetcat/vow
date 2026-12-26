// The types of vow.js, for TypeScript.
// Part of `vow build --target wasm --loader`. You may use, copy and change it for any purpose, without conditions: web/LICENSE.
// SPDX-License-Identifier: 0BSD

/** How a value crosses: see "Types" at the start of vow.js. */
export type Kind = "i64" | "big" | "f64" | "bool" | "str" | "bytes" | "view" | "unit" | "handle";

/** What JavaScript gets for a parameter of an import that has this kind. */
export type Given<K extends Kind> =
  K extends "i64" | "f64" ? number
  : K extends "big" ? bigint
  : K extends "bool" ? boolean
  : K extends "str" ? string
  : K extends "bytes" | "view" ? Uint8Array
  : undefined;

/** A function that the program has from its host: an `extern proc`. */
export interface Import {
  params: readonly Exclude<Kind, "unit" | "handle">[];
  /** Without it, "unit". */
  result?: "i64" | "big" | "f64" | "bool" | "unit";
  // The kinds in `params` say what the arguments are, which no type says here.
  // deno-lint-ignore no-explicit-any
  fn: (...args: any[]) => unknown;
  /** Only in a nested group: the module need not import it. */
  optional?: boolean;
}

/** How to pass the values of an export, where that is not the usual way. */
export interface Export {
  params: readonly Exclude<Kind, "unit" | "view">[];
  result?: Exclude<Kind, "view">;
}

export interface Options {
  /** What the program prints. Without it, the standard output of the process, or the console of a page. */
  stdout?: (text: string) => void;
  /** Every byte written to stream 1 or 2, as it is; then `stdout` is not called. */
  output?: (stream: 1 | 2, bytes: Uint8Array) => void;
  stdin?: string | Uint8Array;
  args?: readonly string[];
  env?: Readonly<Record<string, string>>;
  /** By "module.name", or nested by module and name. */
  imports?: Readonly<Record<string, Import | Readonly<Record<string, Import>>>>;
  exports?: Readonly<Record<string, Export>>;
  /** For a program with threads: how many a `par let` may use. */
  processors?: number;
  /** For a program with threads: is told the error that ended it while no call was running. */
  ended?: (error: unknown) => void;
  /** So many milliseconds a program that can be stopped may compute in one go, also in `main` and `call` of one with threads. An error for a module that was built without `--stoppable`. */
  patience?: number;
}

/** A linear value of a program. `T` is its type there. */
export class VowHandle<T extends string = string> {
  // Nothing else has the shape of a handle.
  #private;
  private constructor();
  /** The type, as the program writes it. */
  readonly type: T;
  /** Whether a call has used it up. */
  readonly used: boolean;
}

/** The program ended itself. */
export class VowAbort extends Error {
  constructor(code: number, options?: { reason?: string; cause?: unknown });
  readonly code: number;
  /** Which sum did not fit, and where; nothing if the memory was not enough. */
  readonly reason?: string;
}

// deno-lint-ignore no-explicit-any
type Functions<E> = { [K in keyof E]: (...args: any[]) => unknown };

/** A loaded program. `E` are its exports: `Exports` of the file that `--loader` writes beside the module. */
export interface Program<E extends Functions<E>> {
  readonly exports: Readonly<E>;
  /** Runs `main`, and gives the exit status that the native program would have. */
  main(): Promise<number>;
  /** Calls an export where it may wait for other threads. */
  call<K extends keyof E & string>(name: K, ...args: Parameters<E[K]>): Promise<ReturnType<E[K]>>;
  /** Ends the program, with all its threads. */
  stop(): Promise<void>;
  /** What is still allocated. */
  live(): { blocks: number; bytes: number };
  /** Whether the program can have threads. */
  readonly threads: boolean;
  /** Whether it has the import with this module and name. */
  uses(module: string, name: string): boolean;
  readonly memory: WebAssembly.Memory | null;
  readonly instance: WebAssembly.Instance;
}

/** What `loadVow` takes: the bytes of a module, a response with them, or a module that was compiled before. */
export type Source = ArrayBuffer | ArrayBufferView | Response | WebAssembly.Module;

// deno-lint-ignore no-explicit-any
export function loadVow<E extends Functions<E> = Record<string, (...args: any[]) => any>>(
  source: Source | Promise<Source>,
  options?: Options,
): Promise<Program<E>>;
