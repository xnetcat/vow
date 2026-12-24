// The types of play.js. SPDX-License-Identifier: 0BSD

/** The text of `main.vow`, or the text of each file by its name. */
export type Files = string | Record<string, string>;

export interface Fact {
  /** Null for a fact without a name, such as the condition of an `if`. */
  name: string | null;
  /** `c` for a fact `Eq(Bool, c, true)`, else the whole type. */
  text: string;
}

export interface Diagnostic {
  code: string;
  message: string;
  file: string;
  /** The place in the text of `file`, in units of UTF-16. `from === to` where something is missing. */
  from: number;
  to: number;
  /** The start as `vow check` prints it: both from 1, the column in characters. */
  line: number;
  col: number;
  /** What was to be proved, written as in `Fact`. */
  goal: string | null;
  /** What was known there. */
  facts: Fact[];
  /** Values for which the facts hold and the goal does not. */
  counterexample: { name: string; value: string }[] | null;
  /** All notes, also those that `goal`, `facts` and `counterexample` come from. */
  notes: string[];
  /** The whole diagnostic as `vow check` prints it. */
  text: string;
}

export interface Proved {
  /**
   * "fact": the solver found the proof for an argument that was left out or written as `auto`; both checkers accepted it.
   * "value": a linear value is used up exactly once, however the program goes.
   */
  kind: "fact" | "value";
  file: string;
  /** For a fact the `auto`, or the call, loop or `continue` where it was left out; for a value its last use in the text. */
  from: number;
  to: number;
  /** Such as `at < n`, `Eq(Bool, k == 0, false)`, `Eq(Nat, a, b)` or `seats is freed once` ("used up" when it is not a `drop` that takes it). */
  goal: string;
  /** What it is for, such as "`hi` of `Array.set`". Null for what is no argument. */
  by: string | null;
}

export interface Checked {
  ok: boolean;
  diagnostics: Diagnostic[];
  /** All declarations that were checked, those of the library included; 0 when the text does not parse. */
  declarations: number;
  /** Those of the program's own files. */
  own: number;
  /** The laws of the library that the program depends on. */
  laws: string[];
  /** The axioms that the program itself declares. */
  axioms: string[];
  /** SHA-256 of the program's own declarations, 64 hex digits; null when the text does not parse. */
  hash: string | null;
  /** Milliseconds from the call to the answer. */
  ms: number;
}

export interface Said extends Checked {
  /**
   * What was proved in the program's own declarations that check, in the order of the text, also when others are wrong.
   * Nothing for what a `derive` stands for. Null when it was not asked for, or is nested too deeply to be told.
   */
  proved: Proved[] | null;
}

export interface Built extends Checked {
  /** The WebAssembly module, for web/vow.js. Null when the program does not check or cannot be built. */
  wasm: Uint8Array | null;
  size: number;
}

export interface BuildOptions {
  /** With the exports of a page (std/ui.vow) and without `main`. */
  page?: boolean;
  /** The most memory that the program may take; null for as much as there is. 1024. */
  megabytes?: number | null;
  /** Whether it may use vector instructions. True. */
  vectors?: boolean;
}

export interface RunOptions {
  /** The standard input. */
  input?: string | Uint8Array;
  args?: string[];
  env?: Record<string, string>;
  /** What the program writes, as it comes. Stream 1 is the output, 2 are the errors. */
  onOutput?: (text: string, stream: 1 | 2) => void;
  /** The program is stopped after this time. 10. */
  seconds?: number;
  /** The program is stopped when it has written so many characters. 1048576. */
  most?: number;
  megabytes?: number | null;
  vectors?: boolean;
  signal?: AbortSignal;
}

export interface Ran extends Omit<Checked, "ms"> {
  /** The exit status, as that of `vow run`: 125 when the program was not built, 126 when it could not be started. Null when it was stopped. */
  code: number | null;
  output: string;
  errors: string;
  stopped: null | "time" | "output" | "stopped";
  size: number;
  /** Milliseconds: to check and build, to run (with the start of a worker), and in all. Without a module only `ms`. */
  compiled?: number;
  ran?: number;
  ms: number;
}

export interface Text {
  ok: boolean;
  text: string | null;
  diagnostics: Diagnostic[];
}

export interface Hover {
  from: number;
  to: number;
  /** A declaration, `name: type`, or a goal with what is known, in the notation of the language. */
  code: string;
  declaration: boolean;
  /** The comment above the declaration. */
  comment: string;
}

export interface Completions {
  /** What a completion replaces. */
  from: number;
  to: number;
  /** The best ones first. */
  items: { label: string; kind: "variable" | "field" | "type" | "constructor" | "function" | "module" | "keyword"; detail: string; comment: string }[];
}

export type Paint =
  | "namespace" | "type" | "enumMember" | "function" | "parameter" | "variable" | "property"
  | "keyword" | "comment" | "string" | "number" | "operator" | "macro";

export interface Page extends Checked {
  size: number;
  stop(): void;
}

export interface Play {
  /** Resolves when the compiler is there; rejects when it cannot be loaded. Nobody has to wait for it. */
  ready: Promise<void>;
  /** Null when a newer `check` took the place of this one. */
  check(files: Files, options?: { proved?: boolean }): Promise<Said | null>;
  build(files: Files, options?: BuildOptions): Promise<Built>;
  run(files: Files, options?: RunOptions): Promise<Ran>;
  /** Runs a program with a web view (std/ui.vow) inside of `element`. `ok` is false when it was not started. */
  runPage(files: Files, element: Element, options?: { effects?: object; imports?: object; failed?: (error: Error) => void }): Promise<Page>;
  format(text: string): Promise<Text>;
  /** What each `derive` of the first file stands for. */
  expand(files: Files): Promise<Text>;
  /** `offset` is in the first file. */
  hover(files: Files, offset: number): Promise<Hover | null>;
  complete(files: Files, offset: number): Promise<Completions | null>;
  /** What each word is, in order; what is left out, such as brackets, has no kind. */
  paint(text: string): Promise<{ from: number; to: number; kind: Paint }[]>;
  stop(): void;
}

export function startPlay(options?: { base?: string | URL; patience?: number }): Play;
