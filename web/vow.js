/**
 * vow.js: loads a WebAssembly module built by `vow build --target wasm`, in a browser
 * or in Node 22.3 and later, Bun and Deno. No dependencies.
 *
 *   import { loadVow } from "./vow.js";
 *   const app = await loadVow(fetch("prog.wasm"), {          // bytes, ArrayBuffer, Response, WebAssembly.Module or Promise of one
 *     stdout: (text) => {},                                    // what it prints; without this, the process's
 *                                                              // standard output, or the console of a page
 *                                                              // (bytes that are no UTF-8 are U+FFFD in `text`, and as they are in both others)
 *     output: (stream, bytes) => {},                           // or: every byte written to stream 1 or 2, as it is
 *     stdin: "text",                                           // the standard input: a string or Uint8Array
 *     args: ["a", "b"], env: { NAME: "value" },                // what std/env.vow finds
 *     imports: {                                               // every import of the program, see below
 *       "page.row": { params: ["i64", "str"], result: "unit", fn: (step, text) => {} },
 *     },
 *     exports: {                                               // only for exports with numbers beyond
 *       hash: { params: ["str"], result: "big" },              // 2**53: how to pass and get each value
 *     },
 *   });
 *   app.exports.render(110, 64);   // every `export` of the program, by its name
 *   await app.main();              // runs `main`, and gives the exit status of the native program
 *   await app.call("render", 1, 2);   // an export too, where it may wait for other threads
 *   app.stop();                    // ends the program, with all its threads; `app.threads` says whether it can have any
 *   app.live();                    // { blocks, bytes } still allocated; both 0 when nothing leaked
 *   app.memory;                    // the exported WebAssembly.Memory, or null if the program has none
 *
 * The outside world (std/io.vow and the modules on it) is the import `vow.sys`, which this file
 * implements (`systemCalls` below). In Node: files and directories through `node:fs`, the standard
 * streams, clocks, waiting and random bytes, and for a program with threads sockets, pipes and signals (vow-net.js); without `stdin` and
 * `env` the process's own are used, and without `output` its standard error. In a browser: the streams given here, arguments, environment,
 * clocks and random bytes; waiting only in a worker. Everything else is the error ENOSYS (38, "not supported here"), which the program sees
 * as a value.
 *
 * Imports: `extern proc f(..) -> R = "module" "name";` is the import (module, name). Declare each one
 * either way; externs that share a module and name are one import.
 *   "module.name": { params, result, fn }        the two strings joined by a dot. Either string may itself
 *                                                contain dots, as long as only one import of the program
 *                                                joins to that key.
 *   "module": { "name": { params, result, fn } } nested: exact for any two strings. Needed when two imports
 *                                                join to the same key, such as ("a.b", "c") and ("a", "b.c").
 *                                                Here a signature may have `optional: true`, for a module that
 *                                                does not import it.
 *
 * Types (the strings in `params` and `result`):
 *   "i64"  a JS number. A value outside +-(2**53 - 1) throws RangeError instead of rounding. Numbers
 *          and BigInts are both accepted as arguments you pass in; you always get a number back.
 *   "big"  an i64 as a BigInt, always, with no range limit.
 *   "f64"  an f64: a JS number, every one of them. A BigInt is refused.
 *   "bool" true or false. Wasm sees 1 or 0; any non-zero value from the program counts as true.
 *   "str"  a `Str` or `ref Str`: one JS string (UTF-8 decoded, copied, so it is yours to keep). An import
 *          cannot return one.
 *   "unit" result only: nothing.
 *   "bytes" as "str", but as a Uint8Array of its own, for text that need not be UTF-8.
 *   "view" imports only, as a parameter: a Uint8Array on the program's memory itself, without a copy.
 *          Use it before `fn` returns and before anything else calls the program; keep nothing of it.
 * An import's `fn` must be a function. An f64 of the program must be declared "f64" and nothing else
 * may be: a value of the wrong kind throws a TypeError.
 *
 * Exports. The module describes its exports, so none has to be declared: an i64 is an "i64", a `Str`
 * a "str" (a string or a Uint8Array when you pass one), and so on. `exports` changes that for the ones it
 * names: "big" for "i64", "bytes" for "str". There, a handle is a "handle".
 *
 * Handles. An export may return a linear value, such as the state of an application, and take one.
 * Here it is a VowHandle: an object that says nothing about the value but its type (`handle.type`). The
 * program owns such a value exactly once, and so do you: an export that takes it as `s: State` uses it up
 * (`handle.used` is then true), and passing it again is an error, thrown before the program runs. An
 * export that takes it as `ref s: State` only borrows it. A handle of another type or of another program is
 * refused in the same way, and so is one that is borrowed at that moment by a call that is still running. To
 * free a value, call an export of the program that does. The proofs of the program hold for the
 * handles made here; code that calls `app.instance.exports` with numbers of its own, or writes to
 * `app.memory`, is outside what they cover.
 *
 * Threads. A module that starts threads (`spawn`, std/chan.vow, or built with `--threads`) is loaded in the same way:
 * vow-threads.js and vow-worker.js, which lie next to this file, run each thread in a worker. The thread that calls
 * `loadVow` starts them, runs the functions in `imports` whoever calls them, and writes the output, so it has to come
 * back to its event loop, and the program may not wait on it. So:
 *   app.exports.f(..)     runs on this thread. If it has to wait for another one (`chan.recv` while there is nothing),
 *                         that is an error, which ends the program.
 *   app.call("f", ..)     runs in a worker and may wait: a promise of the result.
 *   app.main()            also runs in a worker. When `main` returns, the program ends, with all its threads.
 * What ends one thread before its time ends the program: every call that has not returned fails with the error, and
 * when there is none, the option `ended: (error) => {}` is told (without it, the console).
 *   processors: n         an option: how many threads a `par let` may use. All that the machine has when it is not given.
 * In a page the memory can be shared only when the server sends `Cross-Origin-Opener-Policy: same-origin` and
 * `Cross-Origin-Embedder-Policy: require-corp` with it; loading fails with an error that says so.
 *
 * Programs that never end. A module of a page, one with threads and one built with `--stoppable` asks now and then whether
 * to go on, while it computes:
 *   patience: ms          an option: how long one call may compute before the program is ended with an error whose name is "VowPatience".
 *                         For ever when it is not given; `mount` gives 10000. With another module it is an error to give one. What the program calls of the host counts for at most 10
 *                         milliseconds each time, so that it may wait for the user.
 *                         With threads also: how long `app.main()` and each `app.call()` may compute in their workers without waiting for
 *                         another thread, the clock or the outside world. Threads that the program itself starts have no limit.
 * `app.stop()` ends all threads of a program within some milliseconds, also those that compute, in every engine.
 *
 * Loading fails with a LinkError-style Error, before the program runs, when: the module imports
 * something you did not declare; you declare an import it does not have, or one twice; a dotted key
 * fits two imports; a declared export is missing or takes a different number of parameters; a type
 * name is unknown. The program's
 * `abort(code)` throws a VowAbort (an Error with `.code`, a number, and `.reason`, which sum did not fit and where), and so does
 * running out of memory (134) and a recursion that is too deep for the engine's stack (139, with the engine's error as `.cause`).
 * What an import throws comes out as it is. After an abort or any exception
 * thrown from inside an import, the instance has stopped midway, with memory in any state: every later call
 * of an export throws, and there is nothing to do but to load the program again.
 *
 * This file goes into every page that `vow build --target web` makes. You may use, copy and
 * change it for any purpose, without conditions: web/LICENSE.
 * SPDX-License-Identifier: 0BSD
 */
/* @ts-self-types="./vow.d.ts" */

const MAX = BigInt(Number.MAX_SAFE_INTEGER);
const BUILTIN = new Set(["print_i64", "print_bytes", "abort", "sys", "tick"]);
const SECRETS = 5; // vow.secret0 to vow.secret4
const SECRET = /^secret[0-4]$/;
const TYPES = new Set(["i64", "big", "bool", "str", "unit", "f64", "bytes", "view", "handle"]);
const TEXT = new Set(["str", "bytes", "view"]);
// What only a module with threads imports from `vow`.
const FOR_THREADS = new Set(["memory", "sleeps", "processors", "cannot", "sleeping"]);

const OUT_OF_MEMORY = 134;
const STACK_OVERFLOW = 139;
const TOO_DEEP = "stack overflow: the recursion is too deep";

export class VowAbort extends Error {
  constructor(code, { reason, ...options } = {}) {
    const why = reason ? `: ${reason}` : code === OUT_OF_MEMORY ? " (out of memory)" : "";
    super(code === STACK_OVERFLOW ? TOO_DEEP : `vow program aborted with code ${code}${why}`, options);
    this.name = "VowAbort";
    this.code = code;
    this.reason = reason;
  }
}

/**
 * What a program gave to `abort`: the code, and above its lowest eight bits the address of a message or 0. The
 * message has its length there and its bytes from 16 further on. `at(addr, len)` are bytes of the memory.
 */
export function aborted(given, at) {
  const code = Number(BigInt.asUintN(8, given)), text = Number(given >> 8n);
  if (text === 0) return { code };
  const length = new DataView(at(text, 8).slice().buffer).getUint32(0, true);
  return { code, message: new TextDecoder().decode(at(text + 16, length).slice()).trimEnd() };
}

// The engine's own error for a stack that is full: of V8, of JavaScriptCore, and of Firefox, which has a class for it.
const FULL = new Set(["Maximum call stack size exceeded", "Maximum call stack size exceeded.", "too much recursion"]);
const isFull = (error) => (error instanceof RangeError || error?.name === "InternalError") && FULL.has(error.message);
// Those that the functions in `imports` threw, which are theirs.
const theirs = new WeakSet();
/** `error`, or, if the recursion of the program was too deep, what a program says then. */
const named = (error) => (isFull(error) && !theirs.has(error) ? new VowAbort(STACK_OVERFLOW, { cause: error }) : error);
const depth = (n) => (n === 0 ? 0 : 1 + depth(n - 1));
/** Calls a function of `imports`. If its stack was full although there is room here, it was too deep itself, and not the program. */
function host(f, args) {
  try { return f(...args); } catch (error) {
    if (isFull(error)) {
      try { depth(500); } catch { throw error; }
      theirs.add(error);
    }
    throw error;
  }
}

// The insides of a handle, for this file only: { address, type, app, borrowed }.
let inside;
/** A linear value of a program: see "Handles" above. */
export class VowHandle {
  #value;
  constructor(value) {
    if (!making) throw new TypeError("only a program makes a VowHandle");
    this.#value = value;
  }
  get type() { return this.#value.name; }
  get used() { return this.#value.address === null; }
  static { inside = (h) => (typeof h === "object" && h !== null && #value in h ? h.#value : undefined); }
}
let making = false;
function handle(value) {
  making = true;
  try { return new VowHandle(value); } finally { making = false; }
}

const fail = (msg) => { throw new Error(`vow.js: ${msg}`); };

// Wasm value (a BigInt for an i64, a number for an f64) -> JS value, and back.
function isI64(v) {
  if (typeof v !== "bigint") throw new TypeError(`the program passed the f64 ${v}; declare it "f64"`);
  return v;
}
const fromWasm = {
  i64(v) {
    isI64(v);
    if (v > MAX || v < -MAX) throw new RangeError(`i64 ${v} does not fit a JS number exactly; declare it "big"`);
    return Number(v);
  },
  big: isI64,
  bool: (v) => isI64(v) !== 0n,
  unit: () => undefined,
  f64(v) {
    if (typeof v !== "number") throw new TypeError(`the program passed the i64 ${v}; it is not an "f64"`);
    return v;
  },
};
function toI64(v) {
  if (typeof v === "number" && Number.isSafeInteger(v)) return BigInt(v);
  if (typeof v === "bigint" && BigInt.asIntN(64, v) === v) return v;
  throw new TypeError(`expected a safe integer or a 64-bit BigInt, got ${String(v)}`);
}
const toWasm = {
  i64: toI64,
  big: toI64,
  bool: (v) => (v ? 1n : 0n),
  unit: () => undefined,
  f64(v) {
    if (typeof v === "number") return v;
    throw new TypeError(`expected a number, got ${typeof v} ${String(v)}`);
  },
};

function checkSig(where, sig, isExport) {
  if (!sig || !Array.isArray(sig.params)) fail(`${where}: needs params: [...]`);
  const result = sig.result ?? "unit";
  for (const t of [...sig.params, result]) if (!TYPES.has(t)) fail(`${where}: unknown type "${t}"`);
  if (sig.params.includes("unit")) fail(`${where}: "unit" is only allowed as a result`);
  if (!isExport && [...sig.params, result].includes("handle")) fail(`${where}: "handle" is only for exports`);
  if (!isExport && TEXT.has(result)) fail(`${where}: an import cannot return "${result}"`);
  if (isExport && [...sig.params, result].includes("view")) fail(`${where}: "view" is only for parameters of an import`);
  if ((!isExport && typeof sig.fn !== "function")) fail(`${where}: needs a function \`fn\``);
  return result;
}

// A nested `{ name: signature }` group, as opposed to a signature (which holds an array or a function).
const isGroup = (v) => {
  const values = v !== null && typeof v === "object" ? Object.values(v) : [];
  return values.length > 0 && values.every((s) => s !== null && typeof s === "object" && !Array.isArray(s));
};

// Matches the declared imports to the module's: a Map from [module, name] (as JSON) to
// { module, name, sig }, with exactly one entry per import of the module.
function link(wanted, declared) {
  const id = (module, name) => JSON.stringify([module, name]);
  const linked = new Map();
  const notImported = (label) => {
    const has = [...wanted.values()].map((i) => `${i.module}.${i.name}`).join(", ") || "nothing";
    fail(`declared import "${label}" is not imported by the module (it imports: ${has})`);
  };
  const bind = (imp, sig, label) => {
    const k = id(imp.module, imp.name);
    if (linked.has(k)) fail(`import ${k} is declared twice`);
    if (!wanted.has(k)) notImported(label);
    linked.set(k, { ...imp, sig });
  };
  for (const [key, value] of Object.entries(declared)) {
    if (isGroup(value)) {
      for (const [name, sig] of Object.entries(value)) {
        if (!sig.optional || wanted.has(id(key, name))) bind({ module: key, name }, sig, `${key}.${name}`);
      }
    } else {
      const hits = [...wanted.values()].filter((i) => `${i.module}.${i.name}` === key);
      if (hits.length > 1) {
        fail(`"${key}" is ambiguous: it fits [module, name] ${hits.map((i) => id(i.module, i.name)).join(" and ")}; `
          + "declare these nested, as { module: { name: {...} } }");
      }
      if (hits.length === 0) notImported(key);
      bind(hits[0], value, key);
    }
  }
  for (const [k, { module, name }] of wanted) {
    if (!linked.has(k)) fail(`the module imports "${module}.${name}" but no import with that name was declared (module, name: ${k})`);
  }
  return linked;
}

// ----- Exports -----

// What the module says about its exports: { types: [name], exports: Map(name -> { params, result }) }, where a
// handle is "own:N" or "ref:N" with the number N of its type.
function described(module) {
  const [section] = WebAssembly.Module.customSections(module, "vow");
  if (!section) return { types: [], exports: new Map() };
  const { types, exports } = JSON.parse(new TextDecoder().decode(section));
  return { types, exports: new Map(exports.map(([name, params, result]) => [name, { params, result }])) };
}

// The way to pass one value of type `is` (from the module), given what the caller declared for it.
function chosen(where, is, wants) {
  if (wants === undefined || wants === is) return is;
  if (wants === "handle" && is?.includes(":")) return is;
  if (wants === "handle") fail(`${where} is ${is === undefined ? "not described by the module" : `"${is}"`}: it is no handle`);
  if (is === undefined) return wants; // a module without a description: the call itself fails if it is wrong
  const kind = (t) => (TEXT.has(t) ? "str" : t === "f64" ? "f64" : "i64");
  if (is.includes(":") || (kind(wants) !== kind(is) && wants !== "unit")) {
    fail(`${where} is ${is.includes(":") ? "a handle" : `"${is}"`} in the program: it cannot be "${wants}"`);
  }
  return wants;
}

/**
 * Wraps the exports: `ours` is what the module says, `wanted` what the caller declared; `at(address, length)` gives
 * bytes of the memory, and `text(bytes)` a string. `app` stands for this instance in its handles. `state.over` is
 * what ended the program, or null, `state.end(error)` ends it, and `state.within(f)` is `f`, which goes into the program. The result has two functions for each export:
 * `now` calls it here; `later` gives its name and arguments to `state.run`, for the promise of its result.
 */
function wrapExports({ instance, at, text, ours, wanted, state }) {
  const app = {};
  const encoder = new TextEncoder();
  const now = {}, later = new Map();

  const taken = (name, value, kind) => {
    const [mode, type] = kind.split(":");
    const h = inside(value);
    const want = ours.types[type];
    if (!h) throw new TypeError(`${name}: expected a handle of type ${want}, got ${typeof value === "object" ? "an object" : `${typeof value} ${String(value)}`}`);
    if (h.app !== app) throw new TypeError(`${name}: the handle belongs to another program`);
    if (h.type !== Number(type)) throw new TypeError(`${name}: expected a handle of type ${want}, got one of type ${h.name}`);
    if (h.address === null) throw new Error(`${name}: this ${want} was used before; the program gave a new handle for what became of it`);
    if (mode === "own" && h.borrowed > 0) throw new Error(`${name}: this ${want} is borrowed by a call that is still running`);
    return h;
  };
  // A string of the program holding `bytes`; the callee owns it.
  const given = (bytes) => {
    const s = instance.exports["vow.str_new"](BigInt(bytes.length));
    at(Number(s) + 16, bytes.length).set(bytes);
    return s;
  };
  const received = (s, kind) => {
    const bytes = at(Number(s) + 16, Number(wordAt(at, Number(s))));
    const value = kind === "bytes" ? bytes.slice() : text(bytes);
    instance.exports["vow.str_drop"](s);
    return value;
  };

  for (const name of new Set([...ours.exports.keys(), ...Object.keys(wanted)])) {
    const where = `export "${name}"`;
    const f = instance.exports[name];
    if (typeof f !== "function" || name === "memory") fail(`the module has no exported function "${name}"`);
    const is = ours.exports.get(name) ?? {};
    const sig = Object.hasOwn(wanted, name) ? wanted[name] : is;
    if (sig !== is) checkSig(where, sig, true);
    if (f.length !== sig.params.length) fail(`export "${name}" takes ${f.length} parameters, declared ${sig.params.length}`);
    const params = sig.params.map((t, i) => chosen(`${where}: parameter ${i + 1}`, is.params?.[i], t));
    const result = chosen(`${where}: the result`, is.result, sig.result ?? (sig === is ? undefined : "unit"));
    const resultType = result.startsWith("own:") ? Number(result.slice(4)) : -1;

    // The arguments as the module takes them, and what to do with its result, or when there is none.
    const begin = (args) => {
      if (args.length !== params.length) throw new TypeError(`${name} takes ${params.length} arguments, got ${args.length}`);
      if (state.over) throw new Error(`${name}: the program has stopped and cannot be called again`, { cause: state.over.error });
      // First everything that can be refused, so that a refused call changes nothing.
      let held = null;
      let own = false;
      const values = args.map((a, i) => {
        const t = params[i];
        if (t.includes(":")) {
          held = taken(name, a, t);
          own = t.startsWith("own");
          return BigInt(held.address);
        }
        if (!TEXT.has(t)) return toWasm[t](a);
        if (a instanceof Uint8Array) return a;
        if (typeof a !== "string") throw new TypeError(`${name}: expected a string or a Uint8Array, got ${typeof a}`);
        return encoder.encode(a);
      });
      if (held) own ? (held.address = null) : held.borrowed++;
      return {
        raw: () => values.map((v) => (v instanceof Uint8Array ? given(v) : v)),
        value: (r) => {
          if (TEXT.has(result)) return received(r, result);
          if (resultType >= 0) return handle({ address: r, type: resultType, name: ours.types[resultType], app, borrowed: 0 });
          return r;
        },
        done: () => { if (held && !own) held.borrowed--; },
      };
    };
    // Not part of the call: a number that the caller's type does not fit has ended nothing.
    const converted = (r) => (TEXT.has(result) || resultType >= 0 ? r : fromWasm[result](r));

    const whole = state.within((call) => call.value(f(...call.raw())));
    now[name] = (...args) => {
      const call = begin(args);
      let r;
      try { r = whole(call); } catch (error) { throw state.end(error); } finally { call.done(); }
      return converted(r);
    };
    later.set(name, async (...args) => {
      const call = begin(args);
      let r;
      try {
        let raw;
        try { raw = call.raw(); } catch (error) { throw state.end(error); }
        r = await state.run(name, raw);
        try { r = call.value(r); } catch (error) { throw state.end(error); }
      } finally { call.done(); }
      return converted(r);
    });
  }
  return { now, later };
}

const wordAt = (at, address) => { const b = at(address, 8); return new DataView(b.buffer, b.byteOffset, 8).getBigInt64(0, true); };

// ----- The end -----

// How the native program ends for the same reason: its status, and what it writes to its standard error. An error
// that is none of the program is thrown.
function nativeEnd(error) {
  error = named(error);
  if (error instanceof VowAbort) {
    const says = error.reason ?? { [OUT_OF_MEMORY]: "out of memory", [STACK_OVERFLOW]: TOO_DEEP }[error.code];
    return [Number(BigInt.asUintN(8, BigInt(error.code))), says ? `${says}\n` : ""];
  }
  if (error?.name === "VowNoThread") return [OUT_OF_MEMORY, "cannot start a thread\n"];
  if (error instanceof WebAssembly.RuntimeError) return [132, `${error.message}\n`];
  throw error;
}

const impatient = (patience) => Object.assign(new Error(`the program did not end within ${patience} milliseconds, and was stopped. This limit is the option `
  + "`patience` of `mount` and `loadVow`; for a page of `vow build --target web`, `export const patience = ..;` in the file of `--script`"), { name: "VowPatience" });

/**
 * Counts how long the program computes, from the outermost call into it on. `within(f)` is `f`, which goes into the program, and `outside(f)` one of
 * the host's functions that the program calls. Of each call of those, `SHORT` milliseconds count at most: one may wait for the user, and a loop
 * that calls them has to end as well. `tick` is the import `vow.tick`, which a module calls every few milliseconds while it computes: it throws when
 * the program has computed for more than `patience` milliseconds.
 */
const SHORT = 10;
function counting(patience, state) {
  let depth = 0, used = 0, mark = 0, alone = false;
  const leave = () => { const now = performance.now(); used += now - mark; mark = now; };
  const enter = () => { const now = performance.now(); used += Math.min(SHORT, now - mark); mark = now; };
  const begin = () => { used = 0; mark = performance.now(); };
  // Who calls `app.instance.exports` does not say when that begins: then all counts until the event loop runs.
  const beginAlone = () => {
    if (depth !== 0 || alone) return;
    alone = true;
    begin();
    setTimeout(() => { alone = false; });
  };
  const tick = () => {
    if (state.over) throw state.over.error;
    if (patience === undefined) return;
    beginAlone();
    if (used + performance.now() - mark > patience) throw impatient(patience);
  };
  // A function of the page can end the program while a call of it is under way: with another call, or with `app.stop()`. Then this one ends,
  // too, before it computes on what the other one left, whether the page has caught the error or not.
  // After `main` has returned what it left is whole, and a page may still go to `app.instance.exports` itself: `before` is the end that such a
  // call began with. An error that a function of the page throws ends the call by itself, and stays the one that is told.
  const goesOn = (before) => {
    const { over } = state;
    if (over && !(over.returned && over === before)) throw over.error;
  };
  if (patience === undefined) {
    const whole = (f) => (...args) => { const before = state.over, result = f(...args); goesOn(before); return result; };
    return { tick, within: whole, outside: whole };
  }
  return {
    tick,
    within: (f) => (...args) => {
      if (depth++ === 0) begin(); else enter();
      const before = state.over;
      let result;
      try { result = f(...args); } finally { leave(); depth--; }
      goesOn(before);
      return result;
    },
    outside: (f) => (...args) => {
      beginAlone();
      leave();
      const before = state.over;
      let result;
      try { result = f(...args); } finally { enter(); }
      goesOn(before);
      // A loop that spends its time in here comes to `tick` seldom.
      if (used > patience) throw impatient(patience);
      return result;
    },
  };
}

// The most that Linux reads or writes at once. Node takes no length of 2 GiB and more, and a program may ask for them.
const MOST = 0x7ffff000;

// Writes all of `bytes` to a stream of the process. A pipe that does not block may take only a part, or nothing for now.
function writeAll(stream, bytes) {
  const { writeSync } = process.getBuiltinModule("node:fs");
  for (let at = 0; at < bytes.length;) {
    try { at += writeSync(stream, bytes, at, Math.min(bytes.length - at, MOST)); } catch (error) {
      if (error.code !== "EAGAIN") throw error;
      Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 5);
    }
  }
}

// ----- The secret -----

// The secret of an instance (`vow.secret0` to `vow.secret4`, `i64` globals that never change): random numbers for
// its hash maps, so that nobody who does not know them can choose keys that collide. Each instance draws its own,
// from the source of random numbers for keys. `names` are those that the module imports.
export function secrets(names = Array.from({ length: SECRETS }, (_, k) => `secret${k}`)) {
  const words = crypto.getRandomValues(new BigInt64Array(names.length));
  return Object.fromEntries(names.map((name, k) => [name, words[k]]));
}

// ----- The outside world -----

// Linux error numbers by name; Node's own numbers differ between systems.
const ERRNO = {
  EPERM: 1, ENOENT: 2, EINTR: 4, EIO: 5, EBADF: 9, EAGAIN: 11, ENOMEM: 12, EACCES: 13, EBUSY: 16, EEXIST: 17, EXDEV: 18,
  ENOTDIR: 20, EISDIR: 21, EINVAL: 22, ENFILE: 23, EMFILE: 24, ETXTBSY: 26, EFBIG: 27, ENOSPC: 28, ESPIPE: 29, EROFS: 30,
  EMLINK: 31, EPIPE: 32, EDOM: 33, ERANGE: 34, ENAMETOOLONG: 36, ENOSYS: 38, ENOTEMPTY: 39, ELOOP: 40, EPROTO: 71, ENOTSOCK: 88,
  EDESTADDRREQ: 89, EMSGSIZE: 90, ENOPROTOOPT: 92, EPROTONOSUPPORT: 93, EOPNOTSUPP: 95, EAFNOSUPPORT: 97, EADDRINUSE: 98,
  EADDRNOTAVAIL: 99, ENETDOWN: 100, ENETUNREACH: 101, ECONNABORTED: 103, ECONNRESET: 104, ENOBUFS: 105, EISCONN: 106,
  ENOTCONN: 107, ETIMEDOUT: 110, ECONNREFUSED: 111, EHOSTDOWN: 112, EHOSTUNREACH: 113, EALREADY: 114, EINPROGRESS: 115,
};
const oserr = (name) => Object.assign(new Error(name), { code: name });

/**
 * Implements the import `vow.sys` (the table is `crates/ir/src/sys.rs`): a function that takes the Linux
 * number of an operation and six operands, all BigInt, and returns its result or minus an error number.
 *   memory: (end) => ArrayBuffer   the program's memory; an operand that is an address is an index into it, from
 *   base                           this one on, and `end` is the first one that is not needed
 *   output: (stream, bytes) => {}  what is written to stream 1 or 2; it may throw an Error with a `code`
 *   stdin, args, env               as for `loadVow`
 *   nap: (ms) => {}                sleeps; `false` when this thread is to do nothing more
 *   sockets                        of vow-net.js: then operations can wait, and those are promises. See `asked` below
 *   origin                         where the monotonic clock starts in a browser, so that all threads have the same
 */
export function systemCalls({ memory, base = 0, output, stdin, args = [], env, origin = performance.timeOrigin, nap = (ms) => Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, ms), sockets }) {
  const node = typeof process === "object" ? process.getBuiltinModule?.("node:fs") : undefined;
  const utf8 = new TextEncoder();
  const bytesOf = (v) => (typeof v === "string" ? utf8.encode(v) : v);
  const lines = (list) => bytesOf(list.map((s) => `${s}\0`).join(""));
  const environment = env ?? (node ? process.env : {});
  // Linux shows these to a program about itself; here they are about the module.
  const own = new Map([
    ["/proc/self/cmdline", () => lines(["vow-program", ...args])],
    ["/proc/self/environ", () => lines(Object.entries(environment).map(([k, v]) => `${k}=${v}`))],
  ]);
  const bytesFile = (bytes) => ({ kind: "bytes", bytes, at: 0, users: 1 });
  const input = stdin !== undefined ? bytesFile(bytesOf(stdin)) : { kind: "stdin", users: 1 };
  // What a handle stands for; two handles may share one. `at` is the position in a file: Node has no
  // `lseek`, so every read and write names it.
  const files = new Map([[0, input], [1, { kind: "stream", stream: 1, users: 1 }], [2, { kind: "stream", stream: 2, users: 1 }]]);

  const at = (addr, len) => new Uint8Array(memory(Number(addr) + Number(len)), base + Number(addr), Number(len)); // RangeError outside it
  const words = (addr, len) => new DataView(memory(Number(addr) + Number(len)), base + Number(addr), Number(len));
  const path = (addr) => {
    const from = at(addr, 1).byteOffset;
    const all = new Uint8Array(memory(Infinity), from);
    const end = all.indexOf(0);
    if (end < 0) throw new RangeError("a path without an end");
    return all.slice(0, end);
  };
  const need = () => node ?? (() => { throw oserr("ENOSYS"); })();
  // A name as Node takes it: bytes, never decoded.
  const named = (addr) => {
    const bytes = path(addr);
    if (bytes.length === 0) throw oserr("ENOENT");
    need();
    return Buffer.from(bytes);
  };
  const file = (h) => files.get(Number(h)) ?? (() => { throw oserr("EBADF"); })();
  const add = (f) => {
    let h = 3;
    while (files.has(h)) h++;
    files.set(h, f);
    return h;
  };
  const wait = (ms) => {
    let on;
    try {
      on = nap(ms);
    } catch {
      throw oserr("ENOSYS"); // the main thread of a page must not wait
    }
    if (on === false) throw oserr("EINTR");
  };

  // Sockets and pipes, which only a thread that can wait for a promise has.
  let waits = false;
  const isNet = (h) => {
    const f = files.get(Number(h));
    if (f?.kind !== "socket" && f?.kind !== "pipe") return false;
    if (!waits) throw oserr("ENOSYS");
    return true;
  };

  const read = (h, to) => {
    const f = file(h);
    switch (f.kind) {
      case "bytes": {
        const part = f.bytes.subarray(f.at, f.at + to.length);
        to.set(part);
        f.at += part.length;
        return part.length;
      }
      case "stdin":
      case "file": {
        const place = f.regular ? f.at : null;
        for (;;) {
          try {
            const n = to.length === 0 ? 0 : need().readSync(f.kind === "stdin" ? 0 : f.fd, to, 0, to.length, place);
            if (f.regular) f.at += n;
            return n;
          } catch (e) {
            if (e.code === "EOF") return 0;
            // Node may have made its standard input non-blocking.
            if (e.code !== "EAGAIN" || f.kind !== "stdin") throw e;
            wait(5);
          }
        }
      }
      case "dir": throw oserr("EISDIR");
      default: throw oserr("EBADF");
    }
  };
  const write = (h, from) => {
    const f = file(h);
    if (f.kind === "stream") {
      if (from.length > 0) output(f.stream, from.slice());
      return from.length;
    }
    if (f.kind !== "file") throw oserr("EBADF");
    if (from.length === 0) return 0;
    const n = need().writeSync(f.fd, from, 0, from.length, f.regular && !f.append ? f.at : null);
    if (f.regular) f.at = f.append ? Number(need().fstatSync(f.fd).size) : f.at + n;
    return n;
  };
  const open = (addr, flags, mode) => {
    const name = path(addr);
    const own_file = own.get(new TextDecoder().decode(name));
    if (own_file && (flags & 3) === 0) return add(bytesFile(own_file()));
    return openPath(named(addr), flags, mode);
  };
  const openPath = (bytes, flags, mode) => {
    const c = need().constants;
    let bits = [c.O_RDONLY, c.O_WRONLY, c.O_RDWR][flags & 3] ?? (() => { throw oserr("EINVAL"); })();
    const known = [[0o100, c.O_CREAT], [0o200, c.O_EXCL], [0o1000, c.O_TRUNC], [0o2000, c.O_APPEND], [0o4000, c.O_NONBLOCK ?? 0], [0o200000, c.O_DIRECTORY ?? 0], [0o400000, c.O_NOFOLLOW ?? 0],
      // O_PATH, for which Node has no name.
      [0o10000000, process.platform === "linux" ? 0o10000000 : 0]];
    for (const [bit, theirs] of known) if (flags & bit) bits |= theirs;
    // Windows has no such flag. A new file (O_CREAT and O_EXCL) is never behind a link: that says EEXIST.
    if (flags & 0o400000 && (flags & 0o300) !== 0o300 && !c.O_NOFOLLOW && need().lstatSync(bytes, { throwIfNoEntry: false })?.isSymbolicLink()) throw oserr("ELOOP");
    let fd;
    // FreeBSD calls a link that is not followed EMLINK.
    try { fd = need().openSync(bytes, bits, mode); } catch (e) { throw e.code === "EMLINK" ? oserr("ELOOP") : e; }
    const s = need().fstatSync(fd);
    if (s.isDirectory()) return add({ kind: "dir", fd, name: need().realpathSync.native(bytes, { encoding: "buffer" }), users: 1 });
    return add({ kind: "file", fd, regular: s.isFile(), reads: (flags & 3) === 0, append: (flags & 0o2000) !== 0, name: bytes, at: 0, users: 1 });
  };
  // On Windows a handle that appends can do nothing else, so `run` gets another one of the same file. `e` is the error without it.
  const otherHandle = (f, e, run) => {
    if (process.platform !== "win32" || !f.append || e.code !== "EPERM") throw e;
    const fs = need();
    const fd = fs.openSync(f.name, fs.constants.O_WRONLY);
    try {
      const [a, b] = [f.fd, fd].map((fd) => fs.fstatSync(fd, { bigint: true }));
      if (a.dev !== b.dev || a.ino !== b.ino) throw e; // the name has another file by now
      run(fd);
    } finally {
      fs.closeSync(fd);
    }
  };
  // The path of an open directory. Node takes only whole paths; on Linux one of them begins at the open directory itself, wherever that is
  // now, and is undefined where there is no `/proc`. Elsewhere it is the path that the directory had when it was opened.
  const placeOf = (f) => {
    if (f.kind !== "dir") throw oserr("ENOTDIR");
    if (process.platform !== "linux") return f.name;
    if (f.place === undefined) {
      const here = Buffer.from(`/proc/self/fd/${f.fd}/.`);
      const [a, b] = [need().statSync(here, { throwIfNoEntry: false }), need().fstatSync(f.fd)];
      if (a && a.ino === b.ino && a.dev === b.dev) f.place = here;
    }
    return f.place;
  };
  // `name` gives the path: a room of no bytes is refused before the path is looked at, as on Linux.
  const readLink = (name, addr, len) => {
    if (len <= 0n) throw oserr("EINVAL");
    const to = need().readlinkSync(name(), { encoding: "buffer" }).subarray(0, Number(len));
    at(addr, len).set(to);
    return to.length;
  };
  const below = (h, addr) => {
    const name = named(addr);
    if (name.length === 0) throw oserr("ENOENT");
    if (name[0] === 47) return name;
    const place = placeOf(file(h));
    // Another process can lead the name that the directory had elsewhere.
    if (place === undefined) throw oserr("EOPNOTSUPP");
    return Buffer.concat([place, Buffer.from("/"), name]);
  };
  const rmdir = (path) => {
    try {
      need().rmdirSync(path);
    } catch (e) {
      // What Node says on Windows of a file, too.
      if (e.code === "ENOENT" && need().lstatSync(path, { throwIfNoEntry: false })) throw oserr("ENOTDIR");
      throw e;
    }
    return 0;
  };
  const close = (h) => {
    const f = file(h);
    files.delete(Number(h));
    if (--f.users > 0) return 0;
    if (f.fd !== undefined) need().closeSync(f.fd);
    else if (f.kind === "socket" || f.kind === "pipe") net.close(f);
    return 0;
  };
  const stat = (addr, s) => {
    at(addr, 144).fill(0);
    const w = words(addr, 144);
    [[0, s.dev], [8, s.ino], [16, s.nlink], [48, s.size], [56, s.blksize], [64, s.blocks]].forEach(([i, v]) => w.setBigInt64(i, v ?? 0n, true));
    [[24, s.mode], [28, s.uid], [32, s.gid]].forEach(([i, v]) => w.setUint32(i, Number(v ?? 0n), true));
    [[72, s.atimeNs], [88, s.mtimeNs], [104, s.ctimeNs]].forEach(([i, v]) => {
      w.setBigInt64(i, (v ?? 0n) / 1000000000n, true);
      w.setBigInt64(i + 8, (v ?? 0n) % 1000000000n, true);
    });
    return 0;
  };
  const entries = (h, addr, len) => {
    const f = file(h);
    if (f.kind !== "dir") throw oserr("ENOTDIR");
    f.entries ??= [".", ".."].map((name) => ({ name: Buffer.from(name), isDirectory: () => true }))
      .concat(need().readdirSync(placeOf(f) ?? f.name, { withFileTypes: true, encoding: "buffer" }));
    const to = at(addr, len);
    let used = 0;
    f.next ??= 0;
    for (; f.next < f.entries.length; f.next++) {
      const e = f.entries[f.next];
      const size = (19 + e.name.length + 8) & ~7;
      if (used + size > to.length) {
        if (used === 0) throw oserr("EINVAL");
        break;
      }
      const w = words(Number(addr) + used, size);
      to.fill(0, used, used + size);
      w.setBigInt64(0, 1n, true);
      w.setBigInt64(8, BigInt(f.next + 1), true);
      w.setUint16(16, size, true);
      to[used + 18] = e.isDirectory() ? 4 : e.isFile() ? 8 : e.isSymbolicLink() ? 10 : 0;
      to.set(e.name, used + 19);
      used += size;
    }
    return used;
  };
  const clock = (which, addr) => {
    const w = words(addr, 16);
    let ns;
    if (which === 0n) ns = BigInt(Math.floor((performance.timeOrigin + performance.now()) * 1000)) * 1000n;
    else if (which === 1n) ns = monotonic();
    else throw oserr("EINVAL");
    w.setBigInt64(0, ns / 1000000000n, true);
    w.setBigInt64(8, ns % 1000000000n, true);
    return 0;
  };
  const monotonic = () => (node ? process.hrtime.bigint() : BigInt(Math.floor((performance.timeOrigin - origin + performance.now()) * 1000)) * 1000n);
  const sleep = (which, flags, addr) => {
    const w = words(addr, 16);
    const [s, ns] = [w.getBigInt64(0, true), w.getBigInt64(8, true)];
    if (which !== 1n || flags !== 1n || s < 0n || ns < 0n || ns >= 1000000000n) throw oserr("EINVAL");
    for (;;) {
      const left = s * 1000000000n + ns - monotonic();
      if (left <= 0n) return 0;
      wait(Math.min(Number(left) / 1e6, 1e9));
    }
  };

  const some = (len) => (len > MOST ? BigInt(MOST) : len);
  const operations = {
    0: (h, addr, len) => (isNet(h) ? net.read(file(h), addr, len) : read(h, at(addr, some(len)))),
    1: (h, addr, len) => (isNet(h) ? net.write(file(h), addr, len) : write(h, at(addr, some(len)))),
    2: (addr, flags, mode) => open(addr, Number(flags), Number(mode)),
    3: close,
    4: (p, addr) => stat(addr, need().statSync(named(p), { bigint: true })),
    5: (h, addr) => {
      const f = file(h);
      if (f.kind === "file" || f.kind === "dir") return stat(addr, need().fstatSync(f.fd, { bigint: true }));
      // The input of Node is what it is: a file, a pipe or a terminal.
      if (f.kind === "stdin" && node) return stat(addr, node.fstatSync(0, { bigint: true }));
      // Other streams look like pipes, and what is shown at /proc like an empty file, as on Linux.
      return stat(addr, { mode: f.kind === "bytes" && f !== input ? 0o100444n : f.kind === "socket" ? 0o140777n : 0o010600n });
    },
    6: (p, addr) => stat(addr, need().lstatSync(named(p), { bigint: true })),
    8: (h, offset, whence) => {
      const f = file(h);
      if (f === input || !(f.kind === "bytes" || f.regular)) throw oserr("ESPIPE");
      const end = f.kind === "bytes" ? f.bytes.length : Number(need().fstatSync(f.fd).size);
      const base = [0, f.at, end][Number(whence)];
      const to = base === undefined ? -1n : BigInt(base) + offset;
      // No file is larger than a number can count, and no system lets a file have such a place.
      if (to < 0n || to > BigInt(Number.MAX_SAFE_INTEGER)) throw oserr("EINVAL");
      return (f.at = Number(to));
    },
    72: (h, command) => {
      // Node has no locks on files.
      if (command === 36n || command === 37n) throw oserr("ENOSYS");
      if (command !== 1030n) throw oserr("EINVAL");
      const f = file(h);
      f.users++;
      return add(f);
    },
    74: (h) => {
      const f = file(h);
      if (f.fd === undefined) throw oserr("EINVAL");
      need().fsyncSync(f.fd);
      return 0;
    },
    77: (h, size) => {
      const f = file(h);
      if (f.fd === undefined || !f.regular || f.reads || size < 0n) throw oserr("EINVAL");
      const resize = (fd) => need().ftruncateSync(fd, Number(size));
      try {
        resize(f.fd);
      } catch (e) {
        otherHandle(f, e, resize);
      }
      return 0;
    },
    91: (h, mode) => {
      const f = file(h);
      if (f.fd === undefined) throw oserr("EINVAL");
      need().fchmodSync(f.fd, Number(mode));
      return 0;
    },
    93: (h, uid, gid) => {
      const f = file(h);
      if (f.fd === undefined) throw oserr("EINVAL");
      need().fchownSync(f.fd, Number(BigInt.asUintN(32, uid)), Number(BigInt.asUintN(32, gid)));
      return 0;
    },
    79: (addr, len) => {
      need();
      const name = Buffer.from(`${process.cwd()}\0`);
      if (name.length > Number(len)) throw oserr("ERANGE");
      at(addr, len).set(name);
      return name.length;
    },
    82: (from, to) => (need().renameSync(named(from), named(to)), 0),
    83: (p, mode) => (need().mkdirSync(named(p), { mode: Number(mode) }), 0),
    84: (p) => rmdir(named(p)),
    87: (p) => (need().unlinkSync(named(p)), 0),
    257: (h, p, flags, mode) => openPath(below(h, p), Number(flags), Number(mode)),
    258: (h, p, mode) => (need().mkdirSync(below(h, p), { mode: Number(mode) }), 0),
    262: (h, p, addr) => stat(addr, need().lstatSync(below(h, p), { bigint: true })),
    263: (h, p, flags) => flags === 512n ? rmdir(below(h, p)) : (need().unlinkSync(below(h, p)), 0),
    267: (h, p, addr, len) => readLink(() => below(h, p), addr, len),
    316: (h, from, onto, to, flags) => {
      const [a, b] = [below(h, from), below(onto, to)];
      // Node has no rename that replaces nothing: a second name, which cannot be one that is taken, and then the first goes. A directory cannot have
      // two: the error is EPERM.
      if (flags !== 1n) need().renameSync(a, b);
      else {
        need().linkSync(a, b);
        // The first one goes if it is still this file, and not one that another process put there in the meantime.
        const [x, y] = [a, b].map((p) => need().lstatSync(p, { bigint: true, throwIfNoEntry: false }));
        if (x && y && x.ino === y.ino && x.dev === y.dev) try { need().unlinkSync(a); } catch (e) { if (e.code !== "ENOENT") throw e; }
      }
      return 0;
    },
    89: (p, addr, len) => readLink(() => named(p), addr, len),
    217: (h, addr, len) => entries(h, addr, len),
    228: clock,
    230: sleep,
    318: (addr, len) => {
      const to = at(addr, len);
      // Into an array of its own: there are none for memory that threads share.
      for (let i = 0; i < to.length; i += 65536) to.set(crypto.getRandomValues(new Uint8Array(Math.min(65536, to.length - i))), i);
      return to.length;
    },
  };
  const net = sockets?.({ file, add, at, words, oserr });
  const refused = (e) => {
    // An address outside the memory (a RangeError without a code) is a broken module, not an error
    // of the outside world.
    if (typeof e?.code !== "string") throw e;
    return BigInt(-(ERRNO[e.code] ?? (e.code.startsWith("ERR_") ? 22 : 5))); // ERR_: refused by Node
  };
  const call = (number, ...operands) => {
    const run = operations[number];
    if (!run) return -38n;
    try {
      return BigInt(run(...operands));
    } catch (e) {
      return refused(e);
    }
  };
  // For threads. The result of an operation, or a promise of it if that takes a while.
  call.asked = (number, ...operands) => {
    const run = operations[number] ?? net?.operations[number];
    if (!run) return -38n;
    waits = net !== undefined;
    try {
      const result = run(...operands);
      return result instanceof Promise ? result.then(BigInt, refused) : BigInt(result);
    } catch (e) {
      return refused(e);
    } finally {
      waits = false;
    }
  };
  call.over = () => net?.over();
  // What reading from the handle `h` or writing to it may wait for: a terminal, a pipe. The thread that
  // asks does that itself, with the function that the second one makes there.
  call.waits = (h) => {
    const f = files.get(Number(h));
    return f?.kind === "stdin" || (f?.kind === "file" && !f.regular) ? { kind: f.kind, fd: f.fd } : null;
  };
  call.on = (f, number, addr, len) => {
    const h = add({ ...f, users: 1 });
    try { return call(number, BigInt(h), addr, len); } finally { files.delete(h); }
  };
  return call;
}

// ----- Threads -----

// A module with threads is run by another file, which most programs do not need. The one with sockets is for Node, Bun and Deno.
const threads = async () => ({
  ...await import("./vow-threads.js"),
  ...(typeof process === "object" && process.getBuiltinModule ? await import("./vow-net.js") : {}),
});

export async function loadVow(source, options = {}) {
  const { imports = {}, exports: exportSigs = {}, stdout, output, stdin, args, env: environment, processors, ended, usually } = options;
  let bytes = await source;
  if (typeof Response !== "undefined" && bytes instanceof Response) {
    if (!bytes.ok) fail(`could not fetch the module: HTTP ${bytes.status}`);
    bytes = await bytes.arrayBuffer();
  }
  const module = bytes instanceof WebAssembly.Module ? bytes : await WebAssembly.compile(bytes);
  const [shares] = WebAssembly.Module.customSections(module, "vow.threads");

  // Link check: the module's imports and the declared ones must be the same set.
  const wanted = new Map(), asked = new Set(); // of the program, and of vow
  const secret = [];
  for (const imp of WebAssembly.Module.imports(module)) {
    const key = `${imp.module}.${imp.name}`;
    if (imp.module === "vow" && imp.kind === "global" && SECRET.test(imp.name)) {
      secret.push(imp.name);
      continue;
    }
    if (shares && ((imp.module === "vow" && FOR_THREADS.has(imp.name)) || key === "wasi.thread-spawn")) continue;
    if (imp.kind !== "function") fail(`import ${key} is a ${imp.kind}, not a function`);
    if (imp.module === "vow") {
      if (!BUILTIN.has(imp.name)) fail(`the module imports vow.${imp.name}, which this loader does not provide`);
      asked.add(imp.name);
    } else wanted.set(JSON.stringify([imp.module, imp.name]), { module: imp.module, name: imp.name });
  }
  const linked = link(wanted, imports);
  // `usually` is the limit of `mount` when nobody gave one: a module that cannot be ended runs without it.
  const stoppable = asked.has("tick"), patience = options.patience ?? (stoppable ? usually : undefined);
  if (!stoppable && patience !== undefined && patience !== Infinity) {
    fail("`patience` is a limit that this module cannot keep, because it was built without `--stoppable`: build it with `vow build --stoppable`, or leave `patience` out");
  }

  // What ended the program, if anything did; and with threads, those who run it.
  const state = { over: null, end: (error) => { error = named(error); state.over ??= { error }; return error; }, run: async (name, raw) => {
    try { return state.within(instance.exports[name])(...raw); } catch (error) { throw state.end(error); }
  } };
  const { tick, within, outside } = counting(patience, state);
  state.within = within;
  let instance, team = null, sockets;
  const at = (addr, len) => {
    if (team) return team.at(addr, len);
    const mem = instance.exports.memory;
    if (!mem) fail("the program has no memory");
    return new Uint8Array(mem.buffer, addr, len);
  };
  const decoder = new TextDecoder("utf-8", { ignoreBOM: true }); // a text keeps all of its bytes
  const text = (data) => decoder.decode(team ? data.slice() : data); // browsers refuse memory that is shared

  // What the program writes to stream 1 is text for `stdout`, unless `output` takes the bytes. Without both it goes to the standard output
  // of the process as it is, as stream 2 does to its standard error, or as text to the console.
  const has = typeof process === "object" && process.getBuiltinModule;
  const say = stdout ?? (has ? null : (text) => console.log(text.replace(/\n$/, "")));
  const parts = [null, say, has ? null : (text) => console.error(text)].map((to) => to && { to, decoder: new TextDecoder("utf-8", { ignoreBOM: true }) });
  const put = output ?? ((stream, data) => {
    const text = parts[stream];
    if (text) text.to(text.decoder.decode(data, { stream: true })); else writeAll(stream, data);
  });
  // A character that the program has begun and not ended is shown when it has ended.
  const flush = () => {
    if (output) return;
    for (const text of parts) {
      const rest = text?.decoder.decode();
      if (rest) text.to(rest);
    }
  };

  if (shares) {
    const { gather, sockets: some } = await threads();
    sockets = some;
    team = gather({ module, layout: JSON.parse(new TextDecoder().decode(shares)), put, processors, state, ended, patience, impatient, VowAbort, named });
  }
  const written = (f) => (team ? team.write(f) : f());
  const secretWords = secret.length > 0 ? secrets(secret) : {};
  const system = systemCalls({
    memory: (end) => (team ? team.buffer(end) : at(0, 0).buffer), base: team?.base, sockets, args, env: environment, stdin,
    output: (stream, data) => written(() => put(stream, data)),
  });

  // No prototypes: a module or name such as "constructor" or "__proto__" is an ordinary key.
  const env = Object.assign(Object.create(null), {
    vow: {
      print_i64: outside((v) => written(() => put(1, new TextEncoder().encode(`${v}\n`)))),
      print_bytes: outside((addr, len) => written(() => put(1, at(addr >>> 0, len >>> 0).slice()))),
      abort: (given) => {
        const { code, message } = aborted(isI64(given), at);
        throw new VowAbort(code, { reason: message });
      },
      sys: outside(system),
      tick,
      ...secretWords,
      ...team?.imports,
    },
  });
  if (team) env.wasi = { "thread-spawn": team.spawn };
  const functions = [];
  for (const { module: from, name, sig } of linked.values()) {
    const result = checkSig(`import "${from}.${name}"`, sig, false);
    const f = (...raw) => {
      const args = [];
      let i = 0;
      for (const t of sig.params) {
        if (TEXT.has(t)) {
          const bytes = at(Number(raw[i]), Number(raw[i + 1]));
          args.push(t === "str" ? text(bytes) : t === "bytes" || team ? bytes.slice() : bytes);
          i += 2;
        }
        else args.push(fromWasm[t](raw[i++]));
      }
      return toWasm[result](host(sig.fn, args));
    };
    (env[from] ??= Object.create(null))[name] = outside(f);
    functions.push({ module: from, name, f });
  }

  instance = await WebAssembly.instantiate(module, env);
  const memory = instance.exports.memory ?? null;
  team?.ready({ functions, system, secrets: secretWords });

  const { now, later } = wrapExports({ instance, at, text, ours: described(module), wanted: exportSigs, state });

  // A call that `app.stop()` ends fails for the one who awaits it. If nobody does, that is no error that nobody has seen: the page asked for it.
  const watched = (call) => (...args) => {
    const result = new Promise((resolve, reject) => {
      call(...args).then(resolve, (error) => {
        if (state.stopped && error === state.over.error) result.catch(() => {});
        reject(error);
      });
    });
    return result;
  };

  return {
    instance,
    memory,
    threads: team !== null,
    uses: (from, name) => wanted.has(JSON.stringify([from, name])),
    exports: now,
    call: watched(async (name, ...args) => {
      const f = later.get(name);
      if (!f) fail(`the program has no export "${name}"`);
      return f(...args);
    }),
    main: watched(async () => {
      if (state.over) throw new Error("main: the program has stopped and cannot be called again", { cause: state.over.error });
      if (team?.runs()) throw new Error("main: it runs already, and a program has only one");
      try {
        const result = await (team ? team.main() : state.run("main", []));
        state.over ??= { error: new Error("`main` has returned"), returned: true };
        return Number(BigInt.asUintN(8, result));
      } catch (error) {
        const [status, says] = nativeEnd(error);
        if (says) put(2, new TextEncoder().encode(says));
        return status;
      } finally {
        flush();
      }
    }),
    async stop() {
      state.stopped ||= !state.over;
      if (team) await team.stop(); else state.over ??= { error: new Error("the program was stopped") };
      flush();
    },
    live() {
      if (!memory) return { blocks: 0, bytes: 0 }; // no memory: nothing was ever allocated
      return { blocks: fromWasm.i64(wordAt(at, 16)), bytes: fromWasm.i64(wordAt(at, 24)) };
    },
  };
}
