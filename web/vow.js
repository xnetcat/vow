/**
 * vow.js: loads a WebAssembly module built by `vow build --target wasm`, in a browser
 * or in Node 22. No dependencies.
 *
 *   import { loadVow } from "./vow.js";
 *   const app = await loadVow(fetch("prog.wasm"), {          // bytes, ArrayBuffer, Response or Promise of one
 *     stdout: (text) => {},                                    // io.print_str / io.print_i64 output (optional)
 *     output: (stream, bytes) => {},                           // or: every byte written to stream 1 or 2, as it is
 *     stdin: "text",                                           // the standard input: a string or Uint8Array
 *     args: ["a", "b"], env: { NAME: "value" },                // what std/env.vow finds
 *     imports: {                                               // every import of the program, see below
 *       "page.row": { params: ["i64", "str"], result: "unit", fn: (step, text) => {} },
 *     },
 *     exports: {                                               // the `export`s you want to call
 *       render: { params: ["i64", "i64"], result: "i64" },
 *     },
 *   });
 *   app.exports.render(110, 64);   // wrapped export
 *   app.live();                    // { blocks, bytes } still allocated; both 0 when nothing leaked
 *   app.memory;                    // the exported WebAssembly.Memory, or null if the program has none
 *
 * The outside world (std/io.vow and the modules on it) is the import `vow.sys`, which this file
 * implements (`systemCalls` below). In Node: files and directories through `node:fs`, the standard
 * streams, clocks, waiting and random bytes; without `stdin` and `env` the process's own are used, and
 * without `output` its standard error. In a browser: the streams given here, arguments, environment, clocks and random bytes; waiting
 * only in a worker. Everything else, and every socket in both, is the error ENOSYS (38, "not supported
 * here"), which the program sees as a value.
 *
 * Imports: `extern proc f(..) -> R = "module" "name";` is the import (module, name). Declare each one
 * either way; externs that share a module and name are one import.
 *   "module.name": { params, result, fn }        the two strings joined by a dot. Either string may itself
 *                                                contain dots, as long as only one import of the program
 *                                                joins to that key.
 *   "module": { "name": { params, result, fn } } nested: exact for any two strings. Needed when two imports
 *                                                join to the same key, such as ("a.b", "c") and ("a", "b.c").
 *
 * Types (the strings in `params` and `result`):
 *   "i64"  a JS number. A value outside +-(2**53 - 1) throws RangeError instead of rounding. Numbers
 *          and BigInts are both accepted as arguments you pass in; you always get a number back.
 *   "big"  an i64 as a BigInt, always, with no range limit.
 *   "f64"  an f64: a JS number, every one of them. A BigInt is refused.
 *   "bool" true or false. Wasm sees 1 or 0; any non-zero value from the program counts as true.
 *   "str"  imports only, as a parameter: a `ref Str`, which the program passes as an address and a
 *          byte count, arrives as one JS string (UTF-8 decoded, copied, so it is yours to keep).
 *   "unit" result only: nothing.
 * An import's `fn` must be a function. Exports take only "i64", "big", "f64" and "bool" parameters.
 * An f64 of the program must be declared "f64" and nothing else may be: a value of the wrong kind
 * throws a TypeError.
 *
 * Loading fails with a LinkError-style Error, before the program runs, when: the module imports
 * something you did not declare; you declare an import it does not have, or one twice; a dotted key
 * fits two imports; a declared export is missing or takes a different number of parameters; a type
 * name is unknown. The program's
 * `abort(code)` throws a VowAbort (an Error with `.code`, a number). After an abort or any exception
 * thrown from inside an import, the instance has stopped midway and may have leaked memory: discard it.
 */

const MAX = BigInt(Number.MAX_SAFE_INTEGER);
const BUILTIN = new Set(["print_i64", "print_bytes", "abort", "sys"]);
const TYPES = new Set(["i64", "big", "bool", "str", "unit", "f64"]);

export class VowAbort extends Error {
  constructor(code) {
    super(`vow program aborted with code ${code}`);
    this.name = "VowAbort";
    this.code = code;
  }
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
  if (result === "str") fail(`${where}: "str" is only allowed as a parameter of an import`);
  if (isExport && sig.params.includes("str")) fail(`${where}: an export cannot take "str"`);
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
      for (const [name, sig] of Object.entries(value)) bind({ module: key, name }, sig, `${key}.${name}`);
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

// ----- The outside world -----

// Linux error numbers by name; Node's own numbers differ between systems.
const ERRNO = {
  EPERM: 1, ENOENT: 2, EINTR: 4, EIO: 5, EBADF: 9, EAGAIN: 11, ENOMEM: 12, EACCES: 13, EBUSY: 16, EEXIST: 17, EXDEV: 18,
  ENOTDIR: 20, EISDIR: 21, EINVAL: 22, ENFILE: 23, EMFILE: 24, ETXTBSY: 26, EFBIG: 27, ENOSPC: 28, ESPIPE: 29, EROFS: 30,
  EMLINK: 31, EPIPE: 32, ENAMETOOLONG: 36, ENOSYS: 38, ENOTEMPTY: 39, ELOOP: 40,
};
const oserr = (name) => Object.assign(new Error(name), { code: name });

/**
 * Implements the import `vow.sys` (the table is `crates/ir/src/sys.rs`): a function that takes the Linux
 * number of an operation and six operands, all BigInt, and returns its result or minus an error number.
 *   memory: () => ArrayBuffer      the program's memory; an operand that is an address is an index into it
 *   output: (stream, bytes) => {}  what is written to stream 1 or 2; it may throw an Error with a `code`
 *   stdin, args, env               as for `loadVow`
 */
export function systemCalls({ memory, output, stdin, args = [], env }) {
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

  const at = (addr, len) => new Uint8Array(memory(), Number(addr), Number(len)); // RangeError outside it
  const words = (addr, len) => new DataView(memory(), Number(addr), Number(len));
  const path = (addr) => {
    const from = at(addr, 1).byteOffset;
    const all = new Uint8Array(memory(), from);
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
    try {
      Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, ms);
    } catch {
      throw oserr("ENOSYS"); // the main thread of a page must not wait
    }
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
    const bytes = named(addr);
    const c = need().constants;
    let bits = [c.O_RDONLY, c.O_WRONLY, c.O_RDWR][flags & 3] ?? (() => { throw oserr("EINVAL"); })();
    const known = [[0o100, c.O_CREAT], [0o200, c.O_EXCL], [0o1000, c.O_TRUNC], [0o2000, c.O_APPEND], [0o200000, c.O_DIRECTORY ?? 0]];
    for (const [bit, theirs] of known) if (flags & bit) bits |= theirs;
    const fd = need().openSync(bytes, bits, mode);
    const s = need().fstatSync(fd);
    if (s.isDirectory()) return add({ kind: "dir", fd, name: need().realpathSync.native(bytes, { encoding: "buffer" }), users: 1 });
    return add({ kind: "file", fd, regular: s.isFile(), append: (flags & 0o2000) !== 0, at: 0, users: 1 });
  };
  const close = (h) => {
    const f = file(h);
    files.delete(Number(h));
    if (--f.users === 0 && f.fd !== undefined) need().closeSync(f.fd);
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
      .concat(need().readdirSync(f.name, { withFileTypes: true, encoding: "buffer" }));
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
  const monotonic = () => (node ? process.hrtime.bigint() : BigInt(Math.floor(performance.now() * 1000)) * 1000n);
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

  const operations = {
    0: (h, addr, len) => read(h, at(addr, len)),
    1: (h, addr, len) => write(h, at(addr, len)),
    2: (addr, flags, mode) => open(addr, Number(flags), Number(mode)),
    3: close,
    4: (p, addr) => stat(addr, need().statSync(named(p), { bigint: true })),
    5: (h, addr) => {
      const f = file(h);
      if (f.kind === "file" || f.kind === "dir") return stat(addr, need().fstatSync(f.fd, { bigint: true }));
      // Streams look like pipes, and what is shown at /proc like an empty file, as on Linux.
      return stat(addr, { mode: f.kind === "bytes" && f !== input ? 0o100444n : 0o010600n });
    },
    6: (p, addr) => stat(addr, need().lstatSync(named(p), { bigint: true })),
    8: (h, offset, whence) => {
      const f = file(h);
      if (f === input || !(f.kind === "bytes" || f.regular)) throw oserr("ESPIPE");
      const end = f.kind === "bytes" ? f.bytes.length : Number(need().fstatSync(f.fd).size);
      const base = [0, f.at, end][Number(whence)];
      const to = base === undefined ? -1 : base + Number(offset);
      if (to < 0) throw oserr("EINVAL");
      return (f.at = to);
    },
    72: (h, command) => {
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
    82: (from, to) => (need().renameSync(named(from), named(to)), 0),
    83: (p, mode) => (need().mkdirSync(named(p), { mode: Number(mode) }), 0),
    84: (p) => (need().rmdirSync(named(p)), 0),
    87: (p) => (need().unlinkSync(named(p)), 0),
    217: (h, addr, len) => entries(h, addr, len),
    228: clock,
    230: sleep,
    318: (addr, len) => {
      const to = at(addr, len);
      for (let i = 0; i < to.length; i += 65536) crypto.getRandomValues(to.subarray(i, i + 65536));
      return to.length;
    },
  };
  return (number, ...operands) => {
    const run = operations[number];
    if (!run) return -38n;
    try {
      return BigInt(run(...operands));
    } catch (e) {
      // An address outside the memory (a RangeError without a code) is a broken module, not an error
      // of the outside world.
      if (typeof e?.code !== "string") throw e;
      return BigInt(-(ERRNO[e.code] ?? (e.code.startsWith("ERR_") ? 22 : 5))); // ERR_: refused by Node
    }
  };
}

export async function loadVow(source, options = {}) {
  const { imports = {}, exports: exportSigs = {}, stdout = () => {}, output, stdin, args, env: environment } = options;
  let bytes = await source;
  if (typeof Response !== "undefined" && bytes instanceof Response) {
    if (!bytes.ok) fail(`could not fetch the module: HTTP ${bytes.status}`);
    bytes = await bytes.arrayBuffer();
  }
  const module = await WebAssembly.compile(bytes);

  // Link check: the module's imports and the declared ones must be the same set.
  const wanted = new Map();
  for (const imp of WebAssembly.Module.imports(module)) {
    const key = `${imp.module}.${imp.name}`;
    if (imp.kind !== "function") fail(`import ${key} is a ${imp.kind}, not a function`);
    if (imp.module === "vow") {
      if (!BUILTIN.has(imp.name)) fail(`the module imports vow.${imp.name}, which this loader does not provide`);
    } else wanted.set(JSON.stringify([imp.module, imp.name]), { module: imp.module, name: imp.name });
  }
  const linked = link(wanted, imports);

  let instance;
  const view = () => {
    const mem = instance.exports.memory;
    if (!mem) fail("the program has no memory");
    return mem.buffer;
  };
  const decoder = new TextDecoder("utf-8");
  const streaming = new TextDecoder("utf-8");
  const read = (addr, len) => decoder.decode(new Uint8Array(view(), Number(addr), Number(len)));

  // What the program writes to stream 1 is text for `stdout`, unless `output` takes the bytes; to
  // stream 2, the process's standard error or the console.
  const errors = new TextDecoder("utf-8");
  const put = output ?? ((stream, data) => {
    if (stream === 1) stdout(streaming.decode(data, { stream: true }));
    else if (typeof process === "object" && process.getBuiltinModule) process.getBuiltinModule("node:fs").writeSync(2, data);
    else console.error(errors.decode(data, { stream: true }));
  });

  // No prototypes: a module or name such as "constructor" or "__proto__" is an ordinary key.
  const env = Object.assign(Object.create(null), {
    vow: {
      print_i64: (v) => (output ? output(1, new TextEncoder().encode(`${v}\n`)) : stdout(`${v}\n`)),
      print_bytes: (addr, len) => put(1, new Uint8Array(view(), addr >>> 0, len >>> 0).slice()),
      abort: (code) => { throw new VowAbort(fromWasm.i64(code)); },
      sys: systemCalls({ memory: view, output: put, stdin, args, env: environment }),
    },
  });
  for (const { module: from, name, sig } of linked.values()) {
    const result = checkSig(`import "${from}.${name}"`, sig, false);
    (env[from] ??= Object.create(null))[name] = (...raw) => {
      const args = [];
      let at = 0;
      for (const t of sig.params) {
        if (t === "str") { args.push(read(raw[at], raw[at + 1])); at += 2; }
        else args.push(fromWasm[t](raw[at++]));
      }
      return toWasm[result](sig.fn(...args));
    };
  }

  instance = await WebAssembly.instantiate(module, env);
  const memory = instance.exports.memory ?? null;

  const wrapped = {};
  for (const [name, sig] of Object.entries(exportSigs)) {
    const result = checkSig(`export "${name}"`, sig, true);
    const f = instance.exports[name];
    if (typeof f !== "function" || name === "memory") fail(`the module has no exported function "${name}"`);
    if (f.length !== sig.params.length) fail(`export "${name}" takes ${f.length} parameters, declared ${sig.params.length}`);
    wrapped[name] = (...args) => {
      if (args.length !== sig.params.length) throw new TypeError(`${name} takes ${sig.params.length} arguments, got ${args.length}`);
      return fromWasm[result](f(...args.map((a, i) => toWasm[sig.params[i]](a))));
    };
  }

  return {
    instance,
    memory,
    exports: wrapped,
    live() {
      if (!memory) return { blocks: 0, bytes: 0 }; // no memory: nothing was ever allocated
      const m = new DataView(memory.buffer);
      return { blocks: fromWasm.i64(m.getBigInt64(16, true)), bytes: fromWasm.i64(m.getBigInt64(24, true)) };
    },
  };
}
