/**
 * vow.js: loads a WebAssembly module built by `vow build --target wasm`, in a browser
 * or in Node 22. No dependencies.
 *
 *   import { loadVow } from "./vow.js";
 *   const app = await loadVow(fetch("prog.wasm"), {          // bytes, ArrayBuffer, Response or Promise of one
 *     stdout: (text) => {},                                    // io.print_str / io.print_i64 output (optional)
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
const BUILTIN = new Set(["print_i64", "print_bytes", "abort"]);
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

export async function loadVow(source, options = {}) {
  const { imports = {}, exports: exportSigs = {}, stdout = () => {} } = options;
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

  // No prototypes: a module or name such as "constructor" or "__proto__" is an ordinary key.
  const env = Object.assign(Object.create(null), {
    vow: {
      print_i64: (v) => stdout(`${v}\n`),
      print_bytes: (addr, len) => stdout(streaming.decode(new Uint8Array(view(), addr >>> 0, len >>> 0), { stream: true })),
      abort: (code) => { throw new VowAbort(fromWasm.i64(code)); },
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
