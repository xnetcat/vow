// The part of a host of components that a test needs, for the module inside of one.
import { readFileSync } from "node:fs";

const say = (...values) => console.log(values.join(" "));

async function host(imports = {}) {
  const module = new WebAssembly.Module(readFileSync("module.wasm"));
  // The handles of the program, whose numbers begin at 1.
  const table = [undefined];
  const value = (handle) => {
    if (table[handle] === undefined) throw new Error(`no handle ${handle}`);
    return table[handle];
  };
  const resource = {
    "resource-new": (rep) => table.push(rep) - 1,
    "resource-rep": value,
    "resource-drop": (handle) => void (value(handle), (table[handle] = undefined)),
  };
  for (const { module: from, name } of WebAssembly.Module.imports(module)) {
    const what = /^\[(.*)\]/.exec(name);
    if (what) (imports[from] ??= {})[name] = resource[what[1]];
  }
  const { exports } = new WebAssembly.Instance(module, imports);
  const { memory, cabi_realloc: realloc } = exports;
  const f = Object.fromEntries(Object.entries(exports).map(([name, f]) => [name.replace(/^vow:.*#/, ""), f]));
  const given = (s) => {
    const bytes = new TextEncoder().encode(s);
    const at = realloc(0, 0, 1, bytes.length);
    new Uint8Array(memory.buffer).set(bytes, at);
    return [at, bytes.length];
  };
  const text = (name, ...args) => {
    const at = f[name](...args);
    const [from, n] = new Uint32Array(memory.buffer, at, 2);
    const s = new TextDecoder("utf-8", { fatal: true }).decode(new Uint8Array(memory.buffer, from, n));
    f[`cabi_post_${name}`](at);
    return s;
  };
  const live = () => table.filter((rep) => rep !== undefined).length;
  return { f, given, text, value, live, memory, realloc };
}
