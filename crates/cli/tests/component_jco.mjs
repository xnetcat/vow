// A host for the component `kept` of component.rs, on the bindings that `jco transpile --instantiation sync` makes.
import { readFileSync } from "node:fs";
import { instantiate } from "./out/kept.js";

let memory;
let within = () => {};
const { api } = instantiate(
  (name) => new WebAssembly.Module(readFileSync(`out/${name}`)),
  { host: { ask: (n) => (within(), n * 2n) } },
  (module, imports) => {
    const instance = new WebAssembly.Instance(module, imports);
    memory ??= instance.exports.memory;
    return instance;
  },
);
// The blocks and bytes that the program has allocated and not freed, which the runtime counts at these addresses.
const blocks = () => [16, 24].map((at) => new DataView(memory.buffer).getBigInt64(at, true)).join(" ");
const same = (a, b) => {
  if (a !== b) throw new Error(`${a} is not ${b}`);
};
const refused = (f) => {
  try {
    f();
  } catch {
    return true;
  }
  return false;
};
const dispose = (t) => t[Symbol.dispose]();

console.log(blocks());
const ways = [0, 0, 0, 0];
// A function of its own: a variable of the module would keep the last handle from the collector.
function rounds() {
  for (let i = 0; i < 4000; i++) {
    const name = `zażółć number ${i}`;
    const n = BigInt(i);
    let t = api.make(name, n);
    same(api.see(t), n * 2n);
    if (i % 3 === 0) {
      const old = t;
      t = api.add(old, 1n);
      same(api.see(t), n * 2n + 2n);
      // The program has taken it.
      if (!refused(() => api.see(old))) throw new Error(`${i}: a handle that was given away`);
      dispose(old);
    }
    // Others come and go while an export has this one.
    within = () => dispose(api.make("within", 0n));
    same(api.see(t), (n + (i % 3 === 0 ? 1n : 0n)) * 2n);
    const way = i % 4;
    if (way === 0) dispose(t);
    else if (way === 1) same(api.end(t), `${name} ${(n + (i % 3 === 0 ? 1n : 0n)) * 2n}`);
    else if (way === 2) (dispose(api.add(t, 5n)), dispose(t));
    // The last way: nobody does anything, and the collector of JavaScript finds it.
    within = () => {};
    ways[way]++;
  }
}
rounds();
const left = Number(blocks().split(" ")[0]);
for (let i = 0; i < 200 && blocks() !== "0 0"; i++) {
  gc();
  await new Promise((done) => setTimeout(done, 5));
}
console.log(ways.join(" "), left > 0, blocks());
