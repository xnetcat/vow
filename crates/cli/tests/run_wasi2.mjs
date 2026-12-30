// Runs a component of `vow build --target wasi2` as a host of WASI 0.2 does: node run_wasi2.mjs DIR SHIM [ARG..].
// DIR is what `jco transpile prog.wasm --name prog --instantiation sync` wrote, and SHIM the directory of `@bytecodealliance/preview2-shim`.
// Directories and the environment are as in `run_wasi.mjs`.
import { readFileSync, writeSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const [dir, shim, ...args] = process.argv.slice(2);
const { WASI_DIRS: dirs, ...env } = process.env;
const file = (...path) => pathToFileURL(resolve(...path)).href;
const { cli, clocks, filesystem, io, random, sockets } = await import(file(shim, "dist/nodejs/index.js"));
const preopens = dirs === undefined ? { ".": ".", "/": "/" } : Object.fromEntries(dirs.split(",").filter(Boolean).map((d) => d.split("=")));
filesystem._setPreopens(preopens);
cli._setEnv(env);
cli._setArgs(["prog", ...args]);

const imports = {};
for (const [name, interfaces] of Object.entries({ cli, clocks, filesystem, io, random, sockets })) {
  for (const [key, value] of Object.entries(interfaces)) {
    imports[`wasi:${name}/${key.replace(/[A-Z]/g, (c) => `-${c.toLowerCase()}`)}`] = value;
  }
}
const { instantiate } = await import(file(dir, "prog.js"));
const component = instantiate((name) => new WebAssembly.Module(readFileSync(resolve(dir, name))), imports);
let status = 0;
try {
  component.run.run();
} catch (e) {
  // An error is what a program gives back that ends with another status than 0.
  status = "payload" in Object(e) ? 1 : 134;
  if (status !== 1) writeSync(2, `${e?.stack ?? e}\n`);
}
// The shim writes in a worker, of which `process.exit` would lose the rest.
process.exitCode = status;
