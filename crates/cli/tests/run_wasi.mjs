// Runs a module of `vow build --target wasi` as a host of WASI preview 1 does: node run_wasi.mjs MODULE [ARG..].
// It gets the directory where this runs as `.` and the whole file system as `/`; with NAME=PATH pairs in WASI_DIRS,
// those and nothing else.
import { readFileSync } from "node:fs";
import { WASI } from "node:wasi";

const [module, ...args] = process.argv.slice(2);
const { WASI_DIRS: dirs, ...env } = process.env;
const preopens = dirs === undefined ? { ".": ".", "/": "/" } : Object.fromEntries(dirs.split(",").filter(Boolean).map((d) => d.split("=")));
const wasi = new WASI({ version: "preview1", args: [module, ...args], env, preopens });
const { instance } = await WebAssembly.instantiate(readFileSync(module), { wasi_snapshot_preview1: wasi.wasiImport });
process.exit(wasi.start(instance));
