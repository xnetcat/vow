// Runs a module of `vow build --target wasi` as a host of WASI preview 1 does: node run_wasi.mjs MODULE [ARG..].
// It gets the directory where this runs as `.` and the whole file system as `/`; with NAME=PATH pairs in WASI_DIRS,
// those and nothing else.
import { readFileSync } from "node:fs";
import { WASI } from "node:wasi";

const [module, ...args] = process.argv.slice(2);
const { WASI_DIRS: dirs, WASI_FAKE: fake, ...env } = process.env;
const preopens = dirs === undefined ? { ".": ".", "/": "/" } : Object.fromEntries(dirs.split(",").filter(Boolean).map((d) => d.split("=")));
const wasi = new WASI({ version: "preview1", args: [module, ...args], env, preopens });
// `fake` is what no file system here has, or no host does: `{"modified": NS}` for all files, and `{"clock": ERROR}` from the second question on.
const { modified, clock } = JSON.parse(fake ?? "{}"), host = { ...wasi.wasiImport };
let memory, asked = 0;
if (modified) for (const [name, at] of [["fd_filestat_get", 1], ["path_filestat_get", 4]]) {
  host[name] = (...args) => {
    const error = wasi.wasiImport[name](...args);
    new DataView(memory.buffer).setBigUint64(args[at] + 48, BigInt(modified), true);
    return error;
  };
}
if (clock) host.clock_time_get = (...args) => (asked++ > 0 ? clock : wasi.wasiImport.clock_time_get(...args));
const { instance } = await WebAssembly.instantiate(readFileSync(module), { wasi_snapshot_preview1: host });
memory = instance.exports.memory;
process.exit(wasi.start(instance));
