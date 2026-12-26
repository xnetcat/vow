// Runs a module of `vow build --target wasi` as a host of WASI preview 1 does: node run_wasi.mjs MODULE [ARG..].
// It gets the directory where this runs as `.` and the whole file system as `/`; with NAME=PATH pairs in WASI_DIRS,
// those and nothing else.
import { readFileSync, writeSync } from "node:fs";
import { WASI } from "node:wasi";

const [module, ...args] = process.argv.slice(2);
const { WASI_DIRS: dirs, WASI_FAKE: fake, ...env } = process.env;
const preopens = dirs === undefined ? { ".": ".", "/": "/" } : Object.fromEntries(dirs.split(",").filter(Boolean).map((d) => d.split("=")));
const wasi = new WASI({ version: "preview1", args: [module, ...args], env, preopens });
// `fake` is what no file system here has, or no host does: `{"modified": NS}` for all files, and `{"clock": ERROR}` from the second question on.
// `{"hurried": true}`: a host that waits only for clocks, and returns from that at once. It says so after 50,000 times. Its own clock goes on by
// a microsecond with each look at it.
const { modified, clock, hurried } = JSON.parse(fake ?? "{}"), host = { ...wasi.wasiImport };
let memory, asked = 0;
if (modified) for (const [name, at] of [["fd_filestat_get", 1], ["path_filestat_get", 4]]) {
  host[name] = (...args) => {
    const error = wasi.wasiImport[name](...args);
    new DataView(memory.buffer).setBigUint64(args[at] + 48, BigInt(modified), true);
    return error;
  };
}
if (clock) host.clock_time_get = (...args) => (asked++ > 0 ? clock : wasi.wasiImport.clock_time_get(...args));
if (hurried) {
  let pauses = 0, now = 0n;
  host.clock_time_get = (_id, _precision, at) => { new DataView(memory.buffer).setBigUint64(at, now += 1000n, true); return 0; };
  host.poll_oneoff = (questions) => {
    if (new DataView(memory.buffer).getUint8(questions + 8) !== 0) return 58; // "not supported"
    if (++pauses === 50000) writeSync(2, "50000 pauses\n");
    return 0;
  };
}
const { instance } = await WebAssembly.instantiate(readFileSync(module), { wasi_snapshot_preview1: host });
memory = instance.exports.memory;
process.exit(wasi.start(instance));
