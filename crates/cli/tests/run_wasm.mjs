// Test helper: `node run_wasm.mjs MODULE ARG...` runs a module built by `vow build --target
// wasm` under Node with these arguments and prints what the program prints
// (`vow.print_i64` lines and `vow.print_bytes` bytes), then `main: N` with main's result.
// The outside world (`vow.sys`) is the one of web/vow.js. A module with a memory must have freed every heap block
// by the time `main` returns (the allocator keeps the live block count at offset 16);
// otherwise this exits with status 3.
import { readFileSync, writeSync } from "node:fs";
import { aborted, secrets, systemCalls } from "../../../web/vow.js";

const bytes = readFileSync(process.argv[2]);
const out = [];
let memory = null;
const { instance } = await WebAssembly.instantiate(bytes, {
  vow: {
    print_i64: (x) => { out.push(Buffer.from(`${x}\n`)); },
    print_bytes: (addr, len) => {
      out.push(Buffer.from(new Uint8Array(memory.buffer, Number(addr) >>> 0, Number(len) >>> 0)));
    },
    abort: (given) => {
      const { code, message } = aborted(given, (addr, len) => new Uint8Array(memory.buffer, addr, len));
      writeSync(1, Buffer.concat(out));
      throw new Error(`vow abort ${code}${message ? `: ${message}` : ""}`);
    },
    tick: () => {},
    sys: systemCalls({
      memory: () => memory.buffer,
      output: (stream, data) => { if (stream === 1) out.push(Buffer.from(data)); else writeSync(2, data); },
      args: process.argv.slice(3),
    }),
    ...secrets(),
  },
});
memory = instance.exports.memory || null;
const result = instance.exports.main();
out.push(Buffer.from(`main: ${result}\n`));
process.stdout.write(Buffer.concat(out));
if (memory !== null) {
  const live = new DataView(memory.buffer).getBigInt64(16, true);
  if (live !== 0n) {
    process.stderr.write(`leak: ${live} heap blocks live after main\n`);
    process.exit(3);
  }
}
