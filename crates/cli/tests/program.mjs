// Test helper: `node program.mjs MODULE ARG...` runs a module built by `vow build --target wasm` with web/vow.js, as the
// native program would run: its output, its exit status, and what it leaves in memory. In Node, Bun or Deno.
//   VOW_PAGES   the most pages of 64 KiB that a module with threads gets
//   VOW_WEB     a directory with other files instead of those of web/
//   VOW_LIVE    says at the end what is still allocated
import { pathToFileURL } from "node:url";
import { readFileSync, writeSync } from "node:fs";

const { loadVow } = await import(process.env.VOW_WEB ? pathToFileURL(`${process.env.VOW_WEB}/vow.js`) : "../../../web/vow.js");
if (process.env.VOW_PAGES) {
  const Memory = WebAssembly.Memory, most = Number(process.env.VOW_PAGES);
  WebAssembly.Memory = function (limits) { return new Memory({ ...limits, maximum: Math.min(limits.maximum, limits.initial + most) }); };
}
const [path, ...args] = process.argv.slice(2);
const all = (stream, bytes) => {
  for (let at = 0; at < bytes.length;) {
    // A pipe that is full, which an engine may have made one that does not wait.
    try { at += writeSync(stream, bytes, at); } catch (error) { if (error.code !== "EAGAIN") throw error; }
  }
};
const app = await loadVow(readFileSync(path), { args, output: all });
const status = await app.main();
if (process.env.VOW_LIVE) all(2, new TextEncoder().encode(`live: ${JSON.stringify(app.live())}\n`));
process.exitCode = status;
