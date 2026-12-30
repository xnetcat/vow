// The components of `OUTSIDE` in `component.rs`, with the bindings that jco made: node test.mjs SHIM.
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const url = (...path) => pathToFileURL(resolve(...path)).href;
const { cli, clocks, filesystem, io, random, sockets } = await import(url(process.argv[2], "dist/nodejs/index.js"));
filesystem._setPreopens({ ".": "." });
cli._setEnv({ WHO: process.env.WHO });
const imports = {};
for (const [name, interfaces] of Object.entries({ cli, clocks, filesystem, io, random, sockets })) {
  for (const [key, value] of Object.entries(interfaces)) {
    imports[`wasi:${name}/${key.replace(/[A-Z]/g, (c) => `-${c.toLowerCase()}`)}`] = value;
  }
}
const load = async (name) => {
  const { instantiate } = await import(url(name, "prog.js"));
  const c = instantiate((file) => new WebAssembly.Module(readFileSync(resolve(name, file))), imports);
  return c.api ?? c;
};

const [now, steady, sleep, rand, say, warn, environment, files, talk, names, datagrams] = await Promise.all(
  ["now", "steady", "sleep", "random", "say", "warn", "environment", "files", "talk", "names", "datagrams"].map(load),
);
const near = Math.abs(Number(now.f() / 1000000n) - Date.now()) < 5000;
console.log(`${near} ${steady.f() <= steady.f()} ${rand.f() !== rand.f()}`);
say.f("hello");
warn.f("hello\n");
const before = performance.now();
sleep.f(20000000n);
console.log(performance.now() - before > 19);
console.log(environment.f("WHO"), environment.f("NOBODY"));
const [put, add] = [files.put("a", "one"), files.add("a", " two")];
console.log(`${put} ${add} ${files.get("a")} ${files.get("b")} ${files.put("../a", "one") > 0n}`);
// An instance that stays: what a call opened is closed, and what it allocated is free.
let rounds = 0;
for (; rounds < 2000 && files.put("a", "one") === 0n && files.add("a", "two") === 0n && files.get("a") === "onetwo"; rounds++);
console.log(rounds, "rounds");
console.log(`${talk.f("twelve bytes")} ${talk.f("twelve bytes")}`);
console.log(`${names.f()} ${datagrams.f("twelve bytes")}`);
