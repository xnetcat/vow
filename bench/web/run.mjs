// Measures the table of js-framework-benchmark in Vow, by hand, and with the frameworks that are at hand, in a
// headless Chromium. Nothing is downloaded.
//
//   vow build bench/web/rows.vow --target web -o target/bench/web/site --base /site/
//   vow build bench/web/rows_parts.vow --target web -o target/bench/web/parts --base /parts/          (may be left out)
//   vow build bench/web/rows_kit.vow --target web -o target/bench/web/kit --base /kit/                (may be left out)
//   vow build bench/web/rows_frame.vow --target wasm -o target/bench/web/rows_frame.wasm     (may be left out)
//   node bench/web/run.mjs target/bench/web [--modules DIR]... [--rounds N] [--only a,b] [--ops TEXT] [--cpu] [--json FILE]
//
// DIR: a `node_modules` directory that holds `react`, `react-dom` and `scheduler`, or `preact`. TEXT: only the operations with it in their name.
// With --cpu the time that the thread was running is counted and not the time that went by, for a machine that does other work, too.
// The times are taken from the browser's own trace of the main thread, as js-framework-benchmark takes them: script is
// what runs in JavaScript and WebAssembly from the click on, with the calls into the document that they make;
// the second table adds style, layout and painting.
import { Browser, findBrowser } from "../../crates/cli/tests/browser/cdp.mjs";
import { createServer } from "node:http";
import { existsSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { gzipSync } from "node:zlib";

const here = dirname(fileURLToPath(import.meta.url)), web = join(here, "../../web");
const args = process.argv.slice(2), modules = [];
let dir = null, rounds = 12, only = null, some = "", cpu = false, json = null;
while (args.length) {
  const a = args.shift();
  if (a === "--modules") modules.push(args.shift());
  else if (a === "--rounds") rounds = Number(args.shift());
  else if (a === "--only") only = args.shift().split(",");
  else if (a === "--cpu") cpu = true;
  else if (a === "--ops") some = args.shift();
  else if (a === "--json") json = args.shift();
  else dir = a;
}
if (!dir || !findBrowser()) { console.error("usage: node run.mjs DIR [--modules DIR]... (a Chromium is needed)"); process.exit(2); }
const find = (path) => modules.map((d) => join(d, path)).find((p) => existsSync(p));
const js = (path) => ["text/javascript", readFileSync(path)];
const files = { "/vanilla.js": js(join(here, "vanilla.js")), "/react.js": js(join(here, "react.js")) };
const types = { js: "text/javascript", wasm: "application/wasm", html: "text/html" };
const site = readdirSync(join(dir, "site")).map((f) => `/site/${f}`);
for (const f of site) files[f] = [types[f.split(".").pop()], readFileSync(join(dir, f))];
const page = (script, map = "") => ["text/html; charset=utf-8", `<!doctype html><meta charset="utf-8"><title>rows</title><link rel="icon" href="data:,">${map}<body><div id="app"></div><script type="module">${script}</script>`];
const kinds = {};
// The table of a page: its rows, the button that chooses one, and that which removes it. A page of `std/ui/dom.vow` has no `<table>`.
const TABLE = { row: "tbody>tr", pick: "td:nth-child(2)>a", remove: "td:nth-child(3)>a>span" };
const BOXES = { row: "[role=table]>[role=row]", pick: "[role=cell]:nth-child(2)>button", remove: "[role=cell]:nth-child(3)>button" };
const add = (name, script, uses, map, table = TABLE) => { kinds[name] = { page: page(script, map), uses, table }; };
kinds.vow = { page: files["/site/index.html"], uses: site, table: TABLE };
if (existsSync(join(dir, "parts"))) {
  const parts = readdirSync(join(dir, "parts")).map((f) => `/parts/${f}`);
  for (const f of parts) files[f] = [types[f.split(".").pop()], readFileSync(join(dir, f))];
  kinds["vow, parts"] = { page: files["/parts/index.html"], uses: parts, table: TABLE };
}
add("vanilla", 'import { start } from "/vanilla.js"; start(document.getElementById("app"));', ["/vanilla.js"]);
if (existsSync(join(dir, "kit"))) {
  const kit = readdirSync(join(dir, "kit")).map((f) => `/kit/${f}`);
  for (const f of kit) files[f] = [types[f.split(".").pop()], readFileSync(join(dir, f))];
  kinds["kit"] = { page: files["/kit/index.html"], uses: kit, table: BOXES };
  // The same document and the same style sheet, by hand.
  files["/boxes.js"] = js(join(here, "boxes.js"));
  add("boxes by hand", 'import { start } from "/boxes.js"; start(document.getElementById("app"));', ["/boxes.js", "/vanilla.js"], "", BOXES);
}
if (existsSync(join(dir, "rows_frame.wasm"))) {
  Object.assign(files, { "/vow.js": js(join(web, "vow.js")), "/jsdiff.js": js(join(here, "jsdiff.js")), "/rows_frame.wasm": ["application/wasm", readFileSync(join(dir, "rows_frame.wasm"))] });
  add("vow, difference in JavaScript", 'import { mount } from "/jsdiff.js"; await mount(document.getElementById("app"), fetch("/rows_frame.wasm"));', ["/vow.js", "/jsdiff.js", "/rows_frame.wasm"]);
}
if (find("react-dom/cjs/react-dom-client.production.js")) {
  const parts = { react: "react/cjs/react.production.js", "react-dom": "react-dom/cjs/react-dom.production.js", scheduler: "scheduler/cjs/scheduler.production.js", "react-dom/client": "react-dom/cjs/react-dom-client.production.js" };
  files["/lib/react.js"] = ["text/javascript", `const sources = {${Object.entries(parts).map(([n, p]) => `${JSON.stringify(n)}(exports, require, module) {${readFileSync(find(p))}\n}`).join(",")}};
const loaded = {}; const require = (n) => { if (!loaded[n]) { const m = (loaded[n] = { exports: {} }); sources[n](m.exports, require, m); } return loaded[n].exports; };
globalThis.process ??= { env: { NODE_ENV: "production" } };
export const React = require("react"), Client = require("react-dom/client");`];
  const version = JSON.parse(readFileSync(find("react-dom/package.json"))).version;
  add(`react ${version}`, 'import { React, Client } from "/lib/react.js"; import { component } from "/react.js"; Client.createRoot(document.getElementById("app")).render(React.createElement(component(React)));', ["/react.js", "/vanilla.js", "/lib/react.js"]);
}
if (find("preact/dist/preact.module.js")) {
  for (const [n, p] of [["preact", "dist/preact.module.js"], ["hooks", "hooks/dist/hooks.module.js"], ["compat", "compat/dist/compat.module.js"]]) files[`/lib/${n}.js`] = js(find(`preact/${p}`));
  const version = JSON.parse(readFileSync(find("preact/package.json"))).version;
  add(`preact ${version}`, 'import * as P from "preact/compat"; import { component } from "/react.js"; P.render(P.createElement(component(P)), document.getElementById("app"));', ["/react.js", "/vanilla.js", "/lib/preact.js", "/lib/hooks.js", "/lib/compat.js"],
    '<script type="importmap">{"imports":{"preact":"/lib/preact.js","preact/hooks":"/lib/hooks.js","preact/compat":"/lib/compat.js"}}</script>');
}
const names = Object.keys(kinds).filter((n) => !only || only.some((o) => n.startsWith(o)));

const server = createServer((req, res) => {
  const m = /^\/page\/(\d+)$/.exec(req.url);
  const f = m ? kinds[names[m[1]]].page : files[req.url];
  if (!f) { res.writeHead(404); res.end(); return; }
  res.writeHead(200, { "content-type": f[0] });
  res.end(f[1]);
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const browser = await Browser.start(join(here, "../../target/tmp", `bench-web-${process.pid}`));

const click = (s) => `document.querySelector(${JSON.stringify(s)}).click()`;
const SETTLE = "new Promise((r) => requestAnimationFrame(() => requestAnimationFrame(() => setTimeout(() => r(0)))))";
const rows = (n) => (t) => `document.querySelectorAll("${t.row}").length === ${n}`;
const OPS = {
  "create 1,000 rows": { before: ["#clear"], run: () => "#run", after: rows(1000) },
  "replace 1,000 rows": { before: ["#run"], run: () => "#run", after: rows(1000) },
  "update every 10th of 1,000": { before: ["#run"], run: () => "#update", after: (t) => `document.querySelector("${t.row}:nth-child(11) ${t.pick.split(">")[1]}").textContent.endsWith("!!!")` },
  "select a row of 1,000": { before: ["#run"], run: (t) => `${t.row}:nth-child(2)>${t.pick}`, after: (t) => `document.querySelector("${t.row}:nth-child(2)").className !== document.querySelector("${t.row}:nth-child(3)").className` },
  "swap two of 1,000": { before: ["#run"], run: () => "#swaprows", after: rows(1000) },
  "remove one of 1,000": { before: ["#run"], run: (t) => `${t.row}:nth-child(4)>${t.remove}`, after: rows(999) },
  "append 1,000 to 1,000": { before: ["#run"], run: () => "#add", after: rows(2000) },
  "clear 1,000 rows": { before: ["#run"], run: () => "#clear", after: rows(0) },
  "create 10,000 rows": { before: ["#clear"], run: () => "#runlots", after: rows(10000), rounds: Math.min(rounds, 6) },
};
for (const op of Object.keys(OPS)) if (!op.includes(some)) delete OPS[op];

const SCRIPT = new Set(["EventDispatch", "EvaluateScript", "FunctionCall", "TimerFire", "FireAnimationFrame", "FireIdleCallback", "RunMicrotasks", "v8.callFunction", "v8.run"]);
const DRAW = new Set(["Layout", "UpdateLayoutTree", "RecalculateStyles", "PrePaint", "Paint", "Layerize", "Commit", "UpdateLayer", "CompositeLayers", "HitTest"]);
/** The time that the intervals cover together. */
const covered = (l) => { let sum = 0, end = -Infinity; for (const [a, b] of l.sort((x, y) => x[0] - y[0])) { sum += Math.max(0, b - Math.max(a, end)); end = Math.max(end, b); } return sum / 1000; };
/** Script and total time in ms of what the click on `selector` starts. */
async function timed(p, selector) {
  const events = [];
  const old = p.event.bind(p);
  p.event = (method, params) => { if (method === "Tracing.dataCollected") events.push(...params.value); else old(method, params); };
  await p.send("Tracing.start", { traceConfig: { includedCategories: ["devtools.timeline", "v8", "v8.execute"], excludedCategories: ["*"] }, transferMode: "ReportEvents" });
  await p.eval(click(selector));
  await p.eval(SETTLE);
  const done = p.once("Tracing.tracingComplete");
  await p.send("Tracing.end");
  await done;
  p.event = old;
  const first = events.find((e) => e.name === "EventDispatch" && e.args?.data?.type === "click");
  if (!first) throw new Error("no click in the trace");
  const mine = events.filter((e) => e.pid === first.pid && e.tid === first.tid && e.ph === "X" && e.ts >= first.ts - 1000 && e.dur !== undefined);
  // `SETTLE` itself is script too, but of no length that counts.
  const [start, length] = cpu ? ["tts", "tdur"] : ["ts", "dur"];
  const of = (names) => mine.filter((e) => names.has(e.name) && e[length] !== undefined).map((e) => [Math.max(e[start], first[start]), e[start] + e[length]]).filter(([a, b]) => b > a);
  const script = of(SCRIPT), draw = of(DRAW);
  return { script: covered(script), all: covered([...script, ...draw]) };
}
const memory = async (p) => {
  await p.send("HeapProfiler.collectGarbage");
  const u = await p.send("Runtime.getHeapUsage");
  return u.usedSize + (u.backingStorageSize ?? 0); // the second is the memory of WebAssembly, too
};
const pages = [];
for (const [i] of names.entries()) {
  const p = await browser.page();
  await p.goto(`http://127.0.0.1:${server.address().port}/page/${i}`);
  await p.until("document.getElementById('run') !== null");
  pages.push(p);
}
const results = Object.fromEntries(names.map((n) => [n, { memory: {}, times: {} }]));
for (const [i, n] of names.entries()) results[n].memory.ready = await memory(pages[i]);
for (const [op, { before, run, after, rounds: r = rounds }] of Object.entries(OPS)) {
  // The first three rounds are to warm up. The pages take turns, so that a slow moment of the machine hits all.
  for (let round = -3; round < r; round++) for (const [i, n] of names.entries()) {
    const p = pages[i];
    for (const b of before) { await p.eval(click(b)); await p.eval(SETTLE); }
    await p.send("HeapProfiler.collectGarbage");
    await p.eval(SETTLE);
    const { table } = kinds[n];
    const time = await timed(p, run(table));
    if (!(await p.eval(after(table)))) throw new Error(`${n}: ${op} did not do what it should`);
    if (round < 0) continue;
    (results[n].times[op] ??= []).push(time);
  }
}
for (const [i, n] of names.entries()) {
  const p = pages[i];
  await p.eval(click("#clear")); await p.eval(SETTLE);
  await p.eval(click("#run")); await p.eval(SETTLE);
  results[n].memory["1,000 rows"] = await memory(p);
  if (p.errors.length) throw new Error(`${n}: ${p.errors}`);
  results[n].size = kinds[n].uses.reduce((s, f) => s + Buffer.byteLength(files[f][1]), 0);
  results[n].zipped = kinds[n].uses.reduce((s, f) => s + gzipSync(files[f][1], { level: 9 }).length, 0);
}
await browser.close();
server.close();

// On a machine that does other work too, a round is late more often than early: the lower quartile says more about the
// page, the median more about the machine.
const both = (l) => { const s = l.toSorted((a, b) => a - b); return `${s[s.length >> 2].toFixed(1)} (${s[s.length >> 1].toFixed(1)})`; };
const table = (title, get) => {
  console.log(`\n${title}\n| | ${names.join(" | ")} |\n|---|${names.map(() => "--:").join("|")}|`);
  for (const op of Object.keys(OPS)) console.log(`| ${op} | ${names.map((n) => both(results[n].times[op].map(get))).join(" | ")} |`);
};
table("Script, ms: lower quartile (median)", (t) => t.script);
table("Script, layout and painting, ms: lower quartile (median)", (t) => t.all);
console.log(`\n| | ${names.join(" | ")} |\n|---|${names.map(() => "--:").join("|")}|`);
const kb = (n) => (n / 1024).toFixed(0);
console.log(`| memory when ready, KiB | ${names.map((n) => kb(results[n].memory.ready)).join(" | ")} |`);
console.log(`| memory with 1,000 rows, KiB | ${names.map((n) => kb(results[n].memory["1,000 rows"])).join(" | ")} |`);
console.log(`| size, KiB | ${names.map((n) => kb(results[n].size)).join(" | ")} |`);
console.log(`| size, gzip, KiB | ${names.map((n) => kb(results[n].zipped)).join(" | ")} |`);
if (json) writeFileSync(json, JSON.stringify(results, null, 1));
