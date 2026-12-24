#!/usr/bin/env node
// The tests of play.js: suite.js in Node, and in a headless Chromium with the programs that have a page.
//
//   node site/play/tests/run.mjs [--node | --browser] [part of a name ..]
//   node site/play/tests/run.mjs [--node | --browser] --speed
//
// PLAY=/path/to/dist names another build. The browser is found as for the tests of the language (crates/cli/tests/browser).

import fs from "node:fs";
import { createServer } from "node:http";
import path from "node:path";
import { pathToFileURL } from "node:url";
import threads from "node:worker_threads";
import { speed } from "./speed.js";
import { runCases } from "./suite.js";

const ROOT = path.resolve(import.meta.dirname, "../../..");
const PLAY = path.resolve(process.env.PLAY ?? path.join(ROOT, "site/play/dist"));
const flags = process.argv.slice(2).filter((a) => a.startsWith("--")), wanted = process.argv.slice(2).filter((a) => !a.startsWith("--"));
const report = (where) => (line) => console.log(`${where}: ${line}`);
fs.mkdirSync(path.join(ROOT, "target/tmp"), { recursive: true });
const TMP = fs.mkdtempSync(path.join(ROOT, "target/tmp/play-tests-"));

// Two directories that lack something: no proofs at all, and those of another build.
const bases = ["none", "wrong"].map((name) => {
  const dir = path.join(TMP, name);
  fs.cpSync(PLAY, dir, { recursive: true });
  return dir;
});
fs.rmSync(path.join(bases[0], "proofs"), { recursive: true });
const { gunzipSync, gzipSync } = process.getBuiltinModule("node:zlib");
for (const name of ["prelude", "list"]) {
  const file = path.join(bases[1], `proofs/${name}.proofs`), pack = gunzipSync(fs.readFileSync(file));
  pack[pack.length - 1] ^= 1;
  fs.writeFileSync(file, gzipSync(pack));
}

// A declaration whose check takes seconds: ten times ten times ten is evaluated in natural numbers, again and again.
const product = "mul(ten(), mul(ten(), ten()))";
// Many sums, as a longer one would be nested too deeply for a browser.
const sums = Array(8).fill(Array(100).fill(`same(refl(Nat, ${product}))`).join(" + "));
const slow = `type Nat { zero, succ(n: Nat) }
fn add(n: Nat, m: Nat) -> Nat { match n { zero => m, succ(k) => Nat.succ(add(k, m)) } }
fn mul(n: Nat, m: Nat) -> Nat { match n { zero => Nat.zero, succ(k) => add(m, mul(k, m)) } }
fn ten() -> Nat { ${"Nat.succ(".repeat(10)}Nat.zero${")".repeat(10)} }
fn same(ghost h: Eq(Nat, ${product}, mul(mul(ten(), ten()), ten()))) -> i64 { 1 }
fn slow() -> i64 { ${sums.map((sum, i) => `let s${i} = ${sum}; `).join("")}s0 }
`;

let failed = 0;
try {
  if (!flags.includes("--browser")) {
    const { startPlay } = await import(pathToFileURL(path.join(PLAY, "play.js")));
    const url = (dir) => `${pathToFileURL(dir)}/`;
    const startWorker = (at, message) => {
      const w = new threads.Worker(new URL(at));
      w.on("message", message);
      return { post: (m) => w.postMessage(m), stop: () => w.terminate() };
    };
    const example = (name) => fs.promises.readFile(path.join(ROOT, `examples/${name}.vow`), "utf8");
    if (flags.includes("--speed")) await speed({ startPlay, base: url(PLAY) }, report("node"));
    else failed += await runCases({ startPlay, startWorker, example, base: url(PLAY), bases: bases.map(url), slow }, report("node"), wanted);
  }

  if (!flags.includes("--node")) {
    const { Browser, findBrowser } = await import("../../../crates/cli/tests/browser/cdp.mjs");
    if (!findBrowser()) throw new Error("no browser found: VOW_BROWSER=/path/to/chromium names one");
    const TYPES = { ".html": "text/html; charset=utf-8", ".js": "text/javascript", ".wasm": "application/wasm" };
    let isolate = false; // whether the pages may have threads
    const roots = { play: PLAY, none: bases[0], wrong: bases[1], examples: path.join(ROOT, "examples"), docs: path.join(ROOT, "docs"), tests: import.meta.dirname };
    const server = createServer((request, response) => {
      const [, root, ...rest] = decodeURIComponent(new URL(request.url, "http://x").pathname).split("/");
      const file = roots[root] && path.join(roots[root], ...rest);
      if (!file || !file.startsWith(roots[root]) || !fs.existsSync(file)) return response.writeHead(404).end();
      const isolated = { "cross-origin-opener-policy": "same-origin", "cross-origin-embedder-policy": "require-corp" };
      response.writeHead(200, { "content-type": TYPES[path.extname(file)] ?? "application/octet-stream", ...(isolate ? isolated : {}) });
      fs.createReadStream(file).pipe(response);
    });
    await new Promise((go) => server.listen(0, "127.0.0.1", go));
    const browser = await Browser.start(path.join(TMP, "browser"));
    try {
      for (const [where, names] of [["chromium", wanted], ["chromium with threads", ["threads"]]]) {
        if (isolate && (flags.includes("--speed") || (wanted.length > 0 && !wanted.includes("threads")))) continue;
        const page = await browser.page();
        await page.goto(`http://127.0.0.1:${server.address().port}/tests/page.html`);
        await page.until("globalThis.start !== undefined");
        if ((await page.eval("crossOriginIsolated")) !== isolate) throw new Error("the page is isolated, or it is not");
        await page.call((slow, wanted) => { globalThis.done = null; start(slow, wanted).then((n) => { done = n; }, (e) => { lines.push(String(e.stack)); done = 99; }); }, flags.includes("--speed") ? null : slow, names);
        for (let seen = 0; ;) {
          const [lines, done] = await page.eval("[lines, done]");
          lines.slice(seen).forEach(report(where));
          seen = lines.length;
          if (done !== null) { failed += done; break; }
          await new Promise((go) => setTimeout(go, 100));
        }
        await page.close();
        isolate = true;
      }
    } finally {
      await browser.close();
      server.close();
    }
  }
} finally {
  fs.rmSync(TMP, { recursive: true, force: true });
}
console.log(failed === 0 ? "all is well" : `${failed} failed`);
process.exit(failed === 0 ? 0 : 1);
