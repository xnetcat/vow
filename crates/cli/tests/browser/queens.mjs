// examples/web/queens.vow: a page with threads, in a real browser, from its own server and from others.
//   node queens.mjs SERVER SITE DIR
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { readFileSync, readdirSync } from "node:fs";
import { createServer } from "node:http";
import { join } from "node:path";

const [, , SERVER, SITE, DIR] = process.argv;
const WAYS = { 4: 2, 5: 10, 6: 4, 7: 40, 8: 92, 9: 352, 10: 724, 11: 2680, 12: 14200, 13: 73712 };
const wait = (ms) => new Promise((r) => setTimeout(r, ms));

// ----- The server -----

const own = spawn(SERVER, [SITE, "0"], { stdio: ["ignore", "pipe", "inherit"] });
process.on("exit", () => own.kill());
const url = await new Promise((r) => own.stdout.once("data", (d) => r(String(d).trim())));
const files = readdirSync(SITE).filter((f) => f !== "index.html");
assert.equal(files.filter((f) => /^worker\.[0-9a-f]{16}\.js$/.test(f)).length, 1);
for (const path of ["", ...files]) {
  const r = await fetch(url + path);
  assert.equal(r.status, 200, path);
  assert.equal(r.headers.get("cross-origin-opener-policy"), "same-origin", path);
  assert.equal(r.headers.get("cross-origin-embedder-policy"), "require-corp", path);
  const body = await r.text();
  if (path === "") assert.match(body, /can 14 queens stand/, "the first view comes with the page");
}

if (!findBrowser()) {
  console.error("skipping: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}

// The same files from a server that knows nothing of threads, or that sends the headers for them; and `web/` as it is.
const KINDS = { html: "text/html", js: "text/javascript", css: "text/css", wasm: "application/wasm" };
const module = files.find((f) => f.endsWith(".wasm"));
const other = createServer((q, r) => {
  const [, where, name] = /^\/(\w+)\/(.*)$/.exec(q.url) ?? [];
  const f = name === "mounts" ? null : name === "page.wasm" ? join(SITE, module)
    : where === "web" ? join(import.meta.dirname, "../../../../web", name) : join(SITE, name || "index.html");
  r.setHeader("content-type", KINDS[f?.split(".").pop() ?? "html"] ?? "text/plain");
  if (where !== "plain") {
    r.setHeader("cross-origin-opener-policy", "same-origin");
    r.setHeader("cross-origin-embedder-policy", "require-corp");
  }
  try { r.end(f ? readFileSync(f) : `<!doctype html><div id="app"></div>`); } catch { r.writeHead(404); r.end(); }
});
await new Promise((r) => other.listen(0, "127.0.0.1", r));
const elsewhere = `http://127.0.0.1:${other.address().port}`;

// ----- The browser -----

const browser = await Browser.start(DIR);
process.on("exit", () => browser.kill());

/** A page that knows how many workers it has and has had. */
async function open(where) {
  const page = await browser.page();
  page.workers = { now: 0, ever: 0 };
  const event = page.event;
  page.event = (method, params) => {
    if (method === "Target.attachedToTarget" && params.targetInfo.type === "worker") { page.workers.now++; page.workers.ever++; }
    if (method === "Target.detachedFromTarget") page.workers.now--;
    event.call(page, method, params);
  };
  await page.send("Target.setAutoAttach", { autoAttach: true, waitForDebuggerOnStart: false, flatten: true });
  await page.goto(where);
  return page;
}
const choose = (page, id, value) => page.call((id, value) => {
  const e = document.getElementById(id);
  e.value = value;
  e.dispatchEvent(new Event("change", { bubbles: true }));
}, id, String(value));
const says = (page) => page.eval("document.querySelector('.result').innerText.replace(/\\s+/g, ' ')");
const done = (page) => page.eval("document.querySelectorAll('.done').length");
/** Starts a count: the button is there as soon as the program runs. */
async function count(page, queens, threads) {
  await choose(page, "queens", queens);
  await choose(page, "threads", threads);
  await page.frame();
  await page.click(".go");
}
const counted = (page) => page.until("document.querySelector('.result').textContent.includes('Counted')", 60000);
const tests = {
  async "every size with every number of threads"() {
    const page = await open(url);
    assert.equal(await page.eval("crossOriginIsolated"), true);
    await page.until("(document.getElementById('queens').value = '4', document.getElementById('queens').dispatchEvent(new Event('change', { bubbles: true })), document.querySelectorAll('.row').length === 4)");
    let most = 0;
    for (const [queens, ways] of Object.entries(WAYS)) {
      const threads = [1, 2, 4, 8][queens % 4];
      most = Math.max(most, threads);
      await count(page, queens, threads);
      await counted(page);
      const text = await says(page);
      assert(text.startsWith(`${ways.toLocaleString("en-US")} ways Counted in `), `${queens}: ${text}`);
      assert(text.endsWith(threads === 1 ? " with 1 thread." : ` with ${threads} threads.`), text);
      assert.equal(await page.eval("document.querySelectorAll('.row i:not(.none):not(.done)').length"), 0);
    }
    // One for each that searches, one that gives out the parts, one that passes on the results; a thread that is
    // about to end when the next count starts is not free yet.
    assert(page.workers.ever <= 2 * (most + 2), `${page.workers.ever} workers`);
    assert.deepEqual(page.errors, []);
    await page.close();
  },

  async "the page goes on while threads count"() {
    const page = await open(url);
    await page.eval(`(() => {
      window.gaps = [];
      let last = performance.now();
      const frame = (now) => { gaps.push(now - last); last = now; requestAnimationFrame(frame); };
      requestAnimationFrame(frame);
    })()`);
    await page.until("document.querySelector('.go') !== null");
    // Minutes of work for one thread, so that the count is not over before the test is done with it, however slow the page is.
    await choose(page, "threads", 1);
    await page.until("(() => { const e = document.getElementById('queens'); e.value = '16'; e.dispatchEvent(new Event('change', { bubbles: true })); return document.querySelectorAll('.row').length === 16; })()");
    await page.click(".go");
    await page.until("document.querySelectorAll('.done').length > 3", 200000);
    assert.match(await says(page), /ways so far \d+ of 210 parts of the search are done\./);
    assert.equal(await page.eval("Number(document.querySelector('.board').ariaValueNow ?? document.querySelector('.board').getAttribute('aria-valuenow')) > 3"), true);
    // It answers while they count: a choice for the next count changes nothing on the board.
    await page.eval("gaps.length = 0");
    const from = Date.now();
    for (let i = 0; i < 10; i++) { await choose(page, "queens", 6 + i); await page.frame(); }
    const took = Date.now() - from;
    assert.equal(await page.eval("document.getElementById('queens').value"), "15");
    assert.match(await page.eval("document.querySelector('h1').textContent"), /can 16 queens/);
    const gaps = await page.eval("gaps");
    assert(gaps.length >= 10, `${gaps.length} frames`);
    const middle = gaps.sort((a, b) => a - b)[gaps.length >> 1];
    // A page that computed this itself would stand still for all the time. The machine may be busy: this is no measure of speed.
    assert(middle < 5000 && took < 60000, `every other frame took more than ${middle} ms, and ten choices ${took} ms`);
    await page.click(".stop");
    assert.match(await says(page), /^[\d,]+ ways so far Cancelled after \d+ of 210 parts\.$/);
    assert.equal(await page.eval("document.querySelector('.go').textContent"), "Count the ways");
    const after = await says(page);
    await wait(1500);
    assert.equal(await says(page), after);
    // They have noticed, and are there for the next one.
    const workers = page.workers.ever;
    await count(page, 8, 4);
    await counted(page);
    assert.match(await says(page), /^92 ways/);
    assert(page.workers.ever <= workers + 6, `${workers}, then ${page.workers.ever}`);
    assert.deepEqual(page.errors, []);
    await page.close();
  },

  async "starting and cancelling a hundred times"() {
    const page = await open(url);
    await page.until("document.querySelector('.go') !== null");
    for (let i = 0; i < 100; i++) {
      await page.until("(() => { const b = document.querySelector('.go'); if (b) b.click(); return document.querySelector('.stop') !== null; })()");
      if (i % 3 === 0) await wait(20);
      await page.until("(() => { const b = document.querySelector('.stop'); if (b) b.click(); return document.querySelector('.go') !== null; })()");
    }
    // Each count needs six threads. Those of the ones before may not have noticed yet, but most are used again.
    assert(page.workers.ever <= 300, `${page.workers.ever} workers`);
    await count(page, 9, 4);
    await counted(page);
    assert.match(await says(page), /^352 ways/);
    assert.deepEqual(page.errors, []);
    await page.close();
  },

  async "a hundred programs on one page"() {
    const page = await open(`${elsewhere}/web/mounts`);
    const text = await page.eval(`(async () => {
      const { mount } = await import("/web/vow-ui.js");
      const app = document.getElementById("app");
      const until = async (f) => { while (!f()) await new Promise((r) => setTimeout(r, 2)); };
      for (let i = 0; i < 100; i++) {
        const { stop } = await mount(app, fetch("/web/page.wasm"));
        if (i % 2) { app.querySelector(".go").click(); await until(() => app.querySelector(".stop, .done")); }
        if (i % 4 === 1) await until(() => app.querySelector(".done"));
        await stop();
      }
      const { stop } = await mount(app, fetch("/web/page.wasm"));
      const queens = app.querySelector("#queens");
      queens.value = "8";
      queens.dispatchEvent(new Event("change", { bubbles: true }));
      await until(() => app.querySelectorAll(".row").length === 8);
      app.querySelector(".go").click();
      await until(() => app.textContent.includes("Counted"));
      const text = app.querySelector(".number").textContent;
      await stop();
      return text;
    })()`);
    assert.equal(text, "92 ways");
    for (let i = 0; i < 500 && page.workers.now > 0; i++) await wait(10);
    assert.equal(page.workers.now, 0, `of ${page.workers.ever}`);
    assert(page.workers.ever > 100, `${page.workers.ever}`);
    assert.deepEqual(page.errors, []);
    await page.close();
  },

  // Without the headers the page cannot start its program, and says why where a developer looks.
  async "a server that does not send the headers"() {
    const page = await open(`${elsewhere}/plain/`);
    for (let i = 0; i < 500 && page.errors.length === 0; i++) await wait(20);
    assert.equal(page.errors.length, 1);
    assert.match(page.errors[0], /this program uses threads, and they share memory, which the browser does not allow on this page/);
    assert.match(page.errors[0], /`Cross-Origin-Opener-Policy: same-origin` and `Cross-Origin-Embedder-Policy: require-corp`/);
    assert.equal(page.workers.ever, 0);
    await page.close();
  },
};
const only = process.env.VOW_ONLY;
for (const [name, run] of Object.entries(tests)) {
  if (only && !name.includes(only)) continue;
  const from = Date.now();
  try { await run(); } catch (error) {
    console.error(`${name}: ${error?.stack ?? error}`);
    process.exit(1);
  }
  if (process.env.VOW_TIMES) console.log(`${name}: ${Date.now() - from} ms`);
}
await browser.close();
other.close();
own.kill();
