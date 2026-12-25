// std/ui/dom.vow and its part of web/vow-ui.js: random pictures in a real browser, and whatever bytes without one.
//   node kit.mjs kit.wasm DIR
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { createServer } from "node:http";
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { loadVow } from "../../../../web/vow.js";

let seed = 7;
const random = (n) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return Math.floor((seed / 4294967296) * n); };

// ----- Without a browser: whatever bytes come as an event, the program goes on and loses no memory -----
{
  const none = { params: ["i64"], result: "unit", fn: () => {} };
  const app = await loadVow(readFileSync(process.argv[2]), {
    imports: {
      "vow-ui": {
        paint: { params: ["view", "view"], result: "unit", fn: (ops) => { assert.equal(ops.length % 8, 0); }, optional: true },
        apply: { params: ["view", "view"], result: "unit", fn: () => {}, optional: true },
        effect: { params: ["i64", "i64", "i64", "str", "str", "str"], result: "unit", fn: () => {}, optional: true },
        cancel: { ...none, optional: true }, caught: { ...none, optional: true },
      },
    },
  });
  const x = app.exports, frame = new Uint8Array(32);
  new DataView(frame.buffer).setInt32(16, 800, true);
  new DataView(frame.buffer).setInt32(20, 600, true);
  frame[0] = 3;
  let page = x["page.start"]("3", "/");
  const step = (e) => { page = x["page.step"](page, e); };
  const event = () => {
    const depth = random(5), key = random(2) ? "Ctrl+m" : "", out = new Uint8Array(48 + 8 * depth + 8 * (depth + 1) + key.length + 2), d = new DataView(out.buffer);
    out[0] = 1; out[1] = random(2); d.setInt32(4, depth, true); d.setInt32(24, key ? 2 : 1 + random(18), true); d.setInt32(28, key.length, true);
    for (let i = 0; i < depth; i++) d.setInt32(48 + 8 * i, random(4), true);
    out.set(new TextEncoder().encode(key), 56 + 16 * depth);
    return out;
  };
  step(frame);
  for (let i = 0; i < 6000; i++) {
    const base = random(3) ? event() : new Uint8Array(random(90));
    const e = random(3) ? base : base.slice(0, random(base.length + 1));
    if (random(2)) for (let n = random(5); n > 0 && e.length; n--) e[random(e.length)] = random(3) ? random(256) : 255;
    if (e[0] === 3) e[1] = 0;
    step(e);
    if (random(4) === 0) step(frame.slice());
  }
  x["page.stop"](page);
  assert.deepEqual(app.live(), { blocks: 0, bytes: 0 });
}

if (!findBrowser()) {
  console.error("skipping: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}

// ----- A page that went from picture to picture is the one that begins with the last of them -----
const here = dirname(fileURLToPath(import.meta.url)), web = join(here, "../../../../web");
const js = (path) => ["text/javascript", readFileSync(path)], html = "text/html; charset=utf-8";
const files = {
  "/": [html, '<!doctype html><title>kit</title><link rel="icon" href="data:,"><body><iframe id="a" src="/frame" width="600" height="500"></iframe><iframe id="b" src="/frame" width="600" height="500"></iframe>'],
  "/frame": [html, '<!doctype html><body><script type="text/plain" id="vow-data"></script><div id="app"></div><script type="module" src="/kit_page.js"></script>'],
  "/vow.js": js(join(web, "vow.js")), "/vow-ui.js": js(join(web, "vow-ui.js")), "/kit_page.js": js(join(here, "kit_page.js")),
  "/kit.wasm": ["application/wasm", readFileSync(process.argv[2])],
};
const server = createServer((req, res) => {
  const f = files[req.url];
  if (!f) { res.writeHead(404); res.end(); return; }
  res.writeHead(200, { "content-type": f[0] });
  res.end(f[1]);
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const browser = await Browser.start(process.argv[3]);
setTimeout(() => { console.error("this took too long"); process.exit(1); }, 100000).unref();
const page = await browser.page();
await page.goto(`http://127.0.0.1:${server.address().port}/`);
await page.until("a.contentWindow.ready && b.contentWindow.ready");
const steps = Number(process.argv[4] ?? 150), first = Number(process.argv[5] ?? 1);
const differences = await page.call(async (steps, first) => {
  const [A, B] = [a.contentWindow, b.contentWindow], out = [];
  const frame = (w) => new Promise((r) => w.requestAnimationFrame(() => w.requestAnimationFrame(() => r(0))));
  let x = 1;
  await A.begin(first);
  for (let n = first + 1; n <= first + steps && out.length < 3; n++) {
    if (n % 6 === 0) { x = (Math.imul(x, 1103515245) + 12345) >>> 0; A.meddle(x >>> 8); }
    A.press("m", true);
    await frame(A);
    await B.begin(n);
    const is = A.canon().split("\n"), should = B.canon().split("\n"), k = should.findIndex((l, i) => l !== is[i]);
    if (k >= 0 || is.length !== should.length) { const i = k < 0 ? should.length : k; out.push(`picture ${n}, line ${i}:\n  is      ${is[i]}\n  should  ${should[i]}`); await A.begin(n); }
  }
  await A.begin(0);
  if (!(await A.second()).includes("one page of std/ui/dom at a time")) out.push("two pages were in one document");
  await A.begin(1);
  return [...out, ...A.failures, ...B.failures];
}, steps, first);
assert.deepEqual(differences, []);
// No address from the program runs a script.
assert.equal(await page.eval("[a, b].flatMap((f) => [...f.contentDocument.querySelectorAll('[href],[src]')]).filter((e) => /^\\W*(j\\s*a\\s*v\\s*a|data:text)/i.test(e.getAttribute('href') ?? e.getAttribute('src'))).length"), 0);
// The addresses that were refused are the only ones that lead nowhere.
assert.deepEqual(page.errors.filter((e) => !e.includes("about:invalid#refused")), []);
server.close();
await browser.close();
