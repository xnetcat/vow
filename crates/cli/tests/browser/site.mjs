// What `vow build --target web` writes, served as files from a directory that is not the root of its server.
//   node site.mjs SITE DIR
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { createServer } from "node:http";
import { join } from "node:path";

const [, , SITE, DIR] = process.argv;
if (!findBrowser()) {
  console.error("skipping: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}
const KINDS = { html: "text/html", js: "text/javascript", css: "text/css", wasm: "application/wasm" };
const files = new Map(readdirSync(SITE).map((f) => [`/some/place/${f === "index.html" ? "" : f}`, f]));
const asked = [];
const server = createServer((q, r) => {
  asked.push(q.url);
  const f = files.get(q.url);
  r.writeHead(f ? 200 : 404, { "content-type": f ? KINDS[f.split(".").pop()] : "text/plain", "content-security-policy": "default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; img-src data:" });
  r.end(f ? readFileSync(join(SITE, f)) : "");
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const browser = await Browser.start(DIR);
process.on("exit", () => browser.kill());
const page = await browser.page();
await page.goto(`http://127.0.0.1:${server.address().port}/some/place/`);
await page.until("document.querySelector('#app button')?.textContent === 'ready'");
assert.deepEqual(await page.eval("shouts"), ["hello"]);
await page.click("#app button");
await page.until("document.querySelector('#app button').textContent === 'abab'");
assert.equal(await page.eval("getComputedStyle(document.querySelector('#app button')).color"), "rgb(1, 2, 3)");
assert.equal(await page.eval("document.title + document.documentElement.lang"), "A & Bde");
assert.deepEqual(page.errors, []);
// Every file once, the module too, though it is preloaded: nothing else, such as an icon, is looked for.
assert.deepEqual(asked.sort(), [...files.keys()].sort());
await browser.close();
server.close();
