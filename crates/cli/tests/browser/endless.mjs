// A page whose program never comes back from an event is ended: its tab goes on, with what it showed last.
//   node endless.mjs SITE MODULE GIVEN DIR
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { createServer } from "node:http";
import { join } from "node:path";

const [, , SITE, MODULE, GIVEN, DIR] = process.argv;
if (!findBrowser()) {
  console.error("skipping: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}
const web = (name) => readFileSync(new URL(`../../../../web/${name}`, import.meta.url));
const FILES = new Map([
  ["/own/", ["html", `<!doctype html><div id=app></div><script type=module>
    import { mount } from "./vow-ui.js";
    const failed = (error) => { window.error = [error.name, error.message]; };
    mount(document.getElementById("app"), fetch("app.wasm"), { patience: 300, failed });</script>`]],
  ["/own/app.wasm", ["wasm", readFileSync(MODULE)]],
  ...["vow.js", "vow-ui.js"].map((f) => [`/own/${f}`, ["js", web(f)]]),
  ...[[SITE, "built"], [GIVEN, "given"]].flatMap(([dir, name]) => readdirSync(dir)
    .map((f) => [`/${name}/${f === "index.html" ? "" : f}`, [f.split(".").pop(), readFileSync(join(dir, f))]])),
]);
const KINDS = { html: "text/html", js: "text/javascript", css: "text/css", wasm: "application/wasm" };
const server = createServer((q, r) => {
  const [kind, body] = FILES.get(q.url) ?? ["html", ""];
  r.writeHead(200, { "content-type": KINDS[kind] ?? "text/plain" });
  r.end(body);
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const browser = await Browser.start(DIR);
process.on("exit", () => browser.kill());

/** Counts, hangs, and gives how long the page stood still, in ms. */
async function hang(path) {
  const page = await browser.page();
  await page.goto(`http://127.0.0.1:${server.address().port}${path}`);
  await page.until("document.querySelector('#count')?.textContent === '0'");
  await page.eval("window.said = []; console.error = (e) => said.push(e.message)");
  const press = (id) => page.eval(`(() => { const from = performance.now(); document.querySelector("#${id}").click(); return performance.now() - from; })()`);
  await press("count");
  await page.until("document.querySelector('#count').textContent === '1'");
  const from = performance.now();
  await press("hang");
  // Events may be handled in the click or in the next frame; both are over when two more frames have been drawn.
  await page.frame();
  const took = performance.now() - from;
  await press("count");
  await page.frame();
  assert.equal(await page.eval("document.querySelector('#count').textContent"), "1");
  return { took, page };
}
const [own, built, given] = await Promise.all([hang("/own/"), hang("/built/"), hang("/given/")]);
assert(own.took >= 290 && own.took < 5000, `${own.took} ms`);
const [name, message] = await own.page.eval("window.error");
assert.equal(name, "VowPatience");
assert.match(message, /^the program did not end within 300 milliseconds, and was stopped\. This limit is the option `patience` of `mount`/);
assert.deepEqual(own.page.errors, []);
// What a page does by itself: ten seconds, and the error in the console.
assert(built.took >= 9900 && built.took < 20000, `${built.took} ms`);
assert.match(`${await built.page.eval("said")}`, /^the program did not end within 10000 milliseconds.*`export const patience = \.\.;` in the file of `--script`/);
// The limit that the file of `--script` sets.
assert(given.took >= 390 && given.took < 5000, `${given.took} ms`);
await browser.close();
server.close();
