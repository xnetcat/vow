// Modules that compute with `simd128` give in a real browser what they give under Node.
//   node vectors.mjs MODULE.. DIR
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createServer } from "node:http";
import { loadVow } from "../../../../web/vow.js";

/** What `main` of the module `bytes` writes, and its status. */
async function run(loadVow, bytes) {
  const text = [];
  const app = await loadVow(bytes, { output: (stream, data) => text.push(new TextDecoder().decode(data)) });
  return [await app.main(), text.join("")];
}

if (!findBrowser()) {
  console.error("skipping: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}
const modules = process.argv.slice(2, -1).map((path) => readFileSync(path));
const vow = readFileSync(new URL("../../../../web/vow.js", import.meta.url));
const server = createServer((q, r) => {
  const [type, body] = q.url === "/vow.js" ? ["text/javascript", vow] : q.url === "/" ? ["text/html", "<!doctype html>"] : ["application/wasm", modules[q.url.slice(1)]];
  r.setHeader("content-type", type);
  r.end(body);
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const browser = await Browser.start(process.argv.at(-1));
const page = await browser.page();
await page.goto(`http://127.0.0.1:${server.address().port}/`);
for (const [i, bytes] of modules.entries()) {
  const expected = await run(loadVow, bytes);
  assert.equal(expected[0], 0);
  assert.match(expected[1], /\nok test\./);
  assert.doesNotMatch(expected[1], /\nfailed /);
  assert.deepEqual(await page.eval(`(async () => { const { loadVow } = await import("/vow.js"); return (${run})(loadVow, fetch("/${i}")); })()`), expected);
}
await browser.close();
server.close();
