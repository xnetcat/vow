// data.vow: `page.start` is given what the server wrote for it, whatever ids the view has.
//   node data.mjs PROGRAM SITE DIR
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync } from "node:fs";
import { createServer } from "node:http";
import { join } from "node:path";

const [, , PROGRAM, SITE, DIR] = process.argv;
if (!findBrowser()) {
  console.error("skipping: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}
const KINDS = { js: "text/javascript", css: "text/css", wasm: "application/wasm" };
let shown = "";
const server = createServer((q, r) => {
  const path = q.url.split("?")[0], file = join(SITE, path);
  if (path === "/") { r.writeHead(200, { "content-type": "text/html; charset=utf-8" }); r.end(shown); return; }
  if (!existsSync(file)) { r.writeHead(404); r.end(); return; }
  r.writeHead(200, { "content-type": KINDS[path.split(".").pop()] });
  r.end(readFileSync(file));
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const browser = await Browser.start(DIR);
setTimeout(() => { console.error("this took too long"); process.exit(1); }, 100000).unref();
try {
  for (const kind of ["none", "attribute", "heading", "script"])
    for (const data of ['{"admin":false}', ""]) {
      shown = execFileSync(PROGRAM, [SITE, kind, data], { encoding: "utf8" });
      // Without the server's text for it, so that what stands there afterwards comes from the program.
      shown = shown.replace(/<output>[^<]*<\/output>/, "<output>not yet</output>");
      const page = await browser.page();
      await page.goto(`http://127.0.0.1:${server.address().port}/?${kind}`);
      await page.until("document.querySelector('output').textContent !== 'not yet'");
      assert.equal(await page.eval("document.querySelector('output').textContent"), data, `${kind}, ${data || "no data"}`);
      await page.close();
    }
} finally {
  await browser.close();
  server.close();
}
