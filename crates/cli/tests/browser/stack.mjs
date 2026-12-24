// A program that overflows its stack ends in every host as it does natively: the same text on its standard error, the
// same status, and what it printed before that is there. In the engine that runs this file, and from Node in a real browser too.
//   node stack.mjs stack.wasm DIR
import { loadVow } from "../../../../web/vow.js";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createServer } from "node:http";

const [, , MODULE, DIR] = process.argv;
const EXPECTED = { status: 139, written: ["1:1\n", "2:stack overflow: the recursion is too deep\n"], again: "main: the program has stopped and cannot be called again" };

/** Runs `main` of the module `bytes`. */
async function end(loadVow, bytes) {
  const written = [];
  const app = await loadVow(bytes, { output: (stream, data) => written.push(`${stream}:${new TextDecoder().decode(data)}`) });
  const status = await app.main();
  return { status, written, again: await app.main().then(String, (e) => e.message) };
}
assert.deepEqual(await end(loadVow, readFileSync(MODULE)), EXPECTED);

if (!globalThis.Bun && !globalThis.Deno) {
  const { Browser, findBrowser } = await import("./cdp.mjs");
  if (!findBrowser()) {
    console.error("skipping: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
    process.exit(0);
  }
  const FILES = { "/": ["text/html", "<!doctype html>"], "/m.wasm": ["application/wasm", readFileSync(MODULE)],
    "/vow.js": ["text/javascript", readFileSync(new URL("../../../../web/vow.js", import.meta.url))] };
  const server = createServer((q, r) => {
    const [type, body] = FILES[q.url] ?? ["text/plain", ""];
    r.setHeader("content-type", type);
    r.end(body);
  });
  await new Promise((r) => server.listen(0, "127.0.0.1", r));
  const browser = await Browser.start(DIR);
  const page = await browser.page();
  await page.goto(`http://127.0.0.1:${server.address().port}/`);
  assert.deepEqual(await page.eval(`(async () => { const { loadVow } = await import("/vow.js"); return (${end})(loadVow, fetch("/m.wasm")); })()`), EXPECTED);
  await browser.close();
  server.close();
}
