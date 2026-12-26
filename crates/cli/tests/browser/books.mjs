// examples/books: the server over HTTP, its client for a terminal, and the page in a real browser. All three have the API from one type.
//   node books.mjs SERVER CLIENT SITE DIR
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { spawn, spawnSync } from "node:child_process";
import { mkdirSync } from "node:fs";
import { join } from "node:path";

const [, , SERVER, CLIENT, SITE, DIR] = process.argv;
mkdirSync(DIR, { recursive: true });

const server = spawn(SERVER, ["--site", SITE], { stdio: ["ignore", "pipe", "inherit"] });
process.on("exit", () => server.kill());
const first = await new Promise((r) => server.stdout.once("data", (d) => r(String(d))));
const URL_ = first.match(/http:\/\/127\.0\.0\.1:\d+/)[0];

// ----- HTTP -----

const ask = async (method, path, body, headers = { "content-type": "application/json" }) => {
  const r = await fetch(URL_ + path, { method, body, headers: body === undefined ? {} : headers });
  return [r.status, await r.text()];
};
assert.deepEqual(await ask("GET", "/api/books"), [200, "[]"]);
assert.deepEqual(await ask("POST", "/api/books", '{"title":"Emma","cents":450,"kind":"poems"}'),
  [201, '{"id":1,"title":"Emma","cents":450,"kind":"poems"}']);
assert.deepEqual(await ask("POST", "/api/books", '{"title":"Emma","cents":-1}'), [400, '{"error":"this does not hold: 0 <= cents"}']);
assert.equal((await ask("POST", "/api/books", "title=a", { "content-type": "text/plain" }))[0], 415);
assert.equal((await ask("DELETE", "/api/books/1", undefined))[0], 204);
assert.deepEqual(await ask("DELETE", "/api/books/1"), [404, '{"error":"there is no book 1"}']);
assert.equal((await ask("PUT", "/api/books/1", "{}"))[0], 405);
assert.equal((await ask("GET", "/nothing"))[0], 404);
assert.equal((await fetch(`${URL_}/api/books/1`, { method: "DELETE", headers: { origin: "http://example.com" } })).status, 403);

// A form of a page elsewhere, and doubled members.
const form = await fetch(`${URL_}/api/books`, { method: "POST", body: "a=b", headers: { origin: "http://evil.example", "content-type": "text/plain" } });
assert.equal(form.status, 403);
assert.deepEqual(await ask("POST", "/api/books", '{"title":"Emma","cents":1,"cents":2}'), [400, '{"error":"cents is there more than once"}']);

// ----- The description -----

const doc = JSON.parse((await ask("GET", "/openapi.json"))[1]);
assert.equal(doc.openapi, "3.1.0");
assert.deepEqual(Object.keys(doc.paths), ["/api/books", "/api/books/{id}"]);
assert.deepEqual(Object.keys(doc.paths["/api/books"]), ["get", "post"]);
assert.deepEqual(doc.components.schemas.Book.required, ["id", "title", "cents", "kind"]);
// Each `$ref` leads to something.
const refs = [...JSON.stringify(doc).matchAll(/"\$ref":"#\/components\/schemas\/([^"]+)"/g)].map((m) => m[1]);
assert.ok(refs.length > 3 && refs.every((n) => n in doc.components.schemas), refs.join());

// ----- The client -----

const client = (...args) => {
  const r = spawnSync(CLIENT, args, { env: { ...process.env, BOOKS_URL: URL_ }, encoding: "utf8" });
  return [r.status, r.stdout + r.stderr];
};
assert.deepEqual(client("add", "Ü/ä & \"x\"", "3"), [0, '2  Ü/ä & "x", novel, 3 cents\n']);
assert.deepEqual(client("list", "--kind", "poems"), [0, ""]);
assert.deepEqual(client("one", "9"), [1, "there is no book 9\n"]);
assert.equal(client("one", "x")[0], 2);

// ----- The page -----

if (!findBrowser()) {
  console.error("skipping the browser: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}
const browser = await Browser.start(join(DIR, "profile"));
process.on("exit", () => browser.kill());
const page = await browser.page();
await page.goto(`${URL_}/`);
const rows = "[...document.querySelectorAll('li')].map((e) => e.firstChild.textContent.trim())";
await page.until(`${rows}.length === 1`);
assert.deepEqual(await page.eval(rows), ['Ü/ä & "x", novel']);
await page.click("input");
await page.type("Persuasion");
await page.key("Enter");
await page.until(`${rows}.length === 2`);
assert.equal(await page.eval("document.querySelector('[role=status]').textContent"), "Persuasion is number 3.");
assert.equal(await page.eval("document.querySelector('input').value"), "");
assert.deepEqual(client("one", "3"), [0, "3  Persuasion, novel, 0 cents\n"]);
await page.key("Enter");
await page.until("document.querySelector('[role=status]').textContent === 'a book has a title and a price'");
await page.click("li button");
await page.until(`${rows}.length === 1`);
assert.deepEqual(client("list"), [0, "3  Persuasion, novel, 0 cents\n"]);

// Text of the API is text in the page, whatever it looks like.
const odd = [`<script>window.bad = 1</script>`, `"><img src=x onerror="window.bad = 2">`, `'"&lt;\\ \u2028</li>`];
for (const title of odd) {
  assert.equal((await ask("POST", "/api/books", JSON.stringify({ title, cents: 1 })))[0], 201);
}
await page.goto(`${URL_}/`);
await page.until(`${rows}.length === 4`);
assert.deepEqual((await page.eval(rows)).slice().sort(), ["Persuasion, novel", ...odd.map((t) => `${t}, novel`)].sort());
await page.click("input");
await page.type(odd[0]);
await page.key("Enter");
await page.until(`${rows}.length === 5`);
assert.equal(await page.eval("document.querySelector('[role=status]').textContent"), `${odd[0]} is number 7.`);
assert.equal(await page.eval("window.bad === undefined && document.querySelectorAll('#app script, #app img').length === 0"), true);
await browser.close();
console.log("ok");
process.exit(0);
