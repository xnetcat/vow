// The complete application in docs/WEB.md: its server, its page without scripts, and its page with them.
//   node guide.mjs SERVER SITE DIR
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { createServer } from "node:http";

const [, , SERVER, SITE, DIR] = process.argv;
const probe = createServer();
await new Promise((r) => probe.listen(0, "127.0.0.1", r));
const { port } = probe.address();
await new Promise((r) => probe.close(r));
const server = spawn(SERVER, [SITE, String(port)], { stdio: ["ignore", "pipe", "inherit"] });
process.on("exit", () => server.kill());
const base = `http://127.0.0.1:${port}`;
assert.equal(String(await new Promise((r) => { server.stdout.once("data", r); server.once("close", r); })), `Open ${base}\n`);

const form = { "content-type": "application/x-www-form-urlencoded" };
const post = (path, body, headers = form) => fetch(base + path, { method: "POST", body, headers, redirect: "manual" });
const page = async (path = "/") => (await fetch(base + path)).text();
assert.match(await page(), /<ol><\/ol>/);
assert.equal((await post("/", "name=Ada&words=%3Cb%3E+hello")).status, 303);
assert.match(await page(), /<ol><li>&lt;b&gt; hello<cite>Ada<\/cite><\/li><\/ol>/);
const no = await post("/", "name=Ada&words=+");
assert.equal(no.status, 422);
assert.match(await no.text(), /<p role="status">Write a few words\.<\/p>/);
const json = { "content-type": "application/json" };
assert.equal((await post("/entries", '{"name":"Bo","words":""}', json)).status, 422);
assert.equal((await post("/entries", "{", json)).status, 400);
assert.equal((await post("/entries", '{"name":"Bo","words":"x"}', { ...json, origin: "http://evil.example" })).status, 403);
assert.equal((await post("/", "name=Bo&words=x", { ...form, origin: "null" })).status, 403);
assert.equal((await fetch(`${base}/..%2fsecret`)).status, 404);

if (!findBrowser()) {
  console.error("skipping: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}
const browser = await Browser.start(DIR);
process.on("exit", () => browser.kill());
const p = await browser.page();
await p.beforeLoad(`console.log("T document", location.href); for (const t of ["submit", "click", "input", "beforeunload", "pageshow"]) addEventListener(t, (e) => console.log("T", t, e.target?.localName, e.defaultPrevented, e.isTrusted, e.submitter?.localName, document.querySelector("[role=status]")?.textContent, performance.now() | 0));`);
await p.goto(`${base}/`);
// An event that is not from a user sends no form; that it is prevented says that the program runs.
await p.until("!document.querySelector('form').dispatchEvent(new SubmitEvent('submit', { bubbles: true, cancelable: true }))");
await p.until("document.querySelector('[role=status]').textContent === 'Who are you?'");
await p.click("#name");
await p.type("Bo");
await p.click("button");
await p.until("document.querySelector('[role=status]').textContent === 'Write a few words.'");
await p.click("#words");
await p.type("good <i>tea");
await p.click("button");
await p.until("document.querySelectorAll('ol > li').length === 2");
assert.equal(await p.eval("document.querySelector('ol > li:last-child').innerHTML"), "good &lt;i&gt;tea<cite>Bo</cite>");
assert.deepEqual(await p.eval("[document.querySelector('[role=status]').textContent, document.activeElement.id, document.querySelector('#name').value, document.querySelector('#words').value]"), ["Thank you.", "words", "Bo", ""]);
assert.match(await page(), /<cite>Bo<\/cite>/);
assert.equal(await p.eval("location.pathname"), "/");
console.error(p.console.join("\n"), p.requests);
assert.deepEqual(p.errors, []);
await browser.close();
server.kill();
