// The application in examples/webapp: its server over HTTP, its page program without a browser, and the whole in a real browser.
//   node webapp.mjs SERVER SITE DIR
// SERVER: the built server. SITE: the directory that `vow build --target web` wrote. DIR: a new directory for the files of the tests.
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { chmodSync, existsSync, mkdirSync, readFileSync, readdirSync, readlinkSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { createServer, request } from "node:http";
import { connect } from "node:net";
import { join } from "node:path";
import { loadVow } from "../../../../web/vow.js";

const [, , SERVER, SITE, DIR] = process.argv;
mkdirSync(DIR, { recursive: true });
const FILE = join(DIR, "jobs.json");
const wait = (ms) => new Promise((r) => setTimeout(r, ms));

let seed = 11;
const random = (n) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return Math.floor((seed / 4294967296) * n); };
const pick = (list) => list[random(list.length)];

// ----- The server -----

let server = null;
async function start(port = 0, file = FILE, site = SITE) {
  const child = spawn(SERVER, [site, file, String(port)], { stdio: ["ignore", "pipe", "pipe"] });
  let err = "";
  child.stderr.on("data", (d) => { err += d; });
  const gone = new Promise((r) => child.on("close", (code) => r(code)));
  const first = await Promise.race([new Promise((r) => child.stdout.once("data", (d) => r(String(d).trim()))), gone]);
  if (typeof first === "number") return { code: first, err };
  server = { child, gone, url: first, port: Number(new URL(first).port) };
  return server;
}
async function stop() { server.child.kill(); await server.gone; server = null; }
process.on("exit", () => server?.child.kill());

/** A request with exactly these header fields. */
const raw = (method, path, headers = {}, body = "") => new Promise((resolve, reject) => {
  const r = request({ host: "127.0.0.1", port: server.port, method, path, setHost: false, headers: { host: `127.0.0.1:${server.port}`, ...headers } }, (res) => {
    const parts = [];
    res.on("data", (d) => parts.push(d));
    res.on("end", () => resolve({ status: res.statusCode, headers: res.headers, body: Buffer.concat(parts), text: Buffer.concat(parts).toString() }));
  });
  r.on("error", reject);
  r.end(body);
});
const JSON_TYPE = { "content-type": "application/json" }, FORM = { "content-type": "application/x-www-form-urlencoded" };
const tell = (change, headers = {}) => raw("POST", "/api/jobs", { ...JSON_TYPE, ...headers }, typeof change === "string" ? change : JSON.stringify(change));
const board = async () => JSON.parse((await raw("GET", "/api/jobs")).text);
const titles = async (done = false) => (await board()).jobs.filter((j) => j.done === done).map((j) => j.title);
const job = (id, title, who = "", done = false) => ({ id, title, who, done });

{
  await start();
  assert.match(server.url, /^http:\/\/127\.0\.0\.1:\d+\/$/);
  const page = await raw("GET", "/");
  assert.equal(page.status, 200);
  assert.equal(page.headers["content-type"], "text/html; charset=utf-8");
  assert.equal(page.headers["cache-control"], "no-cache");
  assert.match(page.headers["content-security-policy"], /script-src 'self' 'wasm-unsafe-eval'/);
  assert.match(page.text, /No jobs yet/);

  // Connections that say nothing for a while: a browser opens some before it needs them, and a busy machine takes long to go on with one.
  // They hold up no other request, and each is still good when its request comes.
  const silent = await Promise.all(Array.from({ length: 6 }, () => new Promise((resolve, reject) => {
    const s = connect(server.port, "127.0.0.1", () => resolve(s));
    s.setEncoding("utf8");
    s.text = "";
    s.on("data", (d) => { s.text += d; });
    s.over = new Promise((r) => { s.on("end", () => { s.ended = true; r(); }); s.on("error", r); });
    s.on("error", reject);
  })));
  for (let n = 0; n < 20; n++) assert.equal((await raw("GET", "/api/jobs")).status, 200);
  await wait(1000);
  for (const s of silent) {
    assert.ok(!s.ended, "the server closed a connection before its request came");
    s.write(`GET /api/jobs HTTP/1.1\r\nhost: 127.0.0.1:${server.port}\r\n\r\n`);
    await s.over;
    assert.match(s.text, /^HTTP\/1\.1 200 OK\r\n[^]*"jobs":\[\]\}$/);
  }

  // Every file that the page names comes with its type, and may be kept for ever, because its name has the hash of its content.
  const named = [...page.text.matchAll(/(?:href|src)="(\/[^"]+)"/g)].map((m) => m[1]).filter((p) => p !== "/");
  assert.equal(named.length, 3);
  const kinds = { js: "text/javascript; charset=utf-8", css: "text/css; charset=utf-8", wasm: "application/wasm" };
  for (const path of named) {
    const r = await raw("GET", path);
    assert.equal(r.status, 200, path);
    assert.equal(r.headers["content-type"], kinds[path.split(".").pop()]);
    assert.equal(r.headers["cache-control"], "public, max-age=31536000, immutable");
    assert.equal(r.headers["x-content-type-options"], "nosniff");
    assert.deepEqual(r.body, readFileSync(join(SITE, path)));
    assert.equal((await raw("HEAD", path)).body.length, 0);
    assert.equal((await raw("POST", path)).status, 405);
  }
  for (const path of ["/index.htm", "/jobs.json", "/../jobs.json", "/%2e%2e/jobs.json", "//etc/passwd", "/./", "/api", "/api/jobs/", `/${"a".repeat(3000)}`, "/\\..\\x", "/%00", "/app"]) assert.equal((await raw("GET", path)).status, 404, path);

  // Requests that a page of another site can make a browser send here, or that come for another name.
  assert.equal((await tell({ do: "add", job: job(1, "a"), before: 0 }, { origin: "http://evil.example" })).status, 403);
  assert.equal((await raw("GET", "/", { host: `evil.example:${server.port}` })).status, 403);
  assert.equal((await raw("POST", "/", { ...FORM, origin: "null" }, "title=a")).status, 403);
  assert.equal((await raw("POST", "/", { ...FORM, origin: [`http://127.0.0.1:${server.port}`, "http://evil.example"] }, "title=a")).status, 403);
  assert.equal((await raw("POST", "/api/jobs", { "content-type": "text/plain" }, '{"do":"add","job":{"id":1,"title":"a"},"before":0}')).status, 415);
  assert.equal((await raw("POST", "/", { "content-type": "text/plain" }, "title=a")).status, 405);
  assert.equal((await raw("PUT", "/api/jobs", JSON_TYPE, "{}")).status, 415);
  assert.deepEqual((await board()).jobs, []);
  assert.ok(!existsSync(FILE), "nothing was written");

  // What is no change.
  for (const bad of ["", "{", "[]", "null", "7", '"x"', '{"do":"sink"}', '{"do":"add"}', '{"do":"add","job":7}', '{"do":"add","job":{"id":0,"title":"a"}}', '{"do":"add","job":{"id":1.5,"title":"a"}}',
    '{"do":"add","job":{"id":1,"title":"  \\n "}}', '{"do":"edit","job":{"id":1,"title":""}}', JSON.stringify({ do: "add", job: job(1, "a".repeat(201)) }), JSON.stringify({ do: "add", job: job(1, "a", "b".repeat(41)) }), "[".repeat(5000)]) {
    const r = await tell(bad);
    assert.equal(r.status, 422, bad.slice(0, 80));
    assert.ok(r.text.length > 5);
  }
  assert.equal((await tell({ do: "add", job: job(1, "a".repeat(200), "b".repeat(40)), before: 0 })).status, 200);
  assert.equal((await tell({ do: "remove", id: 1 })).status, 200);

  // Random changes, against the same thing written in JavaScript. Every fifth change is sent twice.
  const model = [];
  const trim = (s) => s.replace(/^[\t-\r ]+|[\t-\r ]+$/g, "");
  const change = (c) => {
    const id = c.id ?? c.job.id, at = model.findIndex((j) => j.id === id), old = model[at];
    const to = () => { const i = model.findIndex((j) => j.id === c.before); return i < 0 ? model.length : i; };
    if (c.do === "add") { if (at < 0) model.splice(to(), 0, { ...c.job, title: trim(c.job.title), who: trim(c.job.who) }); return; }
    if (at < 0) return;
    if (c.do === "edit") { old.title = trim(c.job.title); old.who = trim(c.job.who); }
    if (c.do === "mark") old.done = c.done;
    if (c.do === "remove") model.splice(at, 1);
    if (c.do === "move" && c.before !== id) { model.splice(at, 1); model.splice(to(), 0, old); }
  };
  const words = ["paint", " keel ", "é", "\ud83d\ude00", "<b>", '"', "&amp;", "</script>", "\\", "\u2028", "a\tb"];
  let version = (await board()).version;
  for (let n = 0; n < 400; n++) {
    const id = 1 + random(25), before = random(26);
    const c = pick([
      () => ({ do: "add", job: job(id, `${pick(words)} ${n} `, pick(words).slice(0, 5).toWellFormed(), random(2) === 0), before }),
      () => ({ do: "add", job: job(id, `${n}`), before }), () => ({ do: "edit", job: job(id, `${pick(words)}${n}`, pick(["", "Ada"])) }),
      () => ({ do: "mark", id, done: random(2) === 0 }), () => ({ do: "move", id, before }), () => ({ do: "move", id, before }), () => ({ do: "remove", id }),
    ])();
    change(c);
    const r = await tell(c);
    assert.equal(r.status, 200, `${JSON.stringify(c)}: ${r.text}`);
    const got = JSON.parse(n % 5 ? r.text : (await tell(c)).text);
    assert.deepEqual(got.jobs, model, JSON.stringify(c));
    assert.ok(got.version >= version);
    version = got.version;
  }
  assert.ok(model.length > 5);
  assert.equal((await raw("GET", `/api/jobs?version=${version}`)).status, 204);
  assert.equal((await raw("GET", `/api/jobs?version=${version - 1}`)).status, 200);
  assert.equal((await raw("GET", "/api/jobs?version=x")).status, 200);

  // A form without scripts: the answer leads back to the page; one that is not in order comes back with what was in it.
  const from = { origin: `http://127.0.0.1:${server.port}` };
  let r = await raw("POST", "/", { ...FORM, ...from }, "title=From+a+form%21&who=Eve");
  assert.deepEqual([r.status, r.headers.location], [303, "/"]);
  model.push({ ...(await board()).jobs.at(-1) });
  assert.deepEqual([model.at(-1).title, model.at(-1).who, model.at(-1).done], ["From a form!", "Eve", false]);
  r = await raw("POST", "/", { ...FORM, ...from }, "title=Second");
  model.push((await board()).jobs.at(-1));
  assert.equal(new Set(model.map((j) => j.id)).size, model.length, "every job has its own number");
  r = await raw("POST", "/", { ...FORM, ...from }, `title=${"%3Cb%3E".repeat(70)}&who=Eve`);
  assert.equal(r.status, 422);
  assert.match(r.text, /role="alert">That is too long/);
  assert.ok(r.text.includes(`value="${"&lt;b&gt;".repeat(70)}"`) && !r.text.includes("<b>"));

  // The page shows them, and those that the address asks for.
  const shown = async (query) => [...(await raw("GET", `/${query}`)).text.split('id="vow-data"')[0].matchAll(/<label for="done-(\d+)">/g)].map((m) => Number(m[1]));
  const order = (list) => [...list.filter((j) => !j.done), ...list.filter((j) => j.done)].map((j) => j.id);
  assert.deepEqual(await shown(""), order(model));
  assert.deepEqual(await shown("?who=Ada"), order(model.filter((j) => j.who === "Ada")));
  assert.deepEqual(await shown("?who=+"), order(model.filter((j) => j.who === "")));
  assert.deepEqual(await shown("?find=FORM&who=Eve"), [model.at(-2).id]);
  assert.deepEqual(await shown("?find=%3Cb"), order(model.filter((j) => `${j.title}\n${j.who}`.includes("<b"))));
  const evil = await raw("GET", "/?who=%22%3E%3Cscript%3Ealert(1)%3C/script%3E&find=%22%3E%3Cimg%20src=x%3E");
  assert.ok(!evil.text.includes("<img") && !evil.text.includes("<script>") && evil.text.includes('value="&quot;&gt;&lt;img src=x&gt;"'));

  // It is all there after a new start; and a file that is no board is left alone.
  await stop();
  await start();
  assert.deepEqual((await board()).jobs, model);
  // What cannot be written does not happen.
  if (process.getuid() !== 0) {
    chmodSync(DIR, 0o500);
    assert.equal((await tell({ do: "add", job: job(900, "lost"), before: 0 })).status, 500);
    assert.deepEqual((await board()).jobs, model);
    chmodSync(DIR, 0o700);
  }
  assert.equal((await tell({ do: "add", job: job(900, "kept"), before: 0 })).status, 200);
  await stop();
  const bad = join(DIR, "bad.json");
  for (const text of ["", "{}", '{"version":1,"jobs":[{"id":1,"title":""}]}', "\u0000".repeat(9)]) {
    writeFileSync(bad, text);
    const r = await start(0, bad);
    assert.equal(r.code, 1);
    assert.match(r.err, /bad\.json: /);
    assert.equal(readFileSync(bad, "utf8"), text);
  }
  // Only a file that is not there is an empty board: one that cannot be looked at would be written over by the next change.
  const loop = join(DIR, "loop.json");
  symlinkSync("loop.json", loop);
  const looped = await start(0, loop);
  assert.equal(looped.code, 1);
  assert.match(looped.err, /loop\.json: /);
  assert.equal(readlinkSync(loop), "loop.json");
  if (process.getuid() !== 0) {
    const shut = join(DIR, "shut");
    mkdirSync(shut);
    chmodSync(shut, 0);
    const r = await start(0, join(shut, "jobs.json"));
    chmodSync(shut, 0o700);
    assert.equal(r.code, 1);
    assert.match(r.err, /jobs\.json: permission denied/);
  }
  // The same for the page: why it cannot be served is said as it is.
  const site = join(DIR, "site");
  mkdirSync(site);
  assert.match((await start(0, FILE, site)).err, /There is no index\.html/);
  writeFileSync(join(site, "index.html"), "<p>");
  assert.match((await start(0, FILE, site)).err, /There is no index\.html/);
  chmodSync(join(site, "index.html"), 0);
  if (process.getuid() !== 0) assert.match((await start(0, FILE, site)).err, /index\.html: permission denied/);
  rmSync(FILE);
}

// ----- The program of the page, without a browser: no event stops it, and it loses no memory -----
{
  const effects = [], wanted = new Set();
  const none = { params: ["i64"], result: "unit", fn: () => {} };
  const app = await loadVow(readFileSync(join(SITE, readdirSync(SITE).find((f) => f.endsWith(".wasm")))), {
    imports: {
      "vow-ui": {
        apply: { params: ["view", "view"], result: "unit", fn: () => {} },
        effect: { params: ["i64", "i64", "i64", "str", "str", "str"], result: "unit", fn: (id, kind, number, a, b, c) => {
          effects.push({ id, kind });
          wanted.add(kind);
          if (b.startsWith("/api")) wanted.add(c ? JSON.parse(c).do : "ask");
        } },
        cancel: none, caught: none,
      },
    },
  });
  const x = app.exports, encode = (s) => new TextEncoder().encode(s);
  const event = (path, type, key, text) => {
    const t = encode(type), k = encode(key), b = encode(text), from = 32 + path.length * 8, out = new Uint8Array(from + t.length + k.length + b.length), d = new DataView(out.buffer);
    d.setInt32(0, 257, true); d.setInt32(4, path.length, true); d.setInt32(24, t.length, true); d.setInt32(28, k.length, true);
    path.forEach((n, i) => d.setInt32(32 + 8 * i, n, true));
    out.set(t, from); out.set(k, from + t.length); out.set(b, from + t.length + k.length);
    return out;
  };
  const answer = (id, ok, number, text) => {
    const b = encode(text), out = new Uint8Array(32 + b.length), d = new DataView(out.buffer);
    d.setInt32(0, ok ? 2 : 258, true); d.setInt32(8, id, true); d.setBigInt64(16, BigInt(number), true);
    out.set(b, 32);
    return out;
  };
  const jobs = Array.from({ length: 6 }, (_, i) => job(i + 1, `job ${i}`, i % 2 ? "Ada" : "", i > 3));
  const first = JSON.stringify({ seat: 5, board: { version: 3, jobs } });
  for (const [data, url] of [[first, "/"], ["", "/?find=%"], ["[]", ""], ['{"board":{"jobs":7}}', "?who"], [first, "/?who=Ada&find=JOB#x"]]) {
    let page = x["page.start"](data, url);
    const step = (e) => { page = x["page.step"](page, e); };
    step(new Uint8Array([3, 1, 0, 0, 0, 0, 0, 0]));
    // Places of the fields and of the lists; what listens near them is found by trying.
    const places = [[0], [0, 1, 0], [0, 1, 0, 0, 1], [0, 1, 0, 1, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 1, 1, 1], [0, 1, 1, 1], [0, 1, 1, 1], [0, 1, 1, 1], [0, 1, 2, 1], [0, 1, 2, 1], [0, 2]];
    for (let n = 0; n < 12000; n++) {
      if (random(5) === 0 && effects.length) {
        const e = pick(effects);
        const say = pick(["", "null", '{"version":9,"jobs":[]}', first, JSON.stringify({ version: n, jobs }), '["{}","{\\"do\\":\\"mark\\",\\"id\\":2,\\"done\\":true}"]', "No."]);
        step(answer(e.id, random(3) > 0, pick([0, 200, 204, 404, 422, 500]), say));
      } else {
        const path = [...pick(places), ...pick([[], [random(5)], [random(5), 0], [random(5), 1], [random(5), 3 + random(2), random(4)], [random(5), 3 + random(2), random(4)], Array.from({ length: random(5) }, () => random(5))])];
        const type = pick(["click", "click", "click", "input", "submit", "change", "keydown", "dragstart", "dragenter", "drop", "dragend"]);
        step(event(path, type, type === "keydown" ? pick(["Escape", "Alt+ArrowUp", "Alt+ArrowDown"]) : "", pick(["", "Ada", "new job", " ", "x".repeat(300)])));
      }
      if (n % 3 === 0) step(new Uint8Array([3, n % 100 ? 0 : 1, 0, 0, 0, 0, 0, 0]));
      if (n % 100 === 0) {
        const row = [0, 1, 1, 1, random(4)];
        for (const at of [3, 4]) step(event([...row, at, 2], "click", "", ""));
        step(new Uint8Array([3, 0, 0, 0, 0, 0, 0, 0]));
        for (const field of [0, 1]) step(event([...row, 0, field, 1], "input", "", pick(["", "Ada"])));
        step(event([...row, 0], "submit", "", ""));
      }
      if (effects.length > 40) effects.splice(0, 20);
    }
    x["page.stop"](page);
    assert.deepEqual(app.live(), { blocks: 0, bytes: 0 });
  }
  for (const what of [1, 2, 3, 4, 6, 10, 11, 13, 16, "ask", "add", "edit", "mark", "move", "remove"]) assert.ok(wanted.has(what), `${what} never happened`);
}

if (!findBrowser()) {
  console.error("skipping the browser: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}

// ----- In a browser -----

const save = (jobs) => writeFileSync(FILE, JSON.stringify({ version: 1, jobs }));
const JOBS = [job(1, "Scrape the keel", "Ada"), job(2, "Paint <b>twice</b> & wait", "Ben"), job(3, "Grease the seacocks"), job(4, "Bend on the mainsail", "Dee"), job(5, "Book the crane", "Ben", true), job(6, "Order paint", "Ada", true)];
const browser = await Browser.start(join(DIR, "profile"));
process.on("exit", () => browser.kill());
let open = [];
const newPage = async (options) => { const page = await browser.page(options); open.push(page); return page; };
const pageWith = async (path = "/", media) => {
  const page = await newPage(media);
  // Counts what changes in the document before anything was done, and refused loads.
  await page.beforeLoad(`
    window.changes = []; window.refused = [];
    addEventListener("securitypolicyviolation", (e) => refused.push(e.violatedDirective));
    addEventListener("DOMContentLoaded", () => {
      const app = document.getElementById("app"); if (!app) return;
      new MutationObserver((l) => changes.push(...l.map((r) => r.type + " " + r.target.nodeName))).observe(app, { subtree: true, childList: true, characterData: true, attributes: true });
    }, { once: true });`);
  await page.size(1280, 900);
  await page.goto(server.url + path.slice(1));
  await page.until("performance.getEntriesByType('resource').some((e) => e.name.includes('/api/jobs')) || document.readyState === 'complete'");
  return page;
};
/** Waits until the page program runs: it asks the server every three seconds, and the first event is answered. */
const ready = (page) => page.until(`(() => { const e = document.getElementById("find"); const v = e.value; e.value = v + "\\u200b"; e.dispatchEvent(new Event("input", { bubbles: true })); return location.search !== ""; })()`)
  .then(() => page.eval(`(() => { const e = document.getElementById("find"); e.value = ""; e.dispatchEvent(new Event("input", { bubbles: true })); })()`)).then(() => page.frame());
const list = (page, where = ".dry") => page.eval(`[...document.querySelectorAll("${where} .job > label")].map((e) => e.textContent)`);
const focus = (page) => page.eval("document.activeElement?.id || document.activeElement?.localName");
const saved = (page) => page.until("document.querySelector('.state').textContent === 'Saved for everyone.'");
const note = (page) => page.eval("document.querySelector('.note p').textContent");

const parts = {
  // What pages of other sites can do: lead to here, and nothing else. For a browser `localhost` is another site than `127.0.0.1`, and another port another
  // origin of the same site.
  async elsewhere() {
    const other = createServer((q, r) => { r.setHeader("content-type", "text/html"); r.end(`<title>Other</title><a href="${server.url}">There</a>`); });
    await new Promise((r) => other.listen(0, "127.0.0.1", r));
    // A file that is there: one that is not would be refused, too.
    const script = `/${readdirSync(SITE).find((f) => f.endsWith(".js"))}`;
    const load = `new Promise((r) => { const e = document.createElement("script"); e.onload = () => r("there"); e.onerror = () => r("refused"); e.src = "${new URL(script, server.url)}"; document.body.append(e); })`;
    let page;
    for (const host of ["localhost", "127.0.0.1"]) {
      // Each with a cache of its own. The files of a page are for everybody and may be kept, and for a browser all ports of a host are one site.
      page = await newPage();
      await page.goto(`http://${host}:${other.address().port}/`);
      assert.equal(await page.eval(load), "refused", `a script in a page of ${host}`);
      await page.click("a");
      await page.until("document.querySelectorAll('.job, #app *').length > 0 && document.title !== 'Other'");
      assert.equal(await page.eval(load), "there", "a script in a page of the server");
    }
    // The refused ones are in the console, as they should be.
    page.errors.length = 0;
    other.close();
    return page;
  },
  // The server's elements are kept as they are, and nothing on the page needs what its policy forbids.
  async adoption() {
    const page = await pageWith("/?who=Ben");
    await page.eval("window.first = [...document.querySelectorAll('#app *')]");
    await page.until("performance.getEntriesByType('resource').some((e) => e.name.includes('version='))");
    await page.frame();
    assert.deepEqual(await page.eval("changes"), []);
    assert.deepEqual(await page.eval("refused"), []);
    assert.equal(await page.eval("first.every((e) => e.isConnected)"), true);
    assert.deepEqual(await list(page), ["Paint <b>twice</b> & wait"]);
    assert.equal(await page.eval("document.querySelectorAll('.job b').length"), 0);
    return page;
  },

  async without_scripts() {
    const page = await newPage({ scripts: false });
    page.frame = () => wait(20); // nothing calls back
    await page.goto(server.url);
    const count = (await board()).jobs.length;
    await page.click("#new-title"); await page.type("Read the tide table"); await page.key("Tab"); await page.type("Eve");
    const loaded = page.loaded();
    await page.key("Enter");
    await loaded;
    assert.equal(await page.eval("location.pathname + location.search"), "/");
    const jobs = (await board()).jobs;
    assert.equal(jobs.length, count + 1);
    assert.deepEqual([jobs.at(-1).title, jobs.at(-1).who], ["Read the tide table", "Eve"]);
    assert.deepEqual((await list(page)).at(-1), "Read the tide table");
    return page;
  },

  // Only with the keyboard: add, tick off, put in order, change, remove, take back.
  async keyboard() {
    const page = await pageWith();
    await ready(page);
    await page.eval("document.activeElement.blur()");
    await page.key("Tab"); assert.equal(await focus(page), "new-title");
    await page.type("Fit the anode"); await page.key("Tab"); await page.type("Ada"); await page.key("Enter");
    assert.equal(await focus(page), "new-title");
    assert.deepEqual(await page.eval("[document.getElementById('new-title').value, document.getElementById('new-who').value]"), ["", "Ada"]);
    assert.equal((await list(page)).at(-1), "Fit the anode");
    await saved(page);
    const added = (await board()).jobs.at(-1);
    assert.deepEqual([added.title, added.who], ["Fit the anode", "Ada"]);

    await page.key("Enter");
    assert.equal(await page.eval("document.querySelector('[role=alert]').textContent"), "Write what needs doing.");
    assert.equal(await focus(page), "new-title");
    await page.type("x"); await page.key("Backspace");
    assert.equal(await page.eval("document.querySelector('[role=alert]')"), null);

    // The job keeps the focus when it moves, and says where it went.
    await page.eval(`document.getElementById("done-${added.id}").focus()`);
    await page.key("Alt+ArrowUp"); await page.key("Alt+ArrowUp");
    assert.equal(await focus(page), `done-${added.id}`);
    assert.match(await note(page), /^One place up: Fit the anode$/);
    assert.deepEqual(await list(page), ["Scrape the keel", "Paint <b>twice</b> & wait", "Fit the anode", "Grease the seacocks", "Bend on the mainsail"]);
    await page.key("Alt+ArrowDown");
    await saved(page);
    assert.deepEqual(await titles(), await list(page));

    // The next job gets the focus of one that was ticked off.
    await page.key(" ");
    assert.equal(await focus(page), "done-4");
    assert.deepEqual(await list(page, ".wet"), ["Fit the anode", "Book the crane", "Order paint"]);
    await page.key(" ");
    assert.equal(await focus(page), "done-3");
    await page.eval("document.getElementById('done-4').focus()"); await page.key(" ");
    await saved(page);
    assert.deepEqual((await titles(true)).sort(), ["Book the crane", "Fit the anode", "Order paint"]);

    // Change it, leave it, change it.
    await page.eval("document.getElementById('edit-3').focus()"); await page.key("Enter");
    assert.equal(await focus(page), "edit-title");
    await page.type("Never"); await page.key("Escape");
    assert.equal(await focus(page), "edit-3");
    await page.key("Enter"); await page.type("Grease every seacock"); await page.key("Tab"); await page.type("Chidi"); await page.key("Enter");
    assert.equal(await focus(page), "edit-3");
    await saved(page);
    const changed = (await board()).jobs.find((j) => j.id === 3);
    assert.deepEqual([changed.title, changed.who, changed.done], ["Grease every seacock", "Chidi", false]);
    await page.key("Enter"); await page.key("Backspace"); await page.key("Enter");
    assert.equal(await page.eval("document.querySelector('.edit [role=alert]').textContent"), "Write what needs doing.");
    await page.key("Escape");

    const before = (await board()).jobs;
    await page.eval("document.getElementById('remove-2').focus()"); await page.key("Enter");
    assert.equal(await focus(page), "remove-3");
    assert.match(await note(page), /^Removed: Paint <b>twice<\/b> & wait$/);
    await saved(page);
    assert.equal((await board()).jobs.length, before.length - 1);
    await page.click(".note button");
    await saved(page);
    assert.deepEqual((await board()).jobs, before);
    return page;
  },

  async mouse() {
    const page = await pageWith();
    await ready(page);
    const before = await list(page);
    await page.click("#down-1");
    assert.deepEqual((await list(page)).slice(0, 2), [before[1], before[0]]);
    await page.click("#up-1");
    await page.click("#up-1");
    assert.match(await note(page), /^Already the first: /);
    await page.click("#done-1"); await page.click("#done-1");
    assert.deepEqual(await list(page), before);
    // A label is part of its box.
    await page.click('label[for="done-1"]'); assert.deepEqual(await list(page), before.slice(1));
    await page.click('label[for="done-1"]'); assert.deepEqual(await list(page), before);

    // Dragging, forwards and back: the job goes to the far side of the one it is dropped on.
    const drag = (from, to) => page.call((from, to) => {
      const at = (id) => document.getElementById(`done-${id}`).closest("li"), data = new DataTransfer();
      const send = (id, type) => at(id).dispatchEvent(new DragEvent(type, { bubbles: true, cancelable: true, dataTransfer: data }));
      const a = at(from);
      send(from, "dragstart"); send(to, "dragenter");
      const allowed = !send(to, "dragover");
      return new Promise((r) => requestAnimationFrame(() => requestAnimationFrame(() => {
        const mark = at(to).className; send(to, "drop"); a.dispatchEvent(new DragEvent("dragend", { bubbles: true, dataTransfer: data }));
        requestAnimationFrame(() => requestAnimationFrame(() => r([allowed, mark, at(to).className])));
      })));
    }, from, to);
    assert.deepEqual(await drag(1, 3), [true, "job after", "job"]);
    assert.deepEqual(await list(page), [before[1], before[2], before[0], before[3]]);
    assert.deepEqual(await drag(1, 2), [true, "job before", "job"]);
    assert.deepEqual(await list(page), before);
    await drag(2, 2);
    await saved(page);
    assert.deepEqual(await titles(), before);
    return page;
  },

  async filter() {
    const page = await pageWith();
    await ready(page);
    await page.click("#find"); await page.type("PAINT");
    assert.deepEqual([await list(page), await list(page, ".wet")], [["Paint <b>twice</b> & wait"], ["Order paint"]]);
    assert.equal(await page.eval("location.search"), "?find=PAINT");
    await page.eval("(() => { const e = document.getElementById('whose'); e.value = 'Ada'; e.dispatchEvent(new Event('change', { bubbles: true })); })()"); await page.frame();
    assert.equal(await page.eval("location.search"), "?find=PAINT&who=Ada");
    assert.deepEqual([await list(page), await list(page, ".wet")], [[], ["Order paint"]]);
    // The number is the place among all jobs, and moving goes past the ones that are not shown.
    await page.goto(server.url + "?find=e+the");
    await page.until("performance.getEntriesByType('resource').some((e) => e.name.includes('/api/jobs'))");
    assert.deepEqual(await page.eval("[...document.querySelectorAll('.place')].map((e) => e.textContent)"), ["1", "3"]);
    await page.click("#up-3");
    assert.deepEqual(await list(page), ["Grease the seacocks", "Scrape the keel"]);
    await saved(page);
    assert.deepEqual((await titles()).slice(0, 3), ["Grease the seacocks", "Scrape the keel", "Paint <b>twice</b> & wait"]);
    await page.click("#down-3");
    await saved(page);
    assert.deepEqual((await titles()).slice(0, 3), ["Scrape the keel", "Grease the seacocks", "Paint <b>twice</b> & wait"]);
    // An address chosen by hand shows the same, also when nothing is like that.
    await page.goto(server.url + "?find=zzz&who=Zoe");
    assert.equal(await page.eval("document.getElementById('find').value + document.getElementById('whose').value"), "zzzZoe");
    await page.until("(document.querySelector('.dry > button')?.click(), document.getElementById('find').value === '')");
    await page.frame();
    assert.equal(await page.eval("location.search"), "");
    assert.equal((await list(page)).length, (await titles()).length);
    return page;
  },

  // Two people at once, and a server that comes and goes.
  async together() {
    const [a, b] = [await pageWith(), await pageWith()];
    await ready(a); await ready(b);
    await a.click("#new-title"); await a.type("From the other side"); await a.key("Enter");
    await b.until("document.querySelector('.dry').textContent.includes('From the other side')");
    const id = (await board()).jobs.find((j) => j.title === "From the other side").id;
    await b.click(`#done-${id}`);
    await a.until("document.querySelector('.wet').textContent.includes('From the other side')");

    const { port } = server;
    await stop();
    await a.click("#new-title"); await a.type("Written offline"); await a.key("Enter"); await a.key("Alt+ArrowUp");
    await a.click("#done-1");
    await a.until("document.querySelector('.state.failing')");
    assert.match(await a.eval("document.querySelector('.state').textContent"), /^2 changes are not saved yet/);
    await b.until("document.querySelector('.state.failing')");
    // The page is loaded again before they are sent: they were kept.
    await a.goto("about:blank");
    await start(port);
    await a.goto(server.url);
    await a.until("document.querySelector('.dry').textContent.includes('Written offline')");
    await saved(a); await saved(b);
    const jobs = (await board()).jobs;
    assert.equal(jobs.filter((j) => j.title === "Written offline").length, 1);
    assert.equal(jobs.find((j) => j.id === 1).done, true);
    await b.until("document.querySelector('.dry').textContent.includes('Written offline')");
    assert.equal(await a.eval("localStorage.length"), 0);
    for (const p of [a, b]) p.errors = p.errors.filter((e) => !/ERR_CONNECTION_REFUSED|ERR_CONNECTION_RESET|ERR_EMPTY/.test(e));
    assert.deepEqual(b.errors, []);
    return a;
  },

  // A change that the server refuses is taken back, and the page says why.
  async refused() {
    await stop();
    save(Array.from({ length: 999 }, (_, i) => job(i + 1, `job ${i}`)));
    await start();
    const page = await pageWith();
    await ready(page);
    await page.click("#new-title"); await page.type("One too many");
    const { version } = await board();
    // The page does not know of this one yet.
    assert.equal((await tell({ do: "add", job: job(5000, "the last one"), before: 0 })).status, 200);
    await page.key("Enter");
    await page.until("document.body.textContent.includes('There is no room for more jobs')");
    await page.until("document.querySelector('.dry').textContent.includes('the last one')");
    const jobs = (await board()).jobs;
    assert.deepEqual([jobs.length, jobs.at(-1).title, version], [1000, "the last one", 1]);
    assert.equal(await page.eval("[...document.querySelectorAll('.job > label')].some((e) => e.textContent === 'One too many')"), false);
    page.errors = page.errors.filter((e) => !/422/.test(e));
    return page;
  },

  // Names, roles and order of what can be used; colours that can be read; room on a small screen.
  async access() {
    const page = await pageWith();
    await ready(page);
    const seen = await page.roles();
    if (!seen) console.error("skipping: the accessibility tree is read over the protocol of a Chromium");
    else {
    const of = (role) => seen.filter((n) => n.role === role);
    for (const role of ["button", "checkbox", "textbox", "searchbox", "combobox", "form", "search", "region", "main", "banner", "heading", "list", "listitem", "status"])
      for (const n of of(role)) if (!["form", "listitem", "list", "status", "main", "banner", "search"].includes(role)) assert.ok(n.name.trim(), `a ${role} without a name`);
    assert.deepEqual(of("heading").map((n) => [n.level, n.name]), [[1, "Before we launch"], [2, "To do"], [2, "Done"]]);
    assert.deepEqual(of("region").map((n) => n.name), ["To do", "Done"]);
    assert.deepEqual([of("main").length, of("search").length, of("list").length, of("listitem").length, of("status").length], [1, 1, 2, 6, 2]);
    assert.deepEqual(of("textbox").map((n) => n.name), ["What needs doing?", "Who does it?"]);
    assert.deepEqual([...of("searchbox"), ...of("combobox")].map((n) => n.name), ["Find a job", "Whose jobs"]);
    assert.equal(new Set(of("button").map((n) => n.name)).size, of("button").length, "two buttons with one name");
    assert.equal(of("checkbox").length, 6);
    }
    assert.equal(await page.eval("document.documentElement.lang"), "en");
    assert.equal(await page.eval("(() => { const ids = [...document.querySelectorAll('[id]')].map((e) => e.id); return ids.length === new Set(ids).size; })()"), true);

    // Tab goes through everything in the order of the document, and each place can be seen.
    await page.eval("document.activeElement.blur()");
    const all = await page.eval("[...document.querySelectorAll('#app :is(button, input, select, a)')].length");
    let last = -1;
    for (let i = 0; i < all; i++) {
      await page.key("Tab");
      const [at, ring, x, y, bottom] = await page.eval(`(() => { const e = document.activeElement, r = e.getBoundingClientRect(); return [[...document.querySelectorAll("#app :is(button, input, select, a)")].indexOf(e), getComputedStyle(e).outlineStyle, r.x, r.y, r.bottom]; })()`);
      assert.ok(at > last, `${at} after ${last}`);
      last = at;
      assert.equal(ring, "solid");
      assert.ok(x >= 0 && y >= -1 && bottom <= 901, `the focus is at ${x}, ${y}`);
    }
    assert.equal(last, all - 1);
    assert.deepEqual(page.errors, []);

    let shown;
    for (const scheme of ["light", "dark"]) for (const [width, height] of [[1280, 900], [768, 1024], [390, 844], [320, 640]]) {
      if (width === 1280) {
        if (shown) assert.deepEqual(shown.errors, []);
        shown = await pageWith("/", { "prefers-color-scheme": scheme });
        await ready(shown);
        assert.equal(await shown.eval("matchMedia('(prefers-color-scheme: dark)').matches"), scheme === "dark");
      }
      await shown.size(width, height);
      await shown.click("#edit-2"); await shown.click("#remove-5");
      await saved(shown);
      const found = await shown.eval(`(() => {
        const bad = [];
        if (document.documentElement.scrollWidth > innerWidth) bad.push("wider than the window: " + document.documentElement.scrollWidth);
        const rgb = (s) => { const v = s.match(/[\\d.]+/g).map(Number); return v.length > 3 ? v : [...v, 1]; };
        const light = (c) => { const [r, g, b] = c.map((v) => { v /= 255; return v <= 0.03928 ? v / 12.92 : ((v + 0.055) / 1.055) ** 2.4; }); return 0.2126 * r + 0.7152 * g + 0.0722 * b; };
        const behind = (e) => { for (; e; e = e.parentElement) { const c = rgb(getComputedStyle(e).backgroundColor); if (c[3] === 1) return c; } return [255, 255, 255, 1]; };
        for (const e of document.querySelectorAll("#app *")) {
          const own = [...e.childNodes].some((n) => n.nodeType === 3 && n.data.trim()) || (e.localName === "input" && e.type !== "checkbox") || e.localName === "path";
          const r = e.getBoundingClientRect();
          if (!own || !r.width || r.width === 1) continue;
          const [a, b] = [light(rgb(getComputedStyle(e)[e.localName === "path" ? "stroke" : "color"])), light(behind(e))].sort((x, y) => y - x);
          if ((a + 0.05) / (b + 0.05) < 4.5) bad.push(e.localName + "." + e.className + " " + e.textContent.slice(0, 20) + " has the contrast " + (a + 0.05) / (b + 0.05));
        }
        for (const e of document.querySelectorAll("#app :is(button, input, select)")) { const r = e.getBoundingClientRect(); if (r.width < 21.9 || r.height < 21.9) bad.push(e.id + " is " + r.width + " by " + r.height); }
        return bad;
      })()`);
      assert.deepEqual(found, [], `${scheme}, ${width} wide`);
      if (process.env.VOW_SCREENSHOTS) writeFileSync(join(process.env.VOW_SCREENSHOTS, `webapp-${scheme}-${width}.png`), await shown.screenshot(width < 600));
      await shown.click(".note button");
      await shown.click(".edit button[type=button]");
      await saved(shown);
    }
    return shown;
  },
};

const only = process.env.VOW_ONLY?.split(",");
for (const [name, run] of Object.entries(parts)) {
  if (only && !only.includes(name)) continue;
  save(JOBS);
  await start();
  console.error("part", name);
  const page = await run();
  assert.deepEqual(page.errors, [], name);
  for (const p of open.splice(0)) await p.close();
  await stop();
}
await browser.close();
