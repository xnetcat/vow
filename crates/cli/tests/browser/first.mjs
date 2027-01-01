// The first picture of a page of controls from a server (`dom.first`, `site.page_styled`), and the program that takes it over.
//   node first.mjs PROGRAM SITE EXAMPLES DIR
// PROGRAM, SITE: first.vow, built for this machine and as a page. EXAMPLES: a directory with the same two, `NAME.server` and `NAME.site`, for each page of examples/ui.
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync, readdirSync } from "node:fs";
import { createServer } from "node:http";
import { join } from "node:path";
import { inflateSync } from "node:zlib";

const [, , PROGRAM, SITE, EXAMPLES, DIR] = process.argv;
const EMPTY = { words: "Berths", address: "/", picture: "data:image/gif;base64,R0lGODlhAQABAAAAACw=", typed: "", heard: 0, asked: false, more: false, secret: "", found: "" };

/** What a server answers: the policy, and the page. */
function answer(program, args) {
  const out = execFileSync(program, args, { encoding: "utf8" }), end = out.indexOf("\n");
  return { policy: out.slice(0, end), body: out.slice(end + 1) };
}
const first = (shown, data = shown, width = 1000, css = "") =>
  answer(PROGRAM, [SITE, JSON.stringify({ ...EMPTY, ...shown }), JSON.stringify({ ...EMPTY, ...data }), String(width), css]);

// ----- As text -----

{
  const hostile = `</style></title><script>window.bad = 1</script><img src=x onerror="window.bad=1">'"&`;
  const { policy, body } = first({ words: hostile, typed: hostile, address: "javascript:window.bad=1", picture: "javascript:window.bad=1", asked: true });
  assert.equal(body.split("<script").length, 3, "the program and its data, and no other script");
  // The state for the browser has the address as text.
  assert.ok(!body.includes("<img src=x") && !body.split('<script type="application/json"')[0].includes("javascript:"), body);
  assert.equal(body.split("</style>").length, 2, "the style sheet ends once");
  assert.ok(!policy.includes("style-src 'self' 'unsafe-inline'") && /style-src 'self' 'sha256-[A-Za-z0-9+/]{43}='; /.test(policy), policy);
  const own = first({}, {}, 1000, "p{color:red}</style><script>window.bad = 1</script>").body;
  assert.ok(own.includes(`p{color:red}<\\/style><script>window.bad = 1<\\/script></style>`), own.slice(0, 900));
}

if (!findBrowser()) {
  console.error("skipping the browser: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}

// ----- In a browser -----

const KINDS = { js: "text/javascript", css: "text/css", wasm: "application/wasm" };
let shown = null, site = SITE, held = null, waiting = [];
const server = createServer((q, r) => {
  const path = q.url.split("?")[0], file = join(site, path);
  if (path === "/") { r.writeHead(200, { "content-type": "text/html; charset=utf-8", "content-security-policy": shown.policy }); r.end(shown.body); return; }
  if (!existsSync(file)) { r.writeHead(404); r.end(); return; }
  const send = () => { r.writeHead(200, { "content-type": KINDS[path.split(".").pop()] }); r.end(readFileSync(file)); };
  if (held && path.endsWith(".js")) waiting.push(send); else send();
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const browser = await Browser.start(DIR);
setTimeout(() => { console.error("this took too long"); process.exit(1); }, 200000).unref();

/** Opens the page and keeps its program back until `run`. */
async function open(made, { from = SITE, width = 1000, dark = false } = {}) {
  [shown, site, held, waiting] = [made, from, true, []];
  const page = await browser.page({ "prefers-reduced-motion": "reduce", "prefers-color-scheme": dark ? "dark" : "light" });
  await page.size(width, 800);
  // Firefox draws a grip in the corner of a `textarea` from a picture of its own, and in the first page of a new browser that can be late: it was
  // missing before the program ran, and there afterwards. Without it from the start: a style that comes later makes Chromium draw again.
  await page.beforeLoad("const s = new CSSStyleSheet(); s.replaceSync('textarea { resize: none !important }'); document.adoptedStyleSheets.push(s);");
  // The load event waits for the script, which is held.
  await page.begin(`http://127.0.0.1:${server.address().port}/`);
  await page.until("document.querySelector('#app')?.firstElementChild && document.querySelector('script[type=module]') && true");
  while (!waiting.length) await new Promise((r) => setTimeout(r, 10));
  page.run = async () => {
    held = null;
    for (const send of waiting.splice(0)) send();
    await page.until("!document.querySelector('style#vow-look')");
    await page.frame();
  };
  return page;
}

/** The lines of a PNG of 8 bits without interlace, as browsers write them, and the bytes of a pixel. */
function pixels(png) {
  const data = [];
  for (let at = 8; at < png.length; at += 12 + png.readUInt32BE(at)) {
    if (png.toString("latin1", at + 4, at + 8) === "IDAT") data.push(png.subarray(at + 8, at + 8 + png.readUInt32BE(at)));
  }
  const all = inflateSync(Buffer.concat(data)), wide = { 2: 3, 6: 4 }[png[25]], width = png.readUInt32BE(16) * wide, lines = [];
  for (let y = 0, above = Buffer.alloc(width); y < png.readUInt32BE(20); y++) {
    const kind = all[y * (width + 1)], line = Buffer.from(all.subarray(y * (width + 1) + 1, (y + 1) * (width + 1)));
    for (let x = 0; x < width; x++) {
      const a = x < wide ? 0 : line[x - wide], b = above[x], c = x < wide ? 0 : above[x - wide], p = a + b - c;
      const [far, high, both] = [Math.abs(p - a), Math.abs(p - b), Math.abs(p - c)];
      line[x] += [0, a, b, (a + b) >> 1, far <= high && far <= both ? a : high <= both ? b : c][kind];
    }
    lines.push(line);
    above = line;
  }
  return { lines, wide };
}

/** Where two pictures differ: how many pixels, in which rectangle, and the first of them in both. */
function difference(a, b) {
  const [one, two] = [pixels(a), pixels(b)];
  if (one.lines.length !== two.lines.length || one.lines[0].length !== two.lines[0].length) return "two sizes";
  let [n, left, right, top, bottom, said] = [0, Infinity, -1, Infinity, -1, ""];
  for (const [y, line] of one.lines.entries()) {
    for (let x = 0; x < line.length; x += one.wide) {
      const [p, q] = [line, two.lines[y]].map((l) => l.toString("hex", x, x + one.wide));
      if (p === q) continue;
      said ||= `${p} and ${q}`;
      [n, left, right, top, bottom] = [n + 1, Math.min(left, x / one.wide), Math.max(right, x / one.wide), Math.min(top, y), Math.max(bottom, y)];
    }
  }
  return n ? `${n} pixels from (${left}, ${top}) to (${right}, ${bottom}), the first is ${said}` : "only in how they are packed";
}

/** The page still looks as in `picture`. If not, this says where, and whether it goes on changing. */
async function looks(page, picture, name) {
  const now = await page.screenshot();
  if (picture.equals(now)) return;
  await new Promise((r) => setTimeout(r, 500));
  const later = await page.screenshot(), again = later.equals(now) ? "as the second" : later.equals(picture) ? "as the first" : difference(now, later);
  assert.fail(`${name}: the picture before the program runs is another one than after: ${difference(picture, now)}. Half a second later it is ${again}`);
}

/** The elements of the page, each as a line, without what only a running program can say. */
const tree = () => {
  const out = [];
  const walk = (e, deep) => {
    if (e.nodeType === 3) { out.push(" ".repeat(deep) + JSON.stringify(e.data)); return; }
    const names = [...e.attributes].map((a) => `${a.name}=${a.value}`).filter((a) => !/^(tabindex|style|popover|open|value)(=|$)/.test(a)).sort();
    if ("value" in e && e.localName !== "button") names.push(`shows ${JSON.stringify(e.value)}`);
    out.push(`${" ".repeat(deep)}${e.localName} ${names.join(" ").replace("role=gridcell", "role=cell").replace("role=grid", "role=table")}`);
    if (e.localName !== "textarea") for (const c of e.childNodes) walk(c, deep + 1);
  };
  walk(document.querySelector("#app").firstElementChild, 0);
  return out;
};
const kept = () => { const now = [...document.querySelectorAll("#app *")]; return [window.before.filter((e, i) => now[i] === e).length, now.length, window.changed]; };
/** Runs in the page before its program: what is there when that has drawn once, which is when the style sheet of the server goes. A table then measures how many lines fit. */
const watch = (tree, kept) => {
  window.before = [...document.querySelectorAll("#app *")];
  window.changed = 0;
  new MutationObserver((all, me) => {
    if (document.querySelector("style#vow-look")) return;
    me.disconnect();
    window.drawn = { tree: tree(), kept: kept() };
  }).observe(document.head, { childList: true });
  new MutationObserver((all) => { for (const m of all) window.changed += m.addedNodes.length + m.removedNodes.length; })
    .observe(document.querySelector("#app"), { childList: true, subtree: true, characterData: true });
};

function alike(now, before, name) {
  const other = now.map((l, i) => [before[i], l]).filter(([a, b]) => a !== b);
  assert.ok(now.length === before.length && !other.length, `${name}: ${before.length} and ${now.length} lines, ${JSON.stringify(other.slice(0, 5), null, 1)}`);
}

try {
  // Every control: the picture of the server looks like that of the program, and the program keeps every element.
  for (const name of readdirSync(EXAMPLES).filter((n) => n.endsWith(".server")).map((n) => n.slice(0, -7)).sort()) {
    const from = join(EXAMPLES, `${name}.site`), page = await open(answer(join(EXAMPLES, `${name}.server`), [from]), { from });
    await page.eval(`(${watch})(${tree}, ${kept})`);
    const [before, picture] = [await page.call(tree), await page.screenshot()];
    await page.run();
    const drawn = await page.eval("window.drawn");
    alike(drawn.tree, before, name);
    const [same, all, changed] = drawn.kept;
    assert.ok(all > 30 && same === all && changed === 0, `${name}: ${same} of ${all} elements kept, ${changed} came or went`);
    await looks(page, picture, name);
    assert.deepEqual(page.errors, [], name);
    await page.close();
  }

  // What is typed before the program runs stays, with the focus, and is told to the program.
  {
    const page = await open(first({ typed: "Ada" }));
    await page.eval(`(${watch})(${tree}, ${kept})`);
    await page.click("#name");
    await page.key("End");
    await page.type(" L");
    await page.run();
    assert.deepEqual(await page.eval("[document.activeElement.id, document.activeElement.value]"), ["name", "Ada L"]);
    await page.type("o");
    assert.deepEqual(await page.eval("[document.querySelector('#name').value, document.body.innerText.includes('2 heard')]"), ["Ada Lo", true]);
    assert.equal((await page.call(kept))[2], 0);
    await page.close();
  }

  // The server shows another state than the one that it gives, for another window: the program changes what is different and keeps the rest.
  for (const [was, is, from, width] of [
    [{ words: "Old", typed: "Ada", address: "/old", heard: 7 }, { words: "New", typed: "Bob", address: "/new", more: true, heard: 9 }, 1000, 500],
    [{ words: "New", typed: "Bob", more: true, asked: true }, { words: "Old" }, 500, 1000],
    [{}, { asked: true, words: "Sure?" }, 1000, 1000],
  ]) {
    const page = await open(first(was, is, from), { width }), right = first(is, is, width);
    await page.eval(`(${watch})(${tree}, ${kept})`);
    await page.run();
    const now = await page.call(tree), input = await page.eval("document.querySelector('#name').value");
    assert.equal(input, is.typed ?? "", "a value that nobody typed is the program's");
    const other = await open(right, { width });
    await other.run();
    alike(now, await other.call(tree), "corrected");
    const [stay, all] = await page.eval("[window.before.filter((e) => e.isConnected).length, window.before.length]");
    assert.ok(stay >= 8, `${stay} of ${all} elements stayed`);
    assert.equal(await page.eval("document.querySelector('dialog')?.matches(':modal') ?? false"), is.asked ?? false);
    assert.deepEqual([...page.errors, ...other.errors], []);
    await page.close();
    await other.close();
  }

  // The server drew a field more than this window has. What was typed into it is in no other field, and who types on does not type into another one.
  {
    const page = await open(first({}, {}, 1000), { width: 500 });
    await page.click("#secret");
    await page.type("hunter2");
    await page.run();
    const at = () => page.eval("[!!document.querySelector('#secret'), document.querySelector('#find').value, document.activeElement === document.body, document.body.innerText.includes('0 heard')]");
    assert.deepEqual(await at(), [false, "", true, true]);
    await page.type("x");
    assert.deepEqual(await at(), [false, "", true, true]);
    assert.ok(!(await page.eval("document.documentElement.outerHTML + [...document.querySelectorAll('input,textarea')].map((e) => e.value)")).includes("hunter2"));
    assert.deepEqual(page.errors, []);
    await page.close();
  }
  // What was typed into the other one stays in it, with the focus and what is chosen, although it stands somewhere else now; both ways.
  for (const [from, width] of [[1000, 500], [500, 1000], [1000, 1000]]) {
    const page = await open(first({}, {}, from), { width });
    await page.click("#find");
    await page.type("boats");
    await page.eval("void (window.field = document.querySelector('#find'), field.setSelectionRange(1, 3))");
    await page.run();
    assert.deepEqual(await page.eval("[document.querySelector('#find') === field, field.value, document.activeElement === field, field.selectionStart, field.selectionEnd, document.body.innerText.includes('1 heard')]"),
      [true, "boats", true, 1, 3, true], `${from} to ${width}`);
    assert.equal(await page.eval("document.querySelector('#secret')?.value ?? ''"), "");
    assert.deepEqual(page.errors, []);
    await page.close();
  }
  // The focus does not go from one button to another.
  {
    const page = await open(first({}, {}, 1000), { width: 500 });
    await page.eval("[...document.querySelectorAll('button')].find((b) => b.innerText === 'Delete').focus()");
    await page.run();
    assert.equal(await page.eval("document.activeElement === document.body"), true);
    await page.close();
  }

  // A dialog is not seen before the program can answer it.
  {
    const page = await open(first({ asked: true, words: "Sure?" }));
    assert.equal(await page.eval("document.querySelector('dialog').checkVisibility()"), false);
    await page.run();
    assert.deepEqual(await page.eval("[document.querySelector('dialog').matches(':modal'), document.querySelector('dialog').checkVisibility()]"), [true, true]);
    await page.click("dialog button");
    assert.equal(await page.eval("document.querySelector('dialog')"), null);
    await page.close();
  }

  // The colours for the dark come from the style sheet.
  {
    const page = await open(first({}), { dark: true }), picture = await page.screenshot();
    await page.run();
    await looks(page, picture, "in the dark");
    await page.close();
  }

  // Hostile text in every place, before and after the program runs; and a style sheet that the policy does not know does nothing.
  for (const words of [`</style><script>window.bad = 1</script><img src=x onerror="window.bad=1">`, `"><svg onload=window.bad=1>`, `\u2028<!--<script>`, "é😀\r\n\u0000x"]) {
    const page = await open(first({ words, typed: words, address: " java\tscript:window.bad=1", picture: "data:text/html,<script>window.bad=1</script>", asked: true }));
    const at = () => page.eval("[window.bad ?? 0, document.querySelectorAll('#app script, #app svg[onload], #app style, #app [onerror]').length, document.querySelector('#app a').protocol, document.querySelector('#app img').getAttribute('src'), document.querySelector('h1').textContent]");
    const before = await at();
    assert.deepEqual(before.slice(0, 4), [0, 0, "about:", "about:invalid#refused"], words);
    await page.call(() => { const s = document.createElement("style"); s.textContent = "h1{display:none!important}"; document.head.append(s); });
    assert.equal(await page.eval("document.querySelector('h1').checkVisibility()"), true);
    const clean = page.errors.filter((e) => !e.includes("Content Security Policy") && !e.includes("style-src"));
    await page.run();
    assert.deepEqual(await at(), before, words);
    assert.deepEqual(clean, []);
    await page.close();
  }
} finally {
  await browser.close();
  server.close();
}
