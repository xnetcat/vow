// prose.vow: text with signs for headings, lists and emphasis is written with the keys, the bar and the mouse, and shown.
//   node prose.mjs SITE DIR
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { createServer } from "node:http";
import { join } from "node:path";

const [, , SITE, DIR] = process.argv;
if (!findBrowser()) {
  console.error("skipping: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}
const KINDS = { js: "text/javascript", wasm: "application/wasm", html: "text/html; charset=utf-8" };
const asked = [];
const server = createServer((q, r) => {
  asked.push(q.url);
  const path = join(SITE, q.url === "/" ? "/index.html" : q.url);
  if (!existsSync(path)) { r.writeHead(404); r.end(); return; }
  r.writeHead(200, { "content-type": KINDS[path.split(".").pop()] });
  r.end(readFileSync(path));
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const browser = await Browser.start(join(DIR, "browser"));
setTimeout(() => { console.error("this took too long"); process.exit(1); }, 100000).unref();
try {
  const page = await browser.page(), here = `http://127.0.0.1:${server.address().port}`;
  await page.goto(here);
  await page.until("document.querySelector('#notes')");
  const field = "document.querySelector('#notes')";
  /** Puts a text into the field, in which what is between two `|` is chosen; one `|` is the cursor. */
  const put = (marked) => fill(...marked.split("|"));
  const fill = async (...parts) => {
    const text = parts.join(""), from = parts[0].length, to = parts.length > 2 ? from + parts[1].length : from;
    await page.eval(`(() => { const e = ${field}; e.focus(); e.value = ${JSON.stringify(text)}; e.dispatchEvent(new Event("input", { bubbles: true })); e.setSelectionRange(${from}, ${to}); })()`);
    await page.frame();
  };
  const now = () => page.eval(`(() => { const e = ${field}, a = e.selectionStart, b = e.selectionEnd, t = e.value; return document.activeElement !== e ? "no focus" : t.slice(0, a) + "|" + (a < b ? t.slice(a, b) + "|" : "") + t.slice(b); })()`);
  const press = async (name) => {
    await page.eval(`void ([...document.querySelectorAll("[role=toolbar] button")].find((b) => b.innerText === ${JSON.stringify(name)}).id = "tool-${name}")`);
    await page.click(`#tool-${name}`);
    await page.frame();
  };
  const step = async (before, name, after) => {
    await put(before);
    if (name.includes("+")) { await page.key(name); await page.frame(); } else await press(name);
    assert.equal(await now(), after, `${name} for ${JSON.stringify(before)}`);
  };

  // Who listens to the page is told what these are.
  const tree = await page.roles(), node = (role, name) => tree.find((n) => n.role === role && n.name === name);
  if (!tree) console.error("skipping: the accessibility tree is read over the protocol of a Chromium");
  else {
    assert.equal(node("textbox", "Notes").description, "Markdown works here.");
    assert.ok(node("toolbar", "Format: Notes"));
    for (const name of ["Bold", "Italic", "Heading", "List", "Link"]) assert.ok(node("button", name), name);
  }

  // Words: there and back, one in the other, and never a sign next to a gap.
  await step("a |word| b", "Bold", "a **|word|** b");
  await step("a **|word|** b", "Bold", "a |word| b");
  await step("a |**word**| b", "Bold", "a |word| b");
  await step("a **|word|** b", "Italic", "a ***|word|*** b");
  await step("a ***|word|*** b", "Bold", "a *|word|* b");
  await step("a ***|word|*** b", "Ctrl+i", "a **|word|** b");
  await step("a| word |b", "Ctrl+b", "a **|word|** b");
  await step("a |b", "Bold", "a **|**b");
  await step("a **|**b", "Bold", "a |b");
  await step("|", "Italic", "*|*");
  await step("|é🙂|", "Bold", "**|é🙂|**");
  await step("|  |", "Bold", "  **|**");
  // Words that have the sign already lose theirs for that of the whole, and stars that do not belong together stay apart.
  await step("|**a** and **b**|", "Ctrl+b", "**|a and b|**");
  await step("|**a** and **b**|", "Italic", "***|a** and **b|***");
  await step("|*a* and *b*|", "Italic", "*|a and b|*");
  await step("**one |two| three**", "Bold", "**one** |two| **three**");
  await step("|a *b* c|", "Bold", "**|a *b* c|**");
  // Each paragraph and each entry has its own, and the signs before them stay.
  await step("|one\n\ntwo|", "Bold", "**|one**\n\n**two|**");
  await step("**|one**\n\n**two|**", "Bold", "|one\n\ntwo|");
  await step("|- one\n- [ ] two\n# three|", "Bold", "- **|one**\n- [ ] **two**\n# **three|**");
  await step("|one\ntwo|", "Italic", "*|one\ntwo|*");
  // A piece of code is marked as a whole; what Markdown cannot say is left as it is.
  await step("x `a|*|b` y", "Bold", "x **|`a*b`|** y");
  await step("a| b.|c", "Bold", "a| b.|c");
  // Lines: all of those that are touched.
  await step("one\nt|wo\nthree", "Heading", "one\n## t|wo\nthree");
  await step("one\n## t|wo\nthree", "Heading", "one\nt|wo\nthree");
  await step("# t|wo", "Heading", "t|wo");
  await step("#| two", "Heading", "|two");
  await step("|", "List", "- |");
  await step("- |", "List", "|");
  await step("a\n|b\n\nc\n|d", "List", "a\n|- b\n\n- c|\nd");
  await step("a\n|- b\n\n- c|\nd", "List", "a\n|b\n\nc|\nd");
  await step("|- b\nc|", "List", "|- b\n- c|");
  await step("|1. b\n2. c|", "List", "|b\nc|");
  await step("a\n|", "List", "a\n- |");
  // A link: the address is chosen, or the place for its words.
  await step("see |here| now", "Link", "see [here](|https://|) now");
  await step("see |", "Link", "see [|](https://)");
  // In a link, or in its address, it takes the link away. A picture, a piece of code and what stands beside are none.
  await step("see [here](|https://|) now", "Link", "see |here| now");
  await step("[|word|](https://a.example) b", "Link", "|word| b");
  await step("[a](b) |[one *two*](https://a.example)|", "Link", "[a](b) |one *two*|");
  await step("[wo|rd](b)", "Link", "|word|");
  await step("|[a](b) c|", "Link", "[[a](b) c](|https://|)");
  await step("[a](b)|", "Link", "[a](b)[|](https://)");
  await step("![|a|](b)", "Link", "![[a](|https://|)](b)");
  await step("`[|a|](b)`", "Link", "`[[a](|https://|)](b)`");
  // A long paragraph takes no longer for each star, side by side and one in another.
  for (const [text, what] of [["*a* ".repeat(50000), "pairs"], ["*a **b ".repeat(24000) + "c** d* ".repeat(24000), "nested"]]) {
    await put(`|word| ${text}`);
    // The click only asks for it: the time goes on until the text is another.
    const start = Date.now();
    await page.eval(`[...document.querySelectorAll("button")].find((b) => b.innerText === "Bold").click()`);
    await page.until(`${field}.value.startsWith("**word** ")`, 60000);
    const time = Date.now() - start;
    assert.ok(time < 10000, `${what}: ${time} ms`);
  }

  // It can be undone, and typing goes on where the cursor is.
  await put("");
  await page.type("ab");
  await page.eval(`${field}.select()`);
  await page.key("Ctrl+b");
  assert.equal(await now(), "**|ab|**");
  await page.type("cd");
  assert.equal(await now(), "**cd|**");
  await page.until("document.querySelector('#shown [role=paragraph] div')?.textContent === 'cd'");
  for (let n = 0; n < 4 && (await page.eval(`${field}.value`)) !== "ab"; n++) await page.key("Ctrl+z");
  assert.equal(await page.eval(`${field}.value`), "ab");
  await page.until("document.querySelector('#shown').innerText.trim() === 'ab'");

  await put("|**a** and **b**\n\ntwo|");
  await page.key("Ctrl+b");
  await page.until("[...document.querySelectorAll('#shown [role=paragraph]')].map((e) => e.innerText).join() === 'a and b,two'");
  assert.deepEqual(await page.eval("[...document.querySelectorAll('#shown [role=paragraph] div')].map((e) => [e.innerText, getComputedStyle(e).fontWeight])"), [["a and b", "700"], ["two", "700"]]);

  // Without the mouse: Shift+Tab goes from the field to the bar, the arrows go along in it, Tab goes back.
  await put("|x|");
  await page.key("Shift+Tab");
  const focus = () => page.eval("document.activeElement.innerText || document.activeElement.id");
  assert.equal(await focus(), "Link", "Tab stops once in the bar, where it was used last");
  await page.key("Home");
  assert.equal(await focus(), "Bold");
  await page.key("ArrowRight");
  assert.equal(await focus(), "Italic");
  await page.key("Tab");
  assert.equal(await page.eval("document.activeElement.id"), "notes");
  await page.key("Shift+Tab");
  assert.equal(await focus(), "Italic");
  await page.key("Enter");
  await page.frame();
  assert.equal(await now(), "*|x|*");

  // What is shown is made of the text and of nothing in it.
  const until = (what) => page.until(`(() => { const all = (s) => [...document.querySelectorAll("#shown " + s)]; return ${what}; })()`);
  await fill("# One\n\n### Three\n\n- a\n  - b\n- [x] c\n\n4. d\n5. e\n\n| L | R |\n|---|--:|\n| 1 | 2 |\n\n[ok](https://a.example/?q=1&r=2) [mail](mailto:a@b.example) `<b>`\n");
  await until("all('a').length === 2");
  assert.deepEqual(await page.eval("[...document.querySelectorAll('#shown h1, #shown h3, #shown a')].map((e) => [e.localName, e.innerText, e.getAttribute('href')])"),
    [["h1", "One", null], ["h3", "Three", null], ["a", "ok", "https://a.example/?q=1&r=2"], ["a", "mail", "mailto:a@b.example"]]);
  if (tree) {
    const roles = async () => { const now = await page.roles(); return ["list", "listitem", "columnheader", "cell"].map((role) => now.filter((n) => n.role === role).length).join(); };
    // The browser makes that tree a little after the page.
    let told = await roles();
    for (const end = Date.now() + 5000; told !== "3,5,2,2" && Date.now() < end; told = await roles()) await page.frame();
    assert.equal(told, "3,5,2,2", "lists, their entries, names of columns and cells");
  }
  const top = (text) => page.eval(`(() => { const w = document.createTreeWalker(document.querySelector("#shown"), 4); while (w.nextNode()) if (w.currentNode.data === ${JSON.stringify(text)}) { const r = document.createRange(); r.selectNode(w.currentNode); return r.getBoundingClientRect().top; } })()`);
  assert.ok(Math.abs((await top("•")) - (await top("a"))) < 3, "the point stands next to the first line of its entry");

  const n = asked.length;
  await fill([
    "<img src=/bad onerror=window.bad=1> <script>window.bad=1</script>", "", "<iframe src=/bad></iframe>", "",
    "![x](/bad) ![y](//127.0.0.1/bad)", "",
    "[a](javascript:window.bad=1) [b](JaVaScRiPt:window.bad=1) [c](java&#115;cript:window.bad=1) [d](<java\tscript:window.bad=1>) [e](data:text/html,x) [f](vbscript:x)",
    "[g](&#1;javascript:window.bad=1) <javascript:window.bad=1>", "[h]", "", "[h]: javascript:window.bad=1", "", "```\"><img src=/bad>", "<img src=/bad onerror=window.bad=1>", "```", "", "end",
  ].join("\n"));
  await until("document.querySelector('#shown').innerText.trim().endsWith('end')");
  assert.deepEqual(await page.eval("[...document.querySelectorAll('#shown a')].map((e) => e.outerHTML)"), []);
  assert.deepEqual(await page.eval("[...document.querySelectorAll('#shown img, #shown script, #shown iframe, #shown [onerror]')].length"), 0);
  assert.equal(await page.eval("window.bad"), undefined);
  assert.equal(asked.length, n, "nothing is loaded for a text");

  // Deep and long ones.
  await fill(">".repeat(3000) + " deep");
  await fill("*".repeat(5000) + "a" + "_".repeat(5000) + "[".repeat(3000));
  await fill(`${"- x\n".repeat(400)}\nend`);
  await until("document.querySelector('#shown').innerText.trim().endsWith('end')");
  // A field that is gone or cannot be written in is a failure that the program hears of.
  await page.eval(`${field}.readOnly = true`);
  await press("Bold");
  await page.until("document.querySelector('[role=status]').innerText.includes('no such field')");
  assert.deepEqual(page.errors ?? [], []);
} finally {
  await browser.close();
  server.close();
}
