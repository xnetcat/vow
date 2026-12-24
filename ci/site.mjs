// Opens the pages of the site in a browser, for ci/site.py: `node ci/site.mjs ADDRESS [--shots DIR] [--part views|programs|hostile] < PAGES`,
// where PAGES is a JSON list of addresses under ADDRESS. Each page is shown at the width of a phone and of a desk, by day and
// under the lamp. A line `FAIL ..` for everything that is wrong; exit status 1 when there is one.
import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { deflateRawSync } from "node:zlib";
import { Browser } from "../crates/cli/tests/browser/cdp.mjs";

const { values: { shots, part }, positionals: [address] } = parseArgs({ allowPositionals: true, options: { shots: { type: "string" }, part: { type: "string" } } });
const pages = JSON.parse(readFileSync(0, "utf8"));
const WIDTHS = [390, 1440];
const TABS = Math.max(2, Math.min(8, availableParallelism() - 1));

// ----- What is asked in the page -----

/** What is wider than the screen, if the page can be moved sideways. */
function wide() {
  const root = document.documentElement;
  const room = root.clientWidth;
  if (root.scrollWidth <= room) return null;
  const scrolls = (e) => e && e !== document.body && (getComputedStyle(e).overflowX !== "visible" || scrolls(e.parentElement));
  const out = [...document.body.querySelectorAll("*")].filter((e) => e.getBoundingClientRect().right > room + 0.5 && !scrolls(e.parentElement));
  const e = out.at(-1);
  return `${root.scrollWidth} pixels wide${e ? `, because of <${e.tagName.toLowerCase()} class="${e.className}"> ${e.textContent.trim().slice(0, 60)}` : ""}`;
}

/** Texts whose colour is too close to what is behind them: at least 4.5 to 1, for large ones 3 to 1. */
function faint() {
  const pen = new OffscreenCanvas(1, 1).getContext("2d", { willReadFrequently: true });
  const known = new Map();
  const rgba = (colour) => {
    if (!known.has(colour)) {
      pen.clearRect(0, 0, 1, 1);
      pen.fillStyle = colour;
      pen.fillRect(0, 0, 1, 1);
      known.set(colour, [...pen.getImageData(0, 0, 1, 1).data].map((v) => v / 255));
    }
    return known.get(colour);
  };
  const over = (a, b) => [0, 1, 2].map((i) => a[i] * a[3] + b[i] * (1 - a[3]));
  const light = (c) => c.map((v) => (v <= 0.04045 ? v / 12.92 : ((v + 0.055) / 1.055) ** 2.4)).reduce((s, v, i) => s + v * [0.2126, 0.7152, 0.0722][i], 0);
  const behind = (e) => {
    if (!e) return [1, 1, 1];
    const c = rgba(getComputedStyle(e).backgroundColor);
    return c[3] === 1 ? c.slice(0, 3) : over(c, behind(e.parentElement));
  };
  const found = new Set();
  const walk = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT);
  while (walk.nextNode()) {
    const e = walk.currentNode.parentElement, text = walk.currentNode.data.trim();
    if (!text || !e.checkVisibility({ opacityProperty: true, visibilityProperty: true }) || e.closest("svg, script, style, [aria-hidden=true]")) continue;
    const s = getComputedStyle(e), back = behind(e);
    const [a, b] = [light(over(rgba(s.color), back)), light(back)].sort((x, y) => y - x);
    const size = parseFloat(s.fontSize), least = size >= 24 || (size >= 18.66 && +s.fontWeight >= 700) ? 3 : 4.5;
    const ratio = (a + 0.05) / (b + 0.05);
    if (ratio < least - 0.01) found.add(`${ratio.toFixed(2)} to 1 for ${s.color} in <${e.tagName.toLowerCase()} class="${e.className}">: ${text.slice(0, 30)}`);
  }
  return [...found];
}

// ----- One page -----

const wrong = new Set();
const compiler = (await fetch(`${address}compiler/play.js`)).ok;
const browser = await Browser.start(mkdtempSync(join(fileURLToPath(new URL("../target/tmp/", import.meta.url)), "browser-")));

async function look(tab, place, width) {
  const at = `/${place} at ${width}`;
  tab.errors.length = 0;
  await tab.size(width, width < 600 ? 844 : 900);
  await tab.goto(address + place);
  await tab.eval("document.fonts.ready.then(() => 0)");
  for (const lamp of [false, true]) {
    await tab.call((on) => { if (on !== (document.documentElement.dataset.lamp === "on")) document.querySelector(".lamp")?.click(); }, lamp);
    // The lamp takes a moment to light up; what is measured is what stays.
    await tab.frame();
    await tab.eval("(() => { for (const a of document.getAnimations()) { try { a.finish() } catch {} } })()");
    const mode = lamp ? "under the lamp" : "by day";
    if ((await tab.eval("document.documentElement.dataset.lamp === 'on'")) !== lamp) wrong.add(`${at}: the lamp cannot be switched`);
    for (const why of await tab.call(faint)) wrong.add(`${at}, ${mode}: ${why}`);
    const over = await tab.call(wide);
    if (over) wrong.add(`${at}, ${mode}: ${over}`);
    if (shots) {
      const name = (place || "start").replace(/\/$/, "").replace(/\.html$/, "").replace(/\//g, "-");
      writeFileSync(join(shots, `${name}-${width}-${lamp ? "lamp" : "day"}.png`), await tab.screenshot());
    }
  }
  // The browser itself writes a line for the status 404, which one address is meant to have, and the compiler when the site
  // was built without it.
  const meant = (e) => /404/.test(e) && (place.includes("no/such") || (!compiler && e.includes("compiler/play.js")));
  for (const e of tab.errors) if (!meant(e)) wrong.add(`${at}: ${e.split("\n")[0]}`);
}

// ----- What a reader does -----

async function search(tab) {
  await tab.size(1440, 900);
  await tab.goto(`${address}docs/types.html`);
  await tab.key("/");
  await tab.until("document.querySelector('.search').open");
  await tab.type("E2035");
  await tab.until("document.querySelector('.search li a')");
  const first = await tab.eval("document.querySelector('.search li a').href");
  if (!first.endsWith("docs/errors.html#E2035")) wrong.add(`the search for E2035 finds ${first} first`);
  const loaded = tab.once("Page.loadEventFired");
  await tab.key("Enter");
  await loaded;
  const seen = await tab.eval("(() => { const e = document.getElementById('E2035'); return !!e && e.getBoundingClientRect().top < innerHeight })()");
  if (!seen) wrong.add("the search does not lead to the place it names");
}

/** Presses Run or Check at each program of a page. What comes out has to be what the page showed before. */
/** How many letters of programs have a colour, and how many get another one when the compiler paints the program again. */
const letters = { all: 0, other: 0, where: [] };
async function programs(tab, place) {
  await tab.size(1440, 900);
  await tab.goto(address + place);
  const count = await tab.eval("document.querySelectorAll('.program:not([data-use=copy])').length");
  if (count) await tab.until("document.querySelectorAll('.program .go').length === document.querySelectorAll('.program:not([data-use=copy])').length");
  for (let i = 0; i < count; i++) {
    const r = await tab.call(async (i) => {
      const p = document.querySelectorAll(".program:not([data-use=copy])")[i];
      const { use, state } = p.dataset;
      const text = p.querySelector("pre").textContent.trimEnd();
      const said = () => [...(p.querySelector(".answer pre")?.childNodes ?? [])].filter((n) => n.className !== "errors").map((n) => n.textContent).join("").trimEnd();
      const before = said();
      // The colour of each letter that is no gap.
      const colours = () => {
        const walk = document.createTreeWalker(p.querySelector("pre"), NodeFilter.SHOW_TEXT), out = [];
        while (walk.nextNode()) for (const c of walk.currentNode.data) if (c.trim()) out.push([c, /\bt-(.)/.exec(walk.currentNode.parentElement.className)?.[1] ?? ""]);
        return out;
      };
      const old = colours();
      const go = p.querySelector(".go");
      go.click();
      const end = Date.now() + 40000;
      while (go.disabled && Date.now() < end) await new Promise((r) => setTimeout(r, 10));
      const now = colours(), other = [];
      now.forEach(([c, kind], k) => { if (kind !== old[k]?.[1]) { if (other.at(-1)?.k === k - 1) { other.at(-1).word += c; other.at(-1).k = k; } else other.push({ k, word: `${old[k]?.[1] || "-"}${kind || "-"} ${c}` }); } });
      return { letters: now.filter(([, kind]) => kind).length, other: other.map((o) => o.word), use, broken: state === "broken", kept: p.dataset.state === "kept", text, before, after: said(), says: p.querySelector(".acts p").textContent };
    }, i);
    const what = `/${place}: the program "${r.text.split("\n").find((l) => l && !/^import/.test(l))?.slice(0, 50)}"`;
    letters.all += r.letters;
    for (const word of r.other) { letters.other += word.length - 3; letters.where.push(`/${place}: ${word}`); }
    // The page names the file `main.vow`, the message in the text `prog.vow`.
    if (r.broken) { if (r.kept || r.after.replaceAll("main.vow", "prog.vow") !== r.before) wrong.add(`${what} is told: ${r.after.slice(0, 200)}`); }
    else if (!r.kept) wrong.add(`${what} does not check in the page: ${r.after.slice(0, 200)}`);
    else if (r.use === "run" && r.after !== r.before) wrong.add(`${what} prints ${JSON.stringify(r.after.slice(0, 120))} in the page, not ${JSON.stringify(r.before.slice(0, 120))}; it says: ${r.says}`);
  }
  return count;
}

/** Programs with markup in their names, literals and errors, which a link can bring along: none of it may become a part of
 * the page. And if it did, the policy of the page would not let it run. */
async function hostile(tab) {
  const img = (n) => `<img src=x onerror=window.broken=${n}>`;
  const texts = [
    `fn g(ref s: Str) -> i64 decreases 0 { 3 }\nfn f(ref a: Array(i64, 8)) -> i64 { Array.get(i64, 8, a, g("${img(1)}")) }\n`,
    `fn f() -> i64 { "${img(2)}" }\n`,
    `proc main() -> i64 { foo${img(3)} }\n`,
    `type ${img(4)} { a }\n`,
    `import "${img(5)}";\n`,
  ];
  for (const text of texts) {
    await tab.goto("about:blank");
    await tab.goto(`${address}play/#p=${deflateRawSync(text).toString("base64url")}`);
    await tab.until("document.querySelector('.word').textContent.includes('broken')");
    const r = await tab.eval("({ tags: document.querySelectorAll('img, .verdict script, .found script').length, broken: window.broken ?? 0, text: document.querySelector('.field, .editor textarea').value })");
    if (r.tags || r.broken || r.text !== text) wrong.add(`/play/: a program becomes a part of the page: ${JSON.stringify(r)}`);
  }
  for (const place of ["", "play/", "docs/types.html", "no/such/page"]) {
    await tab.goto(address + place);
    const ran = await tab.eval("new Promise((done) => { window.ran = false; const e = document.createElement('div'); document.body.append(e); e.innerHTML = '<img src=\"data:,\" onerror=\"window.ran = true\">'; const s = document.createElement('script'); s.textContent = 'window.ran = true'; e.append(s); setTimeout(() => done(window.ran), 200); })");
    if (ran) wrong.add(`/${place}: a script that is written into the page runs`);
  }
  // A link of a kilobyte that unpacks to a megabyte and more.
  await tab.goto("about:blank");
  await tab.goto(`${address}play/#p=${deflateRawSync("a".repeat(3 << 20)).toString("base64url")}`);
  await tab.until("document.querySelector('.word').textContent.includes('kept')");
}

if (shots) mkdirSync(shots, { recursive: true });
const todo = pages.flatMap((p) => WIDTHS.map((w) => [p, w]));
const count = todo.length;
const lively = compiler ? pages.filter((p) => /^docs\/.*\.html$/.test(p) && !p.includes("no/such")) : [];
let ran = 0;
try {
  const tabs = Array.from({ length: TABS }, async () => {
    const tab = await browser.page();
    await tab.media({ "prefers-reduced-motion": "reduce", "prefers-color-scheme": "light" });
    for (let next; (next = todo.shift()); ) if (!part || part === "views") await look(tab, ...next);
    for (let next; (!part || part === "programs") && (next = lively.shift()); ) { const n = await programs(tab, next); ran += n; }
  });
  const others = async () => {
    await search(await browser.page());
    if (compiler && (!part || part === "hostile")) await hostile(await browser.page());
  };
  await Promise.all([...tabs, others()]);
} finally {
  await browser.close();
}
if (letters.all) console.log(`${letters.all} coloured letters in programs, ${letters.other} get another colour from the compiler in the page`);
if (process.env.SITE_COLOURS) for (const w of letters.where) console.log(w);
if (letters.other * 100 > letters.all) wrong.add("the compiler in the page colours more than one letter in a hundred differently from site/press/paint.vow; SITE_COLOURS=1 shows them");
for (const w of [...wrong].sort()) console.log(`FAIL ${w}`);
console.log(`${count} views of ${pages.length} pages, by day and under the lamp${compiler ? `; ${ran} programs run or checked in their pages` : ""}`);
process.exitCode = wrong.size ? 1 : 0;
