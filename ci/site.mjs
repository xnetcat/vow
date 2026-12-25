// Opens the pages of the site in a browser, for ci/site.py: `node ci/site.mjs ADDRESS [--shots DIR] [--part NAME] < PAGES`, where PAGES
// is a JSON list of addresses under ADDRESS. The parts: `views` shows each page at the width of a phone, a tablet and a desk, light and
// dark; `programs` runs the programs in the documents; `start` uses each demonstration of the start page; `play` the playground and
// all its examples; `light` measures what the first view loads and whether anything moves; `hostile` opens links with markup in them.
// A line `FAIL ..` for everything that is wrong; exit status 1 when there is one.
import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { deflateRawSync, gzipSync } from "node:zlib";
import { Browser } from "../crates/cli/tests/browser/cdp.mjs";

const { values: { shots, part }, positionals: [address] } = parseArgs({ allowPositionals: true, options: { shots: { type: "string" }, part: { type: "string" } } });
const pages = JSON.parse(readFileSync(0, "utf8"));
// The widest one changes only pages whose layout is not that of the documents.
const widths = (place) => (/^docs\/.+/.test(place) ? [390, 768, 1440] : [390, 768, 1440, 1920]);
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

/** What is wrong. With SITE_LIVE=1 each thing is also shown at once. */
const wrong = new (class extends Set { add(why) { if (process.env.SITE_LIVE && !this.has(why)) console.error(`${Math.round(performance.now() / 1000)} s: ${why}`); return super.add(why); } })();
const compiler = (await fetch(`${address}compiler/play.js`)).ok;
const browser = await Browser.start(mkdtempSync(join(fileURLToPath(new URL("../target/tmp/", import.meta.url)), "browser-")));

async function look(tab, place, width) {
  const at = `/${place} at ${width}`;
  tab.errors.length = 0;
  await tab.size(width, width < 600 ? 844 : 900);
  await tab.goto(address + place);
  await tab.eval("document.fonts.ready.then(() => 0)");
  for (const theme of ["light", "dark"]) {
    await tab.call((to) => { if (document.documentElement.dataset.theme !== to) document.querySelector(".theme").click(); }, theme);
    await tab.frame();
    if ((await tab.eval("document.documentElement.dataset.theme")) !== theme) wrong.add(`${at}: the theme cannot be switched`);
    for (const why of await tab.call(faint)) wrong.add(`${at}, ${theme}: ${why}`);
    const over = await tab.call(wide);
    if (over) wrong.add(`${at}, ${theme}: ${over}`);
    if (shots) {
      const name = (place || "start").replace(/\/$/, "").replace(/\.html$/, "").replace(/\//g, "-");
      writeFileSync(join(shots, `${name}-${width}-${theme}.png`), await tab.screenshot());
    }
  }
  // The browser itself writes a line for the status 404, which one address is meant to have, and the compiler when the site
  // was built without it.
  const meant = (e) => /404/.test(e) && (place.includes("no/such") || (!compiler && e.includes("compiler/play.js")));
  for (const e of tab.errors) if (!meant(e)) wrong.add(`${at}: ${e.split("\n")[0]}`);
}

// ----- What a reader does -----

/** The theme changes as soon as something listens for that, before anything has been laid out. A slow machine does it by itself. */
async function early(tab) {
  const source = "const add = window.addEventListener; window.addEventListener = function (name, ...more) { add.call(window, name, ...more); if (name === 'vow-theme') queueMicrotask(() => dispatchEvent(new Event(name))); };";
  await tab.send("Page.addScriptToEvaluateOnNewDocument", { source });
  for (const place of ["", "play/", "docs/types.html", "docs/no/such/page.html"]) {
    tab.errors.length = 0;
    await tab.goto(address + place);
    await tab.frame();
    for (const e of tab.errors) if (!/404/.test(e)) wrong.add(`/${place}, when the theme changes early: ${e.split("\n")[0]}`);
  }
}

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
        while (walk.nextNode()) if (!walk.currentNode.parentElement.closest(".note")) for (const c of walk.currentNode.data) if (c.trim() && c !== "\u200b") out.push([c, /\bt-(.)/.exec(walk.currentNode.parentElement.className)?.[1] ?? ""]);
        return out;
      };
      const old = colours();
      const go = p.querySelector(".go");
      go.click();
      const end = Date.now() + 40000;
      while (go.disabled && Date.now() < end) await new Promise((r) => setTimeout(r, 10));
      const now = colours(), other = [];
      now.forEach(([c, kind], k) => { if (kind !== old[k]?.[1]) { if (other.at(-1)?.k === k - 1) { other.at(-1).word += c; other.at(-1).k = k; } else other.push({ k, word: `${old[k]?.[1] || "-"}${kind || "-"} ${c}` }); } });
      return { letters: now.filter(([, kind]) => kind).length, other: other.map((o) => o.word), use, broken: state === "broken", kept: p.dataset.state === "kept", text, before, after: said(), notes: [...p.querySelectorAll(".editor .note [data-code]")].map((a) => a.dataset.code), says: p.querySelector(".acts p").textContent };
    }, i);
    const what = `/${place}: the program "${r.text.split("\n").find((l) => l && !/^import/.test(l))?.slice(0, 50)}"`;
    letters.all += r.letters;
    for (const word of r.other) { letters.other += word.length - 3; letters.where.push(`/${place}: ${word}`); }
    // The messages that stood below the program now stand at their lines.
    const codes = [...r.before.matchAll(/^prog\.vow:.*?\b(E\d{4})\]/gm)].map((m) => m[1]).join();
    if (r.broken) { if (r.kept || !codes || r.notes.join() !== codes) wrong.add(`${what} has the notes ${r.notes.join() || "of no error"}, not ${codes}`); }
    else if (!r.kept) wrong.add(`${what} does not check in the page: ${r.after.slice(0, 200)}`);
    else if (r.use === "run" && r.after !== r.before) wrong.add(`${what} prints ${JSON.stringify(r.after.slice(0, 120))} in the page, not ${JSON.stringify(r.before.slice(0, 120))}; it says: ${r.says}`);
  }
  return count;
}

// ----- The start page -----

const WAIT = 40000; // a slow machine compiles several programs at once
const text = (sel) => `(document.querySelector(${JSON.stringify(sel)})?.textContent ?? "")`;
/** Scrolls through the page, so that each demonstration begins. */
const wake = (tab) => tab.eval("(async () => { for (let y = 0; y < document.documentElement.scrollHeight; y += 400) { scrollTo(0, y); await new Promise((r) => setTimeout(r, 60)); } scrollTo(0, 0); })()");
const set = (tab, sel, value) => tab.call((sel, value) => { const e = document.querySelector(sel); e.value = value; e.dispatchEvent(new Event(e.tagName === "SELECT" ? "change" : "input", { bubbles: true })); }, sel, value);

/** Uses each demonstration, and compares what it says before the compiler is there with what the compiler says. */
async function start(tab) {
  const until = async (what, expression) => { try { await tab.until(expression, WAIT); return true; } catch { wrong.add(`/: ${what}: ${(await tab.eval(expression.match(/^\/.*\/s?\.test\((.*)\)$/s)?.[1] ?? "''")).toString().slice(0, 160)}`); return false; } };
  const first = () => tab.eval("Object.fromEntries([['index', '#index .note'], ['errors', '#errors .note'], ['shrink', '#shrink .side'], ['model', '#model .steps']].map(([k, s]) => [k, document.querySelector(s)?.textContent ?? '']))");
  await tab.size(1440, 900);
  await tab.send("Network.enable");
  await tab.send("Network.setBlockedURLs", { urls: ["*/compiler/*"] });
  await tab.goto(address);
  await wake(tab);
  await tab.until("document.querySelector('#index .note') && document.querySelector('#errors .note') && document.querySelector('#shrink .side h3') && document.querySelector('#model .steps li')");
  const before = await first();
  await tab.send("Network.setBlockedURLs", { urls: [] });
  tab.errors.length = 0;
  await tab.goto(address);
  await wake(tab);
  await until("the compiler says nothing about the first program", `/^Checked/.test(document.querySelector("#errors .verdict").title)`);
  await tab.eval("new Promise((r) => setTimeout(r, 300))");
  const after = await first();
  for (const k of ["index", "errors"]) if (before[k] !== after[k]) wrong.add(`/: #${k} says "${before[k]}" before the compiler is there, which says "${after[k]}"`);

  await tab.click('#index [data-op="<"]');
  await until("#index does not run the repaired loop", `/^Prints 40/.test(${text("#index .side h3")})`);
  await tab.click("#index .count button:last-child");
  await until("#index does not run with nine places", `/^Prints 45/.test(${text("#index .side h3")})`);
  await tab.click("#index .bar .do");
  await until("#index does not pull the rope", `/^Thread it again/.test(${text("#index .bar .do")})`);
  for (const id of await tab.eval("[...document.querySelectorAll('#errors [data-file]')].map((b) => b.dataset.file)")) {
    const early = await tab.eval(`(() => { document.querySelector('#errors [data-file="${id}"]').click(); return !document.querySelector("#errors .do").disabled; })()`);
    if (early) wrong.add(`/: #errors ${id} can be repaired before its text is there`);
    // The first tab is chosen already, and the text stands there with its note.
    await tab.until("!document.querySelector('#errors .do').disabled", WAIT);
    if (!(await until(`#errors ${id} has no note at its place`, `/./.test(${text("#errors .note")})`))) continue;
    if ((await tab.eval(`${text("#errors .others")}.length`)) < 20) wrong.add(`/: #errors ${id} does not show the other languages`);
    await tab.click("#errors .do");
    await until(`#errors ${id} is not repaired`, `/^Compiled/.test(${text("#errors .verdict")})`);
  }
  await set(tab, "#types input", 13);
  await until("#types takes a thirteenth month", `/^Not compiled/.test(${text("#types .out")})`);
  await set(tab, "#types input", 12);
  await until("#types does not run", `/^Prints 4/.test(${text("#types .out")})`);
  await set(tab, "#effects input", 20);
  await until("#effects does not follow the fake clock", `/^Prints good afternoon/.test(${text("#effects .out")})`);
  await tab.click("#effects [data-clock=own]");
  await until("#effects does not ask the clock of the system", `/^Prints good/.test(${text("#effects .out")})`);

  await tab.click("#shrink [data-kind=good]");
  await until("#shrink fails when it is repaired", `/passes/.test(${text("#shrink .side")})`);
  await tab.click("#shrink [data-kind=bad]");
  await until("#shrink finds no list", `/fails/.test(${text("#shrink .side")})`);
  await tab.click("#model [data-ask=safe]");
  await until("#model finds nobody who is eaten", `/ 1 step/.test(${text("#model .side h3")})`);
  await tab.click("#model [data-ask=over]");
  await until("#model does not get everybody over", `/ 7 steps/.test(${text("#model .side h3")})`);
  const real = await first();
  for (const k of ["shrink", "model"]) if (before[k] !== real[k]) wrong.add(`/: #${k} shows "${before[k].slice(0, 200)}" at first, and "${real[k].slice(0, 200)}" when it has run`);

  await until("#page is not made", `/Book a seat/.test(${text("#page .shown")})`);
  const taken = () => tab.eval("document.querySelectorAll('#page .taken').length"), was = await taken();
  await tab.click("#page .shown button");
  if ((await taken()) !== was + 1) wrong.add("/: #page does not book a seat");
  await tab.click("#page [data-kind=without]");
  await until("#page compiles without its check", `/^Not compiled/.test(${text("#page .says")})`);
  await until("#size does not build all programs", `/^(.*? kB){8}\\s*$/s.test(${text("#size tbody")})`);
  await tab.eval("[...document.querySelectorAll('#derive .tabs button')].find((b) => b.textContent === 'json').click()");
  await until("#derive does not write what is asked for", `/to_json/.test(${text("#derive pre")})`);
  const caption = await tab.eval(text("#speed figcaption"));
  // The page has this text from the start, so that nothing below it moves.
  if (!(await tab.eval(`fetch(location.pathname).then((r) => r.text()).then((t) => t.includes("<figcaption>" + ${text("#speed figcaption")} + "</figcaption>") && t.includes("<option>" + ${text("#speed option")} + "</option>"))`))) wrong.add(`/: #speed has another text at first than "${caption}"`);
  await tab.click("#speed [data-on=wasm]");
  if ((await tab.eval(text("#speed figcaption"))) === caption) wrong.add("/: #speed shows the same for another machine");
  await set(tab, "#speed select", await tab.eval("document.querySelector('#speed select').options[1].text"));
  await until("#speed does not show one program", `/^The program /.test(${text("#speed figcaption")})`);

  // Threads need headers that this server does not send either: the page gets them from its service worker, and is loaded again.
  const loaded = tab.once("Page.loadEventFired", () => true, WAIT);
  await tab.click("#race .do");
  await loaded;
  await until("#race does not run after the page was loaded again", `/had it after/.test(${text("#race .hint")})`);
  if (!(await tab.eval("crossOriginIsolated"))) wrong.add("/: the service worker does not add its headers");
  await tab.eval("document.querySelector('#threads').scrollIntoView()");
  await until("#threads does not begin", "!!document.querySelector('#threads .do') && !document.querySelector('#threads .do').disabled");
  await tab.click("#threads .do");
  await until("#threads does not count to the end", `/148,?933/.test(${text("#threads .hint")})`);

  // A program that was changed goes to the playground as it is.
  await wake(tab);
  await tab.until(`/Month/.test(${text("#types pre")}) && !!document.querySelector("#types textarea")`, WAIT);
  await set(tab, "#types input", 2);
  const there = tab.once("Page.loadEventFired", () => true, WAIT);
  await tab.click("#types .open");
  await there;
  await tab.until("/Month\\.month\\(2\\)/.test(document.querySelector('.write textarea')?.value)", WAIT).catch(() => wrong.add("/: a changed program does not get to the playground"));
  for (const e of tab.errors) wrong.add(`/, in use: ${e.split("\n")[0]}`);
}

// ----- The playground -----

const STATE = ".state p";
const ended = `/Ran |The page is|is not run|Stopped|nothing to run|It has threads|It was not/.test(${text(STATE)})`;

/** Opens an example: it is refused if the list says so, and else it shows something. */
async function example(tab, e) {
  const at = `/play/#x=${e.id}`, end = async () => { try { await tab.until(ended, WAIT); } catch { wrong.add(`${at}: does not end: ${await tab.eval(text(STATE))}`); } };
  tab.errors.length = 0;
  await tab.size(1440, 900);
  await tab.goto("about:blank");
  await tab.goto(`${address}play/#x=${e.id}`);
  await end();
  if (/It has threads/.test(await tab.eval(text(STATE)))) {
    const loaded = tab.once("Page.loadEventFired", () => true, WAIT);
    await tab.click(".threads");
    try { await loaded; } catch { return wrong.add(`${at}: is not loaded again: ${await tab.eval(`${text(STATE)} + " " + JSON.stringify([crossOriginIsolated, sessionStorage])`)}`); }
    await end();
  }
  const r = await tab.eval(`({ state: ${text(STATE)}, wrong: document.querySelector(".state p").classList.contains("wrong"), out: ${text(".printed")}, errors: document.querySelectorAll(".printed .errors").length, page: document.querySelector(".view").hidden ? "" : ${text(".view")}, notes: document.querySelectorAll(".write .note").length, about: ${text(".about")} })`);
  if (r.wrong !== e.wrong || (e.wrong ? !r.notes : !(r.out || r.page) || r.errors)) wrong.add(`${at}: ${JSON.stringify(r).slice(0, 400)}`);
  if (!r.about.startsWith(e.name)) wrong.add(`${at}: is not named`);
  for (const why of tab.errors) wrong.add(`${at}: ${why.split("\n")[0]}`);
}

/** Writes as somebody would: with the keyboard, in several files, and through a link. */
async function play(tab) {
  const say = (why) => wrong.add(`/play/: ${why}`), state = () => tab.eval(text(STATE)), value = () => tab.eval("document.querySelector('.write textarea').value");
  const until = async (what, expression) => { try { await tab.until(expression, WAIT); } catch { say(`${what}; it says: ${await state()}`); } };
  const insert = (s) => tab.send("Input.insertText", { text: s });
  await tab.size(1440, 900);
  await tab.goto(`${address}play/#x=percent`);
  await until("the first example does not run", ended);
  await tab.eval("(() => { const f = document.querySelector('.write textarea'); f.focus(); f.select(); document.execCommand('delete'); })()");
  await until("an empty program has no hint", "!document.querySelector('.nothing').hidden");

  await insert("proc main() {");
  await tab.key("Enter");
  await tab.type("print_li");
  await until("no completion for print_li", "/print_line/.test(document.querySelector('.offers:not([hidden]) [aria-selected=true]')?.textContent)");
  await tab.key("Enter");
  await insert('("a <b>")\n}\n');
  if ((await value()) !== 'proc main() {\n  print_line("a <b>")\n}\n') say(`typing gives ${JSON.stringify(await value())}`);
  await until("what is typed does not run by itself", `${text(".printed")} === "a <b>\\n"`);

  // Somebody types on and accepts before the list has followed, as on a slow machine: what was typed belongs to the word.
  for (const [more, line] of [["li", "print_line"], ["zz", "print_zz\n  "]]) {
    await tab.eval("(() => { const f = document.querySelector('.write textarea'); f.focus(); f.select(); document.execCommand('delete'); })()");
    await insert("proc main() {\n  ");
    await tab.type("print_");
    await until("no completion for print_", "document.querySelector('.offers:not([hidden]) [aria-selected=true]')");
    await tab.eval("(() => { while (!/print_line/.test(document.querySelector('.offers [aria-selected=true]').textContent)) press('ArrowDown'); function press(key) { document.querySelector('.write textarea').dispatchEvent(new KeyboardEvent('keydown', { key, bubbles: true, cancelable: true })); } })()");
    await tab.eval(`(() => { const f = document.querySelector('.write textarea'); document.execCommand('insertText', false, '${more}'); f.dispatchEvent(new KeyboardEvent('keydown', { key: 'Enter', bubbles: true, cancelable: true })); })()`);
    if ((await value()) !== `proc main() {\n  ${line}`) say(`accepting after "print_${more}" gives ${JSON.stringify(await value())}`);
  }

  // The numbers of a mistake stand in the text, below their line.
  await tab.eval("(() => { const f = document.querySelector('.write textarea'); f.focus(); f.select(); })()");
  await insert("import \"part.vow\";\nproc main() { print_line(third(9)) }\n");
  await until("a missing file is no error", `/part.vow/.test(${text(".write .note")})`);
  await tab.click(".files .add");
  await tab.type("part");
  await tab.key("Enter");
  await insert("fn third(n: i64) -> i64 { i64.div(n, n - 3) }\n");
  await until("a second file does not take part", `/n - 3/.test(${text(".write .note .goal")}) && /n = 3/.test(${text(".write .note .values")})`);
  await tab.eval("(() => { const f = document.querySelector('.write textarea'); f.focus(); f.select(); })()");
  await insert("fn third(n:i64)->i64{i64.div(n,3)}\n");
  await until("two files do not run", `${text(".printed")} === "3\\n"`);
  await tab.key("Ctrl+s");
  await until("Ctrl S does not format", "document.querySelector('.write textarea').value === 'fn third(n: i64) -> i64 { i64.div(n, 3) }\\n'");

  for (const [id, want] of [["long", /as vow expand prints it|long form already/], ["wasm", /[\d,]+bytes[\s\S]*Code/], ["proofs", /!= 0|== 0|none/]]) {
    await tab.click(`#t-${id}`);
    await until(`the tab ${id} has ${JSON.stringify((await tab.eval(text(`#${id}`))).slice(0, 80))} at first, and not what it should`, `${want}.test(${text(`#${id}`)})`);
  }
  await tab.click("#t-out");
  await tab.key("ArrowRight");
  if ((await tab.eval("document.activeElement.id")) !== "t-proofs") say("the arrows do not move between the tabs");

  // A link has all files, and runs only when it is asked to.
  await tab.eval("document.querySelector('.share').click()");
  await until("the link is not in the address", "location.hash.startsWith('#p=')");
  await tab.eval("new Promise((r) => setTimeout(r, 700))");
  const link = await tab.eval("location.href");
  await tab.goto("about:blank");
  await tab.goto(link);
  await until("a program from a link does not say how to start it", `/Press Run/.test(${text(STATE)})`);
  if (await tab.eval(text(".printed"))) say("a program from a link runs by itself");
  if ((await tab.eval("[...document.querySelectorAll('.files [data-file]')].map((b) => b.dataset.file).join()")) !== "main.vow,part.vow") say("a link loses a file");
  await tab.eval("document.querySelector('.write textarea').focus()");
  await tab.key("Ctrl+Enter");
  await until("Ctrl Enter does not run", `${text(".printed")} === "3\\n"`);

  // A file that is removed can be taken back.
  await tab.click(".files [data-file='part.vow']");
  await tab.click(".files .off");
  await until("a missing file is no error", `/is not run/.test(${text(STATE)})`);
  await tab.click(".files .back");
  await until("a removed file does not come back", `/Ran /.test(${text(STATE)})`);

  // On a phone Run leads to the output, and an error from there to its line.
  await tab.size(390, 844);
  await tab.goto("about:blank");
  await tab.goto(`${address}play/#x=sum`);
  await tab.until(ended, WAIT);
  if (await tab.eval("[...document.querySelectorAll('.files button, .views button, .rail button')].some((b) => { const r = b.getBoundingClientRect(), x = r.x + r.width / 2; return x < innerWidth && !b.contains(document.elementFromPoint(x, r.y + r.height / 2)) })")) say("on a phone something lies over the buttons");
  await tab.click(".go");
  await until("Run does not show the output", "document.body.dataset.show === 'out'");
  await tab.until("!document.querySelector('.go').disabled", WAIT);
  await tab.click(".state p button");
  if ((await tab.eval("document.body.dataset.show + getSelection().toString().length")).slice(0, 4) !== "code") say("the line of an error is not shown");
}

// ----- How much it loads, and whether it stands still -----

async function light(tab) {
  await tab.media({ "prefers-reduced-motion": "no-preference", "prefers-color-scheme": "dark" });
  for (const place of ["", "docs/", "docs/types.html", "play/"]) for (const width of [390, 1440]) {
    await tab.size(width, width < 600 ? 844 : 900);
    await tab.goto("about:blank");
    await tab.goto(address + place);
    if ((await tab.eval("document.documentElement.dataset.theme")) !== "dark") wrong.add(`/${place}: does not follow the dark setting`);
    // All that is asked for without scrolling, but the compiler: text compressed, as GitHub Pages sends it. What the browser says about
    // sizes leaves out what it had already.
    await tab.eval("new Promise((r) => setTimeout(r, 1200))");
    const asked = await tab.eval("[location.href, ...performance.getEntriesByType('resource').map((e) => e.name)].map((a) => a.replace(/#.*/, ''))");
    let bytes = 0;
    for (const url of new Set(asked.filter((a) => a.startsWith(address) && !a.includes("/compiler/")))) {
      const body = Buffer.from(await (await fetch(url)).arrayBuffer());
      bytes += /\.(woff2|png)$/.test(url) ? body.length : gzipSync(body).length;
    }
    if (bytes < 50e3) wrong.add(`/${place} at ${width}: only ${bytes} bytes were counted, and the fonts are more than that`);
    if (bytes > 150e3) wrong.add(`/${place} at ${width}: the first view loads ${bytes} bytes`);
    if (width === 1440) console.log(`/${place}: ${(bytes / 1000).toFixed(0)} kB for the first view, compressed`);
    if (!place) await wake(tab);
    await tab.eval("new Promise((r) => setTimeout(r, 1500))");
    const moved = await tab.eval("new Promise((done) => { let all = []; const see = new PerformanceObserver((l) => { all.push(...l.getEntries()); }); see.observe({ type: 'layout-shift', buffered: true }); setTimeout(() => done({ sum: all.reduce((n, e) => n + (e.hadRecentInput ? 0 : e.value), 0), what: all.flatMap((e) => e.sources.map((s) => { const n = s.node; return `${n?.nodeName ?? '?'}.${n?.className ?? ''}#${n?.closest?.('[id]')?.id ?? ''}`; })).slice(0, 5).join(' ') }), 100); })");
    if (moved.sum > 0.02) wrong.add(`/${place} at ${width}: the layout moves by ${moved.sum.toFixed(3)}: ${moved.what}`);
  }
}

/** The sections are as high before their demonstrations begin as after, so that nothing moves under the reader. */
async function heights(tab) {
  await tab.send("Network.enable");
  for (const width of [390, 768, 1440]) {
    const high = () => tab.eval("Object.fromEntries([...document.querySelectorAll('main section')].map((s) => [s.id, Math.round(s.getBoundingClientRect().height)]))");
    await tab.size(width, 900);
    await tab.send("Network.setBlockedURLs", { urls: ["*/demos/*", "*/compiler/*"] });
    await tab.goto(address);
    await tab.eval("document.fonts.ready.then(() => 0)");
    const before = await high();
    await tab.send("Network.setBlockedURLs", { urls: [] });
    await tab.goto(address);
    await wake(tab);
    await tab.until(`/ kB/.test(${text("#page .says")}) && /stands for/.test(${text("#derive .hint")}) && !!document.querySelector("#index .note") && !!document.querySelector("#errors .note")`, WAIT);
    const after = await high();
    for (const id in before) if (Math.abs(before[id] - after[id]) > 3) wrong.add(`/ at ${width}: #${id} is ${before[id]} high at first and ${after[id]} later`);
  }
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
    await tab.until("document.querySelector('.state .wrong')");
    const r = await tab.eval("({ tags: document.querySelectorAll('main img, main script').length, broken: window.broken ?? 0, text: document.querySelector('.write textarea').value })");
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
  await tab.until("document.querySelector('.about b') && /The page is/.test(document.querySelector('.state p').textContent)", WAIT);
}

if (shots) mkdirSync(shots, { recursive: true });
const todo = pages.flatMap((p) => widths(p).map((w) => [p, w]));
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
  const alone = async (name, f) => { if (!part || part === name) await f(await browser.page()); };
  const examples = compiler ? await (await fetch(`${address}data/examples.json`)).json() : [];
  const all = examples.length, two = Array.from({ length: 2 }, () => alone("play", async (tab) => { for (let e; (e = examples.shift()); ) await example(tab, e); }));
  await Promise.all([...tabs, alone("views", search), alone("views", early), alone("light", light), ...(compiler ? [alone("light", heights)] : []), ...(compiler ? [alone("start", start), alone("play", play), alone("hostile", hostile), ...two] : [])]);
  if (compiler && (!part || part === "play")) console.log(`${all} examples of the playground`);
} finally {
  await browser.close();
}
if (letters.all) console.log(`${letters.all} coloured letters in programs, ${letters.other} get another colour from the compiler in the page`);
if (process.env.SITE_COLOURS) for (const w of letters.where) console.log(w);
if (letters.other * 100 > letters.all) wrong.add("the compiler in the page colours more than one letter in a hundred differently from site/press/paint.vow; SITE_COLOURS=1 shows them");
for (const w of [...wrong].sort()) console.log(`FAIL ${w}`);
console.log(`${count} views of ${pages.length} pages, light and dark${compiler ? `; ${ran} programs run or checked in their pages` : ""}`);
process.exitCode = wrong.size ? 1 : 0;
