// The programs of examples/ui in a real browser, with the keyboard and the pointer.
//   node kit_apps.mjs PAGES DIR      PAGES has the directories gallery, board, mail and settings of `vow build --target web`
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { createServer } from "node:http";
import { existsSync, readFileSync, statSync } from "node:fs";
import { join, normalize } from "node:path";

if (!findBrowser()) {
  console.error("skipping: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}
const [pages, files] = process.argv.slice(2);
const types = { js: "text/javascript", wasm: "application/wasm", html: "text/html; charset=utf-8" };
// The strictest rules under which a page of WebAssembly runs: no style and no script in the text of the page.
const rules = "default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; style-src 'self'; img-src 'self' data:";
const server = createServer((req, res) => {
  const path = join(pages, normalize(decodeURIComponent(req.url.split("?")[0])));
  const file = existsSync(path) && statSync(path).isDirectory() ? join(path, "index.html") : path;
  if (!existsSync(file)) { res.writeHead(404); res.end(); return; }
  res.writeHead(200, { "content-type": types[file.split(".").pop()] ?? "application/octet-stream", "content-security-policy": rules });
  res.end(readFileSync(file));
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const browser = await Browser.start(files);
setTimeout(() => { console.error("this took too long"); process.exit(1); }, 100000).unref();

/** Opens the page `name` and gives what drives it. */
async function open(name, width = 1440, height = 900) {
  const p = await browser.page();
  await p.size(width, height, 1);
  await p.goto(`http://127.0.0.1:${server.address().port}/${name}/`);
  await p.until("document.querySelector('.vow > *') !== null");
  const frames = () => p.eval("new Promise((r) => requestAnimationFrame(() => requestAnimationFrame(() => r(0))))");
  const t = {
    p, frames,
    /** What has the focus: its role and its name. */
    who: () => p.eval(`(() => {
      const e = document.activeElement;
      if (e === document.body) return "body";
      return (e.getAttribute("role") ?? e.localName) + " " + (e.getAttribute("aria-label") ?? document.querySelector('label[for="' + e.id + '"]')?.textContent ?? e.textContent);
    })()`),
    async keys(list, expected) {
      for (const k of list.split(" ")) await p.key(k === "Space" ? " " : k);
      await frames();
      if (expected !== undefined) assert.equal(await t.who(), expected, `${name}: after ${list}`);
    },
    async is(expression, expected) { await frames(); assert.deepEqual(await p.eval(expression), expected, `${name}: ${expression}`); },
    mouse: (type, [x, y], buttons) => p.send("Input.dispatchMouseEvent", { type, x, y, button: "left", buttons, clickCount: 1 }),
    async end() { assert.deepEqual(p.errors, [], name); },
  };
  return t;
}

const tests = {
  async gallery() {
    const t = await open("gallery"), { p } = t;
    // A form that is wrong is not sent, and the focus goes to what is wrong.
    await p.eval(`document.querySelector('button[id="boat"], [aria-label^="Boat"]').focus()`);
    await t.keys("ArrowDown", "option Sailing boat");
    await t.keys("ArrowDown ArrowDown", "option Fishing boat");
    await t.keys("Enter", "button Boat: Fishing boat");
    await t.keys("Tab", "combobox Home port");
    await t.keys("e ArrowDown Enter");
    await t.is("document.activeElement.value", "Bogense");
    await t.keys("Tab", "button Arrival: Choose a day");
    await t.keys("Enter", "gridcell Wednesday, 17 June 2026");
    await t.keys("ArrowDown ArrowRight", "gridcell Thursday, 25 June 2026");
    await t.keys("PageDown", "gridcell Saturday, 25 July 2026");
    await t.keys("PageUp PageUp", "gridcell Monday, 25 May 2026");
    await t.keys("PageDown PageDown Enter", "button Arrival: 25 July 2026");
    await t.keys("Tab", "slider Length");
    const length = await p.eval("Number(document.activeElement.getAttribute('aria-valuenow'))");
    await t.keys("ArrowRight ArrowRight");
    await t.is("Number(document.activeElement.getAttribute('aria-valuenow'))", length + 2);
    // A layer above the page: Escape leads out, and the focus is where it was.
    await t.keys("Ctrl+k", "combobox What do you want to do?");
    await t.keys("Escape", "slider Length");
    await p.eval("document.querySelector('#more').focus()");
    await t.keys("Enter ArrowDown", "menuitem Berth");
    await t.keys("Escape", "button Sort by");
    await t.end();
  },
  async board() {
    const t = await open("board"), { p } = t;
    const lists = `[...document.querySelectorAll("ul")].map((l) => l.getAttribute("aria-label") + ": " + [...l.querySelectorAll("li")].map((i) => /^[A-Z][a-z]+/.exec(i.textContent)[0]).join(" "))`;
    const said = `[...document.querySelectorAll("[role=status]")].map((e) => e.textContent).join("")`;
    await t.is(lists, ["Out of the water: Aurora Dagny Cormorant", "Hull: Elida Frigg", "Paint: Gerda", "Ready to launch: Bettina"]);
    await t.keys("Tab Tab Shift+ArrowRight Shift+ArrowUp");
    await t.is(lists, ["Out of the water: Aurora Cormorant", "Hull: Elida Dagny Frigg", "Paint: Gerda", "Ready to launch: Bettina"]);
    await t.is(said, "Dagny is in the list Hull.");
    assert.match(await t.who(), /^li Dagny/);
    const at = (name) => p.eval(`(() => { const r = [...document.querySelectorAll("li")].find((e) => e.textContent.startsWith("${name}")).getBoundingClientRect(); return [r.x + r.width / 2, r.y + r.height / 2]; })()`);
    const drag = async (from, to, end) => {
      await t.mouse("mousePressed", from, 1);
      for (let i = 1; i <= 6; i++) { await t.mouse("mouseMoved", from.map((x, k) => x + ((to[k] - x) * i) / 6), 1); await t.frames(); }
      await end?.();
      await t.mouse("mouseReleased", to, 0);
      await t.frames();
    };
    // Escape ends a drag, and nothing has moved.
    await drag(await at("Gerda"), await at("Frigg"), () => p.key("Escape"));
    await t.is(lists, ["Out of the water: Aurora Cormorant", "Hull: Elida Dagny Frigg", "Paint: Gerda", "Ready to launch: Bettina"]);
    await drag(await at("Cormorant"), await at("Frigg"));
    await p.until(`${lists}[0] === "Out of the water: Aurora"`);
    await t.is(`${lists}[1].split(" ").includes("Cormorant")`, true);
    await t.end();
  },
  async mail() {
    const t = await open("mail"), { p } = t;
    const chosen = `document.querySelector("[aria-selected=true]").getAttribute("aria-posinset")`;
    const few = "document.querySelectorAll('[role=option]').length < 60 && document.querySelectorAll('.vow *').length < 400";
    await t.keys("Tab Tab", "listbox Messages");
    await t.keys("ArrowDown ArrowDown ArrowDown"); await t.is(chosen, "3"); await t.is(few, true);
    await t.keys("End"); await t.is(chosen, "100000"); await t.is(few, true);
    // What is chosen can be seen.
    await t.is(`(() => { const r = document.querySelector("[aria-selected=true]").getBoundingClientRect(), l = document.activeElement.getBoundingClientRect(); return r.top >= l.top - 1 && r.bottom <= l.bottom + 1; })()`, true);
    await t.keys("Home PageDown PageDown e"); await t.is(`document.querySelector(".vow").textContent.includes("99999 messages")`, true);
    await t.keys("/", "input Search");
    await t.keys("f e r r y"); await t.is(`document.querySelector(".vow").textContent.slice(12, 25)`, "8479 messages");
    await t.end();
  },
  async settings() {
    const t = await open("settings"), { p } = t;
    const said = `[...document.querySelectorAll("[role=status]")].map((e) => e.textContent).join("")`;
    await t.keys("Tab Tab Tab", "input Page of your boat");
    await p.type("havn.dk"); await t.keys("Enter", "input Page of your boat");
    await t.is(said, "Not saved yet.");
    await t.is("[document.activeElement.getAttribute('aria-invalid'), localStorage.length]", ["true", 0]);
    await t.keys("Ctrl+a"); await p.type("https://havn.dk/elida"); await t.keys("Enter");
    await t.is(said, "Saved.");
    await t.is("[document.activeElement.getAttribute('aria-invalid') === 'true', localStorage.length]", [false, 1]);
    // The dialog keeps the focus in it, and gives it back.
    await p.eval(`[...document.querySelectorAll("button")].find((e) => e.textContent === "Delete the account").focus()`);
    await t.keys("Enter", "input The word");
    await t.keys("Tab", "button Keep the account");
    await t.keys("Escape", "button Delete the account");
    await t.is("localStorage.length", 1);
    // The word was not typed, so nothing is deleted.
    await t.keys("Enter Enter", "input The word");
    await t.is("localStorage.length", 1);
    await p.type("Delete"); await t.keys("Tab Tab", "button Delete the account"); await t.keys("Enter", "button Delete the account");
    await t.is("localStorage.length", 0);
    await t.end();
  },
  /** On a telephone nothing is wider than the page. */
  async narrow() {
    for (const name of ["gallery", "board", "mail", "settings"]) {
      const t = await open(name, 390, 844);
      await t.is("document.documentElement.scrollWidth", 390);
      await t.end();
    }
  },
};
for (const [name, run] of Object.entries(tests)) {
  try { await run(); } catch (e) { console.error(`${name}: ${e.stack}`); process.exitCode = 1; }
}
server.close();
await browser.close();
process.exit();
