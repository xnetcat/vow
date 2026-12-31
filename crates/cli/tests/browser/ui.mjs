// std/ui.vow and web/vow-ui.js in a real browser.
//   node ui.mjs ui.wasm ui_parts.wasm DIR [NAME]
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { createServer } from "node:http";
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { loadVow } from "../../../../web/vow.js";

// ----- Without a browser: whatever bytes come as an event, the program goes on and loses no memory -----
{
  const none = { params: ["i64"], result: "unit", fn: () => {} };
  let hits = 0;
  const app = await loadVow(readFileSync(process.argv[2]), {
    imports: {
      "vow-ui": {
        apply: { params: ["view", "view"], result: "unit", fn: (ops) => { assert.equal(ops.length % 8, 0); } },
        effect: { params: ["i64", "i64", "i64", "str", "str", "str"], result: "unit", fn: () => {} },
        cancel: none, caught: none,
      },
      test: { log: { params: ["i64", "bytes", "big"], result: "unit", fn: () => { hits++; } } },
    },
  });
  const x = app.exports;
  let page = x["page.start"]('<main\n!click\t\t1\n<p\n#1\n"a\n>\n<p\n#2\n!click\t\t2\n!keydown\tEnter\t3\n"b\n>\n>', "/");
  page = x["page.step"](page, new Uint8Array([3, 1, 0, 0, 0, 0, 0, 0]));
  let seed = 7;
  const random = (n) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return Math.floor((seed / 4294967296) * n); };
  const event = (path, type, key, text, bubbles = 1) => {
    const e = new TextEncoder(), t = e.encode(type), k = e.encode(key), b = e.encode(text), out = new Uint8Array(32 + path.length * 8 + t.length + k.length + b.length);
    const d = new DataView(out.buffer);
    d.setInt32(0, 1 | (bubbles << 8), true); d.setInt32(4, path.length, true); d.setInt32(24, t.length, true); d.setInt32(28, k.length, true);
    path.forEach((n, i) => d.setInt32(32 + 8 * i, n, true));
    out.set(t, 32 + path.length * 8); out.set(k, 32 + path.length * 8 + t.length); out.set(b, 32 + path.length * 8 + t.length + k.length);
    return out;
  };
  const send = (e) => { page = x["page.step"](page, e); };
  send(event([0, 1], "click", "", "x")); assert.equal(hits, 2); // the first was the start
  send(event([0, 0], "click", "", "x")); assert.equal(hits, 3);
  send(event([0, 0], "click", "", "x", 0)); assert.equal(hits, 3); // does not bubble
  send(event([0, 1], "keydown", "Enter", "Enter")); assert.equal(hits, 4);
  send(event([0, 1], "keydown", "Ente", "Enter")); assert.equal(hits, 4);
  send(event([0, 7], "click", "", "")); send(event([9], "click", "", "")); send(event([], "click", "", "")); send(event([0, -1], "click", "", "")); assert.equal(hits, 4);
  const before = app.live().blocks;
  for (let i = 0; i < 60000; i++) {
    const base = random(2) ? event([0, random(3)], "click", random(2) ? "" : "Enter", "text") : new Uint8Array(random(70));
    const e = random(3) ? base : base.slice(0, random(base.length + 1));
    for (let n = random(5); n > 0 && e.length; n--) e[random(e.length)] = random(3) ? random(256) : 255;
    if ((e[0] & 255) === 3) e[1] = 0;
    send(e);
  }
  assert.equal(app.live().blocks, before);
  x["page.stop"](page);
  assert.deepEqual(app.live(), { blocks: 0, bytes: 0 });
}

if (!findBrowser()) {
  console.error("skipping: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}
const here = dirname(fileURLToPath(import.meta.url));
const web = join(here, "../../../../web");
const files = {
  "/": ["text/html; charset=utf-8", '<!doctype html><meta charset="utf-8"><title>test</title><link rel="icon" href="data:,"><body><script type="module" src="/ui_page.js"></script>'],
  "/vow.js": ["text/javascript", readFileSync(join(web, "vow.js"))],
  "/vow-ui.js": ["text/javascript", readFileSync(join(web, "vow-ui.js"))],
  "/ui_page.js": ["text/javascript", readFileSync(join(here, "ui_page.js"))],
  "/ui.wasm": ["application/wasm", readFileSync(process.argv[2])],
  "/ui_parts.wasm": ["application/wasm", readFileSync(process.argv[3])],
};
const seen = [];
// Requests that get no answer before `answer` is called: by then the page wants none any more.
const slow = [];
const answer = () => { for (const res of slow.splice(0)) res.end("slow"); };
const server = createServer((req, res) => {
  const path = req.url.split("?")[0];
  if (path === "/slow") { slow.push(res); return; } // until `answer`
  if (path === "/echo") {
    let body = "";
    req.on("data", (d) => { body += d; });
    req.on("end", () => { seen.push([req.method, req.headers["content-type"], body]); res.end(`got ${body}`); });
    return;
  }
  const f = files[path] ?? (path.startsWith("/at/") ? files["/"] : null);
  if (!f) { res.writeHead(404); res.end("nothing here"); return; }
  res.writeHead(200, { "content-type": f[0] });
  res.end(f[1]);
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const base = `http://127.0.0.1:${server.address().port}`;
const browser = await Browser.start(process.argv[4]);
setTimeout(() => { console.error("this took too long"); process.exit(1); }, 200000).unref();
const page = await browser.page();
await page.goto(`${base}/`);
await page.until("'ui' in window");

const only = process.argv[5];
const part = async (name, f) => { if (!only || name.includes(only)) { try { await f(); } catch (e) { e.message = `${name}: ${e.message}`; throw e; } } };

// What the tests read from a page is whole, also an object that is in it more than once.
await part("values", async () => {
  assert.deepEqual(await page.eval("(() => { const x = { a: [1, null], b: undefined }; return [x, x, { x, y: x.a }]; })()"), [{ a: [1, null] }, { a: [1, null] }, { x: { a: [1, null] }, y: [1, null] }]);
  assert.equal(JSON.stringify(await page.eval(`JSON.parse('{"__proto__":{"a":1}}')`)), '{"__proto__":{"a":1}}');
});
await part("transitions", async () => assert.equal(await page.eval("ui.transitions(1, 150)"), 1800));
await part("adoption", async () => assert.equal(await page.eval("ui.adoption(1, 150)"), 150));

const log = () => page.eval("ui.log.splice(0)");
const boot = (t, text = "") => page.eval(`ui.boot(${JSON.stringify(t)}, ${JSON.stringify(text)}).then(() => 0)`);
const set = (t) => page.eval(`ui.set(${JSON.stringify(t)})`);
const act = async (what) => { await page.eval(`ui.act(${JSON.stringify(`do:${what}`)})`); await page.frame(); };
const until = (n) => page.until(`ui.log.length >= ${n}`);

// The same page with a part for each element below the outermost one.
await part("parts", async () => {
  await page.eval("ui.useParts(true)");
  assert.equal(await page.eval("ui.transitions(1, 150)"), 1800);
  assert.equal(await page.eval("ui.adoption(1, 60)"), 60);

  // Each part has its own messages wherever it is: after parts have moved, came, went, and with two that are the same.
  let seed = 5;
  const random = (n) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return Math.floor((seed / 4294967296) * n); };
  const row = (n) => ({ tag: "li", key: n, kids: [{ tag: "a", on: [["click", "", 10 * n]], kids: [`${n}`] }, ...(n % 3 ? [{ tag: "b", on: [["click", "", 10 * n + 1]], kids: ["x"] }] : [])] });
  let list = Array.from({ length: 12 }, (_, i) => i + 1), next = 13;
  await boot({ tag: "main", kids: list.map(row) });
  await page.eval("ui.log.length = 0");
  for (let round = 0; round < 40; round++) {
    for (let k = random(4); k >= 0; k--) {
      const i = random(list.length + 1);
      if (random(3) === 0) list.splice(i, 0, next++); else if (random(3) === 0) list.splice(i, 1); else if (random(6) === 0) list.push(list[0]); else [list[0], list[i]] = [list[i] ?? 1, list[0] ?? 1];
    }
    const tree = { tag: "main", kids: list.map(row) };
    await set(tree);
    await page.eval(`ui.check(ui.root.firstChild, ${JSON.stringify(tree)})`);
    const said = await page.eval("(() => { for (const e of ui.root.querySelectorAll('a, b')) e.click(); return ui.log.splice(0).map(([n]) => n); })()");
    assert.deepEqual(said, list.flatMap((n) => (n % 3 ? [10 * n, 10 * n + 1] : [10 * n])), `round ${round}`);
  }

  // A part whose stamp is that of one that is there is neither described nor compared: this one says something wrong, and the page stays as it was.
  const lazy = (s) => ({ tag: "p", attrs: { title: s }, kids: [s, { tag: "i", kids: [s] }] });
  const act = async (t) => { await page.eval(`ui.act(${JSON.stringify(t)})`); await page.frame(); };
  const shown = () => page.eval("ui.root.firstChild.innerHTML");
  const stamped = (n, s) => `<main\n<p\n@${n}\n"${s}\n>\n>`;
  await boot({ tag: "main", kids: [lazy("one")] });
  await act(stamped(1, "two"));
  assert.equal(await shown(), "<p>two</p>");
  await act(stamped(1, "three"));
  assert.equal(await shown(), "<p>two</p>");
  await act(stamped(2, "three"));
  assert.equal(await shown(), "<p>three</p>");
  // A part that was gone for one picture is made again.
  await act("<main\n>");
  await act(stamped(2, "four"));
  assert.equal(await shown(), "<p>four</p>");

  // Something else changes the page: what is in a part is put right, too.
  await boot({ tag: "main", kids: [lazy("one"), lazy("two")] });
  await page.eval("ui.root.querySelectorAll('i')[1].textContent = 'strange'");
  await page.frame();
  await page.frame();
  assert.equal(await page.eval("ui.root.querySelectorAll('i')[1].textContent"), "two");
  await page.eval("ui.useParts(false)");
});

await part("events", async () => {
  await boot({
    tag: "main", on: [["click", "", 1], ["keydown", "Ctrl+Shift+k", 9]], kids: [
      { tag: "button", attrs: { id: "a" }, on: [["click", "", 2]], kids: ["a", { tag: "b", attrs: { id: "b" }, kids: ["b"] }] },
      { tag: "p", attrs: { id: "p" }, kids: ["text"] },
      { tag: "a", attrs: { id: "link", href: "/at/x?y=1" }, instead: [["click", 3]], kids: ["link"] },
      { tag: "input", attrs: { id: "i" }, on: [["input", "", 4], ["keydown", "Enter", 5], ["keydown", "Alt+ArrowUp", 6], ["focusin", "", 7]] },
      { tag: "input", attrs: { id: "c", type: "checkbox" }, on: [["change", "", 8]] },
      { tag: "form", attrs: { id: "f", action: "/gone" }, on: [["submit", "", 10]], kids: [
        // Fields whose names are those of the properties that a program would use on the form.
        ...["firstChild", "childNodes", "parentNode", "nextSibling", "setAttribute", "insertBefore", "remove", "previousSibling", "attributes", "nodeType"].map((name) => ({ tag: "input", attrs: { name, value: "1 &", size: "1" } })),
        { tag: "button", attrs: { id: "send", name: "by", value: "me" }, kids: ["Send"] },
      ] },
      { tag: "div", attrs: { id: "raw" }, raw: "<i id=inraw>raw</i>", on: [["mouseenter", "", 11]] },
    ],
  });
  await page.click("#b"); assert.deepEqual(await log(), [[2, "", 0]]); // the nearest handler, and only it
  await page.click("#p"); assert.deepEqual(await log(), [[1, "", 0]]);
  await page.click("#inraw"); assert.deepEqual(await log(), [[11, "", 0], [1, "", 0]]);
  await page.click("#link"); assert.deepEqual(await log(), [[3, "/at/x?y=1", 0]]);
  assert.equal(await page.eval("location.pathname"), "/");
  await page.eval("window.held = 0; addEventListener('click', (e) => { held += e.defaultPrevented ? 1 : 0; e.preventDefault(); }, { once: true })");
  await page.click("#link", { modifiers: 2 }); // a new tab: not for the page
  assert.deepEqual([await log(), await page.eval("held")], [[], 0]);
  await page.click("#i"); assert.deepEqual(await log(), [[7, "", 0], [1, "", 0]]);
  await page.type("hé"); assert.deepEqual(await log(), [[4, "h", 0], [4, "hé", 0]]);
  await page.key("Enter"); await page.key("Alt+ArrowUp"); await page.key("Ctrl+Shift+K"); await page.key("ArrowUp");
  assert.deepEqual(await log(), [[5, "Enter", 0], [6, "Alt+ArrowUp", 0], [9, "Ctrl+Shift+k", 0]]);
  await page.click("#c"); assert.deepEqual((await log()).filter(([n]) => n === 8), [[8, "on", 1]]);
  await page.click("#c"); assert.deepEqual((await log()).filter(([n]) => n === 8), [[8, "on", 0]]);
  await page.click("#send");
  const sent = (await log()).filter(([n]) => n === 10);
  assert.equal(sent.length, 1);
  assert.deepEqual([...new URLSearchParams(sent[0][1])].map(([k, v]) => `${k}=${v}`).slice(-2), ["nodeType=1 &", "by=me"]);
  assert.equal(await page.eval("location.pathname"), "/");
  // The form is changed although its fields hide its properties.
  await page.eval(`(async () => { const f = document.querySelector("#f"); const t = { tag: "main", kids: [{ tag: "form", attrs: { id: "f", title: "new" }, kids: [{ tag: "input", attrs: { name: "firstChild" } }, "x", { tag: "input", attrs: { name: "remove" } }] }] };
    await ui.set(t); ui.check(ui.root.firstChild, t); t.kids[0].kids.reverse(); await ui.set(t); ui.check(ui.root.firstChild, t); })()`);
});

await part("fields", async () => {
  // What the program says is what is in the field, whatever is typed; without `value` the field is the user's.
  await boot({ tag: "main", kids: [{ tag: "input", attrs: { id: "held" }, value: "fixed", on: [["input", "", 1]] }, { tag: "input", attrs: { id: "free" } }, { tag: "textarea", attrs: { id: "area" }, value: "a\tb" },
    { tag: "input", attrs: { id: "box", type: "checkbox" }, checked: false, on: [["change", "", 2]] },
    ...["one", "two"].map((id) => ({ tag: "input", attrs: { id, type: "radio", name: "r" }, checked: id === "one", on: [["change", "", 3]] })),
    { tag: "select", attrs: { id: "sel" }, on: [["change", "", 4]], kids: [{ tag: "option", selected: false, kids: ["x"] }, { tag: "option", selected: true, kids: ["y"] }] },
    { tag: "input", attrs: { id: "range", type: "range", max: "500" }, value: "300" }] });
  const v = (id, p = "value") => page.eval(`document.getElementById("${id}").${p}`);
  await page.click("#held"); await page.type("x"); assert.equal(await v("held"), "fixed");
  await page.click("#free"); await page.type("mine");
  await page.click("#box"); assert.equal(await v("box", "checked"), false);
  await page.click("#two"); assert.deepEqual([await v("one", "checked"), await v("two", "checked")], [true, false]);
  await page.call(() => { const s = document.getElementById("sel"); s.selectedIndex = 0; s.dispatchEvent(new Event("change", { bubbles: true })); });
  await page.frame(); assert.equal(await v("sel"), "y");
  assert.equal(await v("range"), "300"); // `max` is set before the value
  assert.equal(await v("free"), "mine");
  assert.deepEqual((await log()).map(([n]) => n), [1, 2, 3, 4]);
});

await part("focus", async () => {
  const item = (k) => ({ tag: "li", key: k, kids: [{ tag: "input", attrs: { id: `i${k}` } }, { tag: "div", attrs: { id: `s${k}`, style: "height:20px;overflow:auto" }, kids: [{ tag: "p", attrs: { style: "height:200px" }, kids: ["long"] }] }] });
  const list = (keys) => ({ tag: "ul", kids: keys.map(item) });
  for (const native of [true, false]) {
    // A browser without `moveBefore`: a second copy of the module, which looks for it when it is loaded.
    if (!native) await page.eval("(async () => { delete Element.prototype.moveBefore; window.other = (await import('/vow-ui.js?without')).mount; })()");
    await boot(list([1, 2, 3, 4]));
    await page.click("#i1"); await page.type("abcdef");
    await page.eval("document.getElementById('i1').setSelectionRange(2, 4); document.getElementById('s1').scrollTop = 55; document.getElementById('s3').scrollTop = 33");
    await page.frame();
    for (const keys of [[4, 3, 2, 1], [2, 1, 3], [1, 9, 3], [3, 8, 7, 1]]) await set(list(keys));
    assert.deepEqual(await page.eval("(() => { const a = document.activeElement; return [a.id, a.value, a.selectionStart, a.selectionEnd, document.getElementById('s1').scrollTop, document.getElementById('s3').scrollTop]; })()"), ["i1", "abcdef", 2, 4, 55, 33]);
  }
  await page.eval("delete window.other");
});

await part("strangers", async () => {
  // Nodes that something else put into the page or took away do not lead an event or a change to the wrong element.
  const t = { tag: "ul", kids: [1, 2, 3].map((k) => ({ tag: "li", key: k, kids: [{ tag: "button", attrs: { id: `b${k}` }, on: [["click", "", k]], kids: [`${k}`] }] })) };
  await boot(t);
  // An event while they are there is not one of another button.
  await page.eval("ui.root.firstChild.prepend(document.createElement('span'), 'text'); document.getElementById('b2').click()");
  for (const [n] of await log()) assert.equal(n, 2);
  // At the next frame they are gone and the buttons have moved up: the mouse has to wait for that.
  await page.frame();
  await page.click("#b2"); assert.deepEqual(await log(), [[2, "", 0]]);
  assert.equal(await page.eval(`(ui.check(ui.root.firstChild, ${JSON.stringify(t)}), 1)`), 1);
  await page.eval("ui.root.firstChild.children[0].remove()");
  await page.frame();
  assert.equal(await page.eval(`(ui.check(ui.root.firstChild, ${JSON.stringify(t)}), 1)`), 1);
  await page.eval("ui.root.innerHTML = ''; ui.root.append('x')");
  await page.frame();
  await page.click("#b3"); assert.deepEqual(await log(), [[3, "", 0]]);
});

await part("early", async () => {
  // What was typed and ticked before the program ran is kept and told.
  const t = { tag: "main", kids: [{ tag: "input", attrs: { id: "i" }, value: "", on: [["input", "", 1]] }, { tag: "input", attrs: { id: "c", type: "checkbox" }, checked: false, on: [["change", "", 2]] }] };
  const got = await page.call(async (t) => {
    await ui.boot({ tag: "main" });
    const text = ui.textOf(t);
    const { append } = document.body;
    document.body.append = function (...n) { append.apply(this, n); n[1].querySelector("#i").value = "early"; n[1].querySelector("#c").checked = true; n[1].querySelector("#i").kept = true; };
    try { await ui.boot(t, text); } finally { document.body.append = append; }
    return [ui.log.splice(0), document.querySelector("#i").value, document.querySelector("#i").kept];
  }, t);
  assert.deepEqual(got, [[[1, "early", 0], [2, "on", 1]], "early", true]);
  // What was typed, ticked or chosen in one field is never in another one, and goes with its own field to where that stands now. The first: what the server wrote; the second: what the program says.
  const field = (id, type, more = {}) => ({ tag: "input", attrs: { id, type, ...more } });
  const select = (id) => ({ tag: "select", attrs: { id }, kids: ["a", "b"].map((value) => ({ tag: "option", attrs: { value }, kids: [value] })) });
  const box = (kid) => ({ tag: "label", kids: [kid] });
  for (const [was, is, want] of [
    [[field("secret", "password"), field("all", "checkbox"), select("pick"), field("paper", "file")], [field("find", "text"), field("other", "checkbox"), select("sort"), field("photo", "file")], ["", false, "a", 0]],
    [[field("", "password")], [field("", "search")], [""]],
    [[field("", "text", { name: "first" })], [field("", "text", { name: "last" })], [""]],
    [[field("", "text", { name: "last" })], [field("", "text", { name: "last" })], ["typed"]],
    [[field("x", "text"), field("secret", "password"), select("pick"), field("paper", "file"), field("all", "checkbox")].map(box), [field("all", "checkbox"), field("paper", "file"), select("pick"), field("secret", "password")].map(box), [true, 1, "b", "typed"]],
  ]) {
    const got = await page.call(async (was, is) => {
      const of = (e) => (e.type === "checkbox" ? e.checked : e.type === "file" ? e.files.length : e.value);
      await ui.boot({ tag: "main" });
      const text = ui.textOf(was), { append } = document.body;
      document.body.append = function (...n) {
        append.apply(this, n);
        for (const e of n[1].querySelectorAll("input,select")) {
          if (e.type === "checkbox") e.checked = true;
          else if (e.type === "file") { const all = new DataTransfer(); all.items.add(new File(["x"], "x.txt")); e.files = all.files; }
          else e.value = e.localName === "select" ? "b" : "typed";
        }
      };
      let root;
      try { root = await ui.boot(is, text); } finally { document.body.append = append; }
      ui.check(root.firstChild, is);
      ui.log.splice(0);
      return [...root.querySelectorAll("input,select")].map(of);
    }, { tag: "main", kids: was }, { tag: "main", kids: is });
    assert.deepEqual(got, want, JSON.stringify(is));
  }
  // A page that the server wrote differently becomes what the program says.
  for (const text of ["<main><p>old</p></main>", "<div></div>text", "<main title=x data-b=c>text<input id=i class=old></main><p>more</p>", "<!-- c --><main><!-- c --><input id=i><input></main>"])
    await page.eval(`ui.boot(${JSON.stringify(t)}, ${JSON.stringify(text)}).then((r) => { if (r.childNodes.length !== 1) throw new Error("more than one"); ui.check(r.firstChild, ${JSON.stringify(t)}); })`);
});

await part("effects", async () => {
  await page.eval(`ui.boot({ tag: "main", kids: [{ tag: "input", attrs: { id: "x", value: "abc" } }, { tag: "p", attrs: { id: "far", style: "margin-top:3000px" } }] }, "", { good: async (t) => t + "!", bad: () => { throw new Error("no"); } }).then(() => 0)`);
  await act("f/echo"); await until(1); assert.deepEqual(await log(), [[-4, 'got {"a":1}', 200]]);
  assert.deepEqual(seen, [["POST", "application/json", '{"a":1}']]);
  await act("f/missing"); await until(1); assert.deepEqual(await log(), [[-3, "nothing here", 404]]);
  // A port on which nobody listens. A Firefox does not even try the low ones, such as 1.
  const nobody = createServer();
  await new Promise((r) => nobody.listen(0, "127.0.0.1", r));
  const { port } = nobody.address();
  await new Promise((r) => nobody.close(r));
  await act(`fhttp://127.0.0.1:${port}/`); await until(1); assert.deepEqual((await log()).map(([n, , k]) => [n, k]), [[-3, 0]]);
  // The later request with a name counts; an ended one gives nothing.
  await act("f/slow"); await act("f/echo"); await until(1); answer(); await page.eval("new Promise((r) => setTimeout(r, 300))");
  assert.deepEqual(await log(), [[-4, 'got {"a":1}', 200]]);
  await act("f/slow"); await act("xf"); answer(); await page.eval("new Promise((r) => setTimeout(r, 300))"); assert.deepEqual(await log(), []);
  await act("a"); await until(1); await page.eval("new Promise((r) => setTimeout(r, 60))"); assert.deepEqual(await log(), [[-2, "", 0]]);
  await act("e"); await until(3); await act("xe"); await log(); await page.eval("new Promise((r) => setTimeout(r, 60))"); assert.deepEqual(await log(), []);
  // The timers of a browser take 31 bits, and are over at once with more.
  await page.eval("window.timers = []; window.real = setTimeout; window.setTimeout = (f, ms) => { timers.push([f, ms]); return real(f, ms); }; 0");
  await act("A"); await page.eval("new Promise((r) => real(r, 60))"); assert.deepEqual(await log(), []);
  const asked = "timers.filter(([, ms]) => ms > 10000).map(([, ms]) => ms)";
  assert.deepEqual(await page.eval(asked), [2 ** 31 - 1, 2 ** 31 - 1]);
  await page.eval("timers.find(([, ms]) => ms > 10000)[0](); 0"); assert.deepEqual(await log(), []);
  assert.deepEqual(await page.eval(asked), [2 ** 31 - 1, 2 ** 31 - 1, 3000000000 - (2 ** 31 - 1)]);
  await page.eval("timers.findLast(([, ms]) => ms > 10000)[0](); 0"); await until(1); assert.deepEqual(await log(), [[-2, "", 0]]);
  await act("xnever"); await page.eval("window.setTimeout = real; 0");
  await act("cgood"); await until(1); assert.deepEqual(await log(), [[-4, "text!", 0]]);
  await act("cbad"); await until(1); assert.deepEqual(await log(), [[-3, "no", 0]]);
  await act("cother"); await until(1); assert.deepEqual(await log(), [[-3, 'mount was given no effect "other"', 0]]);
  await act("ctoString"); await until(1); assert.equal((await log())[0][0], -3);
  await act("Gk"); await until(1); assert.deepEqual(await log(), [[-3, "", 0]]);
  await act("Sk"); await act("Gk"); await until(1); assert.deepEqual(await log(), [[-4, "a stored text é", 0]]);
  await act("Fk"); await act("Gk"); await until(1); assert.deepEqual(await log(), [[-3, "", 0]]);
  await act("ox"); assert.equal(await page.eval("document.activeElement.id"), "x");
  await act("sx"); assert.equal(await page.eval("String(getSelection())"), "abc");
  await act("tA title"); assert.equal(await page.eval("document.title"), "A title");
  await act("p");
  await act("g/at/one?a=1#b"); await until(1); assert.deepEqual(await log(), [[-4, "/at/one?a=1#b", 0]]);
  await act("g/at/two"); await until(1); await log();
  await act("r/at/three"); assert.deepEqual(await log(), []);
  assert.equal(await page.eval("location.pathname"), "/at/three");
  await act("b"); await until(1); assert.deepEqual(await log(), [[-4, "/at/one?a=1#b", 0]]);
  // A fragment that cannot be decoded names nothing, and the page goes on.
  await act("g#%"); await until(1); assert.deepEqual(await log(), [[-4, "/at/one?a=1#%", 0]]);
  await act("kCtrl+k"); await page.key("Ctrl+k"); await page.key("k"); assert.deepEqual(await log(), [[-4, "Ctrl+k", 0]]);
  // The two requests that failed are in the console, of a Firefox with more than one line each, and nothing else is.
  const failed = page.errors.splice(0), of = [(e) => e.includes("/missing"), (e) => e.includes(`:${port}/`)];
  assert.ok(of.every((is) => failed.some(is)) && failed.every((e) => of.some((is) => is(e))), failed.join("\n"));
  await act("ghttp://other.example/"); assert.equal(await page.eval("location.host"), new URL(base).host);
  // Leaving the page for a script is refused.
  await page.eval("window.pwned = 0");
  const gone = page.navigated().catch(() => null);
  await act("ljavascript:pwned=1").catch(() => {});
  await gone;
  assert.notEqual(await page.eval("window.pwned ?? 0"), 1);
});

assert.deepEqual(page.errors, []);
await browser.close();
server.close();
