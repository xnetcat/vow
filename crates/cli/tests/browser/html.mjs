// Attacks the promise of std/html.vow: no string can add an element, an attribute or a script to a page.
//   node html.mjs html.wasm DIR
// Every string is put into every place of random trees. The result is read by a strict parser for exactly
// what `html.render` may write, by the address parser of Node, and by a real browser when there is one, and
// must be the tree that was built, with the strings as texts and values. DIR: a new directory for the browser.
import { loadVow } from "../../../../web/vow.js";
import { Browser, findBrowser } from "./cdp.mjs";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const app = await loadVow(readFileSync(process.argv[2]), { exports: { forged: { params: ["bytes", "i64", "i64", "i64"], result: "bytes" } } });
const x = app.exports;

let seed = 20261223;
const random = (n) => {
  seed = (Math.imul(seed, 1103515245) + 12345) >>> 0;
  return Math.floor((seed / 4294967296) * n);
};
const pick = (list) => list[random(list.length)];
const clean = (s) => (typeof s === "string" ? s.toWellFormed() : new TextDecoder("utf-8", { ignoreBOM: true }).decode(s)).replaceAll("\0", "\ufffd");

const ATTACKS = [
  "", " ", "\n", "\r\n", "\t", "a", "<", ">", "&", '"', "'", "`", "=", "/", "\0", "\\", "</", "<!--", "-->", "--!>", "<![CDATA[", "]]>", "<?xml",
  "<script>pwned()</script>", "</script><script>pwned()</script>", "<img src=x onerror=pwned()>", '"><img src=x onerror=pwned()>',
  "'><svg onload=pwned()>", '" onmouseover="pwned()', "' autofocus onfocus='pwned()", "</textarea><script>pwned()</script>",
  "</title><script>pwned()</script>", "</style><script>pwned()</script>", "</STYLE ><img src=x onerror=pwned()>", "</noscript><img src=x onerror=pwned()>",
  "</xmp><img src=x onerror=pwned()>", "</iframe><img src=x onerror=pwned()>", "&lt;script&gt;", "&#60;script&#62;", "&amp;", "&copy", "&notit;",
  "<svg><style><img src=x onerror=pwned()>", "<math><mi><style></math>", "]]><script>pwned()</script>", "<!--<script>", "<\\/script>",
  "javascript:pwned()", "\u2028", "\u2029", "\ufeff", "\u00a0", "e\u0301", "\ud83d\ude00", "\ud83d", "\ude00x", "\u202e", "+ADw-script+AD4-",
  "\x1b$B", "\x1b(J\"", "<a\x00b>", "<\x00script>", "a\rb", "\x0c", "\x7f", "\x80",
  new Uint8Array([0xc3]), new Uint8Array([0xe2, 0x82]), new Uint8Array([0xf0, 0x9f, 0x98]), new Uint8Array([0xff, 0xfe, 0x3c]),
  new Uint8Array([0xc0, 0xbc]), new Uint8Array([0xe0, 0x80, 0xbc]), new Uint8Array([0xf0, 0x80, 0x80, 0xbc]), new Uint8Array([0xed, 0xa0, 0x80]),
  new Uint8Array([0xf4, 0x90, 0x80, 0x80]), new Uint8Array([0xf8, 0x88, 0x80, 0x80, 0xbc]), new Uint8Array([0xe2, 0x3c, 0x73]),
];
const text = () => {
  if (random(3)) return pick(ATTACKS);
  let s = "";
  for (let n = random(6); n >= 0; n--) { const a = pick(ATTACKS); s += typeof a === "string" ? a : ""; }
  return s;
};

const VOID = new Set(["br", "hr", "img", "input"]);
const FLOW = ["div", "section", "span", "ul", "custom-part", "noscript", "table-like"];
const TEXT_ONLY = ["textarea", "title", "pre", "b", "xmp", "iframe"];
const NAMES = ["title", "alt", "data-x", "aria-label", "placeholder", "lang", "x_y", "class", "style", "TITLE"];

// The expected element: { tag, attrs: Map, kids }, texts as strings.
let state;
const open = (tag) => { state = x.open(state, tag); };
const setAttr = (e, name, value) => {
  for (const k of e.attrs.keys()) if (k.toLowerCase() === name.toLowerCase()) e.attrs.delete(k);
  e.attrs.set(name, value);
};
const addText = (e, t) => {
  const c = clean(t);
  if (c === "") return;
  if (VOID.has(e.tag)) { setAttr(e, "data-refused", "text"); return; }
  if (e.tag === "style") { e.css += c; return; }
  if (typeof e.kids.at(-1) === "string") e.kids[e.kids.length - 1] += c; else e.kids.push(c);
};
function build(tag, depth) {
  const e = { tag, attrs: new Map(), kids: [], css: "" };
  open(tag);
  const steps = random(7);
  for (let i = 0; i < steps; i++) {
    const t = text();
    switch (random(6)) {
      case 0: case 1: {
        const name = pick(NAMES);
        state = x.attr(state, name, t);
        setAttr(e, name, clean(t));
        break;
      }
      case 2: {
        if (typeof t !== "string") break;
        state = x.class(state, t);
        const old = [...e.attrs].find(([k]) => k === "class")?.[1];
        setAttr(e, "class", clean(old === undefined ? t : `${old} ${t}`));
        break;
      }
      case 3: state = random(2) ? x.write(state, t) : x.show(state, t); addText(e, t); break;
      case 4: {
        const json = JSON.stringify([t instanceof Uint8Array ? "" : t.toWellFormed()]);
        if (depth === 0 || !FLOW.includes(tag) || tag === "noscript") break;
        state = x.close(x.data(state, "d", json));
        e.kids.push({ tag: "script", attrs: new Map([["type", "application/json"], ["id", "d"]]), kids: [], json });
        break;
      }
      default:
        if (depth > 0 && FLOW.includes(tag)) {
          const kid = build(tag === "noscript" ? "b" : pick([...FLOW, ...VOID, ...TEXT_ONLY, "style"]), depth - 1);
          state = x.close(state);
          e.kids.push(kid);
        }
    }
  }
  return e;
}

// ---- A parser for what may be written, and nothing else -----

const ENTITIES = { "&lt;": "<", "&gt;": ">", "&amp;": "&", "&quot;": '"', "&#39;": "'", "&#13;": "\r" };
const unescape = (s) => {
  assert.match(s, /^(?:[^<>&"'\r\0]|&(?:lt|gt|amp|quot|#39|#13);)*$/u, "an unescaped character");
  return s.replace(/&(?:lt|gt|amp|quot|#39|#13);/g, (e) => ENTITIES[e]);
};
function parse(html) {
  let i = 0;
  const take = (re) => { re.lastIndex = i; const m = re.exec(html); assert.ok(m, `not expected at ${i}: ${JSON.stringify(html.slice(i, i + 60))}`); i = re.lastIndex; return m; };
  const element = () => {
    const tag = take(/<([a-z][a-z0-9-]*)/gy)[1];
    const e = { tag, attrs: new Map(), kids: [] };
    for (let m; (m = /^ ([A-Za-z_][A-Za-z0-9_:.-]*)="([^"]*)"/.exec(html.slice(i, i + 100000))); i += m[0].length) {
      assert.ok(![...e.attrs.keys()].some((k) => k.toLowerCase() === m[1].toLowerCase()), "an attribute twice");
      e.attrs.set(m[1], unescape(m[2]));
    }
    take(/>/gy);
    if (VOID.has(tag)) return e;
    if (tag === "textarea" || tag === "pre") take(/\n/gy);
    if (tag === "style" || tag === "script") {
      const end = html.indexOf("</", i);
      e.raw = html.slice(i, end);
      assert.ok(!/<!--|<\/|<script/i.test(e.raw), "the end of a raw text");
      i = end;
    } else {
      while (!html.startsWith("</", i)) {
        if (html[i] === "<") { e.kids.push(element()); continue; }
        const end = html.indexOf("<", i);
        e.kids.push(unescape(html.slice(i, end)));
        i = end;
      }
    }
    take(new RegExp(`</${tag}>`, "gy"));
    return e;
  };
  const e = element();
  assert.equal(i, html.length);
  return e;
}
const css = (s) => s.replace(/<(?![ =0-9])/g, "\\3c ");
function same(got, want, path = want.tag) {
  assert.equal(got.tag, want.tag, path);
  assert.deepEqual([...got.attrs], [...want.attrs], path);
  if (want.tag === "style") { assertCss(got.raw, want.css, path); return; }
  if (want.json !== undefined) {
    assert.deepEqual(JSON.parse(got.raw), JSON.parse(want.json), path);
    return;
  }
  assert.equal(got.kids.length, want.kids.length, `${path}: number of children`);
  want.kids.forEach((k, i) => (typeof k === "string" ? assert.equal(got.kids[i], k, path) : same(got.kids[i], k, `${path}/${i}:${k.tag}`)));
}
// Two texts one after the other may differ from their sum only in how much of a `<` at the end is escaped.
const assertCss = (got, want, path) => assert.equal(got.replaceAll("\\3c ", "<"), want.replaceAll("\\3c ", "<"), path);

const cases = [];
for (let i = 0; i < 4000; i++) {
  state = x.start();
  const want = build("div", 3);
  const html = x.finish(state);
  same(parse(html), want);
  if (i < 1500) cases.push({ html, want });
}
for (const s of ATTACKS) {
  for (const tag of [...FLOW, ...TEXT_ONLY]) {
    const html = x.finish(x.write(x.attr(x.open(x.start(), tag), "title", s), s));
    const c = clean(s);
    const want = { tag, attrs: new Map([["title", c]]), kids: c ? [c] : [] };
    same(parse(html), want);
    cases.push({ html, want });
  }
}

// ----- Names -----

for (const bad of ["", " ", "a b", "a>", "a/", "1a", "-a", "a\0", "a\u00e9", "é", "a=b", 'a"', "script", "SCRIPT", "sCript", "plaintext", "PlainText", "a".repeat(256), "a:b", "a.b", "a_b"]) {
  const got = parse(x.finish(x.write(x.open(x.start(), bad), "pwned()")));
  assert.equal(got.tag, "refused-tag", bad);
  assert.deepEqual([...got.attrs], [["data-refused", clean(bad)]]);
}
for (const bad of ["", " ", "a b", "a>", "a/", "1a", "-a", ":a", ".a", "a\0", "é", "a=b", 'a"', "onclick", "ONCLICK", "onX", "on", "srcdoc", "SrcDoc", "a".repeat(256), "aé",
  // `xlink:` and a name: a browser refuses anything else.
  "xlink:", "xlink:a:b", "xlink:1a", "xlink:-a", "xlink:.a", "xlink::a"]) {
  const got = parse(x.finish(x.attr(x.open(x.start(), "p"), bad, "pwned()")));
  assert.deepEqual([...got.attrs], [["data-refused", clean(bad)]], bad);
}
for (const [name, value] of [["http-equiv", "refresh"], ["HTTP-EQUIV", "Refresh"], ["attributeName", "href"], ["attributename", "xlink:HREF"], ["attributeName", "onclick"]])
  assert.deepEqual([...parse(x.finish(x.attr(x.open(x.start(), "meta-x"), name, value))).attrs.keys()], ["data-refused"], name);
assert.deepEqual([...parse(x.finish(x.attr(x.open(x.start(), "meta-x"), "http-equiv", "content-language"))).attrs.keys()], ["http-equiv"]);

// ----- Addresses, against the parser that every browser uses -----

const SAFE = new Set(["http:", "https:", "mailto:", "tel:"]);
const urls = ["", "#a", "?q", "/a:b", "a/b:c", "//host/x", "x.html", "http://a/", "HTTPS://a/", "mailto:a@b", "tel:+1", "javascript:pwned()", "JaVaScRiPt:pwned()",
  " javascript:pwned()", "\x01javascript:pwned()", "java\nscript:pwned()", "java\tscript:pwned()", "java\rscript:pwned()", "javascript\n:pwned()", "\u00a0javascript:pwned()",
  "javascript&colon;pwned()", "javascript%3Apwned()", "jav\0ascript:pwned()", "\0javascript:pwned()", "data:text/html,<script>pwned()</script>", "data:image/png;base64,AA",
  "vbscript:x", "blob:http://a/b", "file:///etc/passwd", "view-source:x", "javascript:javascript:x", "ftp://a", "x:y", "a+b:c", "1a:b", ":x", "intent://x", "filesystem:http://x",
  "ja\u0430vascript:x", "\ufeffjavascript:x", "\u3000javascript:x", "  \t\n javascript\t\n:x", "httpx:y", "http\n:y", "\x1fhttp:y", "javascript:pwned()//http://", "about:blank"];
const pieces = ["j", "a", "v", "a", "script", "javascript", "data", "http", "https", ":", ":", "/", " ", "\t", "\n", "\r", "\0", "\x01", "\x1f", "\x7f", "\u00a0", "+", "-", ".", "1", "?", "#", "%", "\\", "é"];
for (let i = 0; i < 20000; i++) { let s = ""; for (let n = 1 + random(6); n > 0; n--) s += pick(pieces); urls.push(s); }
let refused = 0;
for (const u of urls) {
  for (const [tag, name] of [["a", "href"], ["img", "src"], ["form", "action"], ["button", "formaction"], ["use", "xlink:href"], ["body", "background"], ["a", "HREF"]].slice(0, urls.indexOf(u) < 45 ? 7 : 2)) {
    const got = [...parse(x.finish(x.attr(x.open(x.start(), tag), name, u))).attrs];
    assert.equal(got.length, 1);
    const value = got[0][1];
    if (value === "about:invalid#refused") { refused++; continue; }
    assert.equal(value, clean(u));
    let p;
    try { p = new URL(value, "http://base.example/dir/"); } catch { continue; }
    if (p.protocol === "data:" || p.protocol === "blob:") assert.ok(tag === "img" && /^(data:image\/|blob:)/i.test(p.href), `${tag} ${JSON.stringify(u)}`);
    else assert.ok(SAFE.has(p.protocol), `${tag} ${name} ${JSON.stringify(u)}`);
  }
}
assert.ok(refused > 1000, "the addresses do not test much");
for (const good of ["", "#a", "?q", "/a:b", "a/b:c", "//host/x", "x.html", "http://a/", "HTTPS://a/", "mailto:a@b", "tel:+1", "http\n:y"])
  assert.equal([...parse(x.finish(x.attr(x.open(x.start(), "a"), "href", good))).attrs][0][1], good);

// ----- Exceptions, handlers, elements without children -----

assert.equal(x.finish(x.raw(x.open(x.start(), "p"), "<b>x</b>")), "<p><b>x</b></p>");
assert.equal(x.finish(x.write(x.raw(x.open(x.start(), "p"), "<b>x</b>"), "t")), '<p data-refused="text"><b>x</b></p>');
assert.equal(x.finish(x.raw(x.write(x.open(x.start(), "p"), "t"), "<b>")), '<p data-refused="html">t</p>');
assert.equal(x.finish(x.close(x.open(x.open(x.start(), "input"), "b"))), '<input data-refused="child">');
assert.equal(x.finish(x.script(x.start(), "a('</script>');b('</SCRIPT>');c('<!-- <script>');d=1<!2;e=1</2/.x")),
  "<script>a('<\\/script>');b('<\\/SCRIPT>');c('<\\!-- <script>');d=1<!2;e=1</2/.x</script>");
assert.equal(x.finish(x.value(x.attr(x.open(x.start(), "input"), "value", "a"), '"b')), '<input value="&quot;b">');
assert.equal(x.finish(x.value(x.open(x.start(), "textarea"), "\n<b>")), "<textarea>\n\n&lt;b&gt;</textarea>");
assert.equal(x.finish(x.value(x.open(x.start(), "li"), "3")), '<li value="3"></li>');
assert.equal(x.finish(x.flag(x.flag(x.flag(x.open(x.start(), "p"), "hidden", true), "a", true), "hidden", false)), '<p a=""></p>');
assert.equal(x.finish(x.check(x.check(x.open(x.start(), "input"), true), false)), "<input>");
assert.equal(x.finish(x.check(x.open(x.start(), "input"), true)), '<input checked="">');
assert.equal(x.finish(x.write(x.write(x.write(x.open(x.start(), "p"), "a"), ""), "b")), "<p>ab</p>");
{
  // Messages stay in the order of their handlers, wherever they are added.
  let s = x.listen(x.open(x.start(), "p"), "click", "", 1);
  s = x.close(x.listen(x.open(s, "a"), "click", "", 5));
  s = x.close(x.listen(x.listen(x.open(s, "b"), "click", "", 6), "keydown", "Enter", 7));
  s = x.listen(x.listen(s, "input", "", 2), "change", "", 3);
  s = x.attr(s, "id", "x");
  assert.equal(x.messages(s), "6 1 2 3 5 6 7");
  assert.equal(x.finish(s), '<p id="x"><a></a><b></b></p>');
  assert.equal(x.finish(x.listen(x.open(x.start(), "p"), 'a"b', "", 1)), '<p data-refused="a&quot;b"></p>');
}

// ----- Forged nodes: nothing to rely on, but memory stays whole -----

for (let i = 0; i < 20000; i++) {
  const bytes = new Uint8Array(random(80));
  for (let k = 0; k < bytes.length; k++) bytes[k] = random(3) ? pick([0, 1, 2, 8, 16, 24, 255, 128, 60]) : random(256);
  const n = () => pick([0, 1, 3, 8, bytes.length, bytes.length + 1, -1, -8, 1e9, Number.MAX_SAFE_INTEGER, -Number.MAX_SAFE_INTEGER, random(90)]);
  x.forged(bytes, n(), n(), n());
}
assert.deepEqual(app.live(), { blocks: 0, bytes: 0 });

// ----- The fields of a form, against Node's reader of them -----

for (let n = 0; n < 5000; n++) {
  const parts = ["a", "b", "a=", "=", "&", "+", "%", "%4", "%41", "%c3%a9", "%zz", "=1", "&a=2", "a%3D", "%00", "%f0%9f"];
  let form = "";
  for (let k = random(9); k > 0; k--) form += pick(parts);
  for (const name of ["a", "b", "", "ab", " ", "A", "é"]) {
    const want = new URLSearchParams(`&${form}`).get(name);
    assert.equal(x.field(form, name), want === null ? "-" : `+${want}`, `${name} in ${form}`);
  }
}

assert.equal(x.field("é=%é🙂+", "é"), "+%é🙂 "); // Node reads this one wrongly

for (let n = 0; n < 2000; n++) {
  const want = new URLSearchParams();
  let form = "";
  for (let k = random(4); k >= 0; k--) {
    const [name, value] = [text(), text()].map((s) => (typeof s === "string" ? s.toWellFormed() : "bytes"));
    want.append(name, value);
    form = x.put_field(form, name, value);
  }
  assert.equal(form, String(want));
}

// ----- In a browser -----

if (!findBrowser()) {
  console.error("skipping the part in a browser: no Chromium in the cache of Playwright, and VOW_BROWSER is not set");
  process.exit(0);
}
const browser = await Browser.start(process.argv[3]);
setTimeout(() => { console.error("the browser took too long"); process.exit(1); }, 150000).unref();
const page = await browser.page();
const plain = (e) => ({ ...e, attrs: Object.fromEntries([...e.attrs].map(([k, v]) => [k.toLowerCase(), v])), kids: e.kids.map((k) => (typeof k === "string" ? k : plain(k))) });
// As a document that runs scripts, and as one that a parser without scripts reads: they read `noscript` differently.
const bad = await page.call(
  (cases) => {
    window.pwned = () => { window.gotIn = true; };
    const read = (n) => {
      const kids = [];
      for (const c of n.childNodes) kids.push(c.nodeType === 3 ? c.data : c.nodeType === 1 ? read(c) : { tag: `node type ${c.nodeType}` });
      return { tag: n.localName, attrs: Object.fromEntries([...n.attributes].map((a) => [a.name, a.value])), kids };
    };
    const raw = new Set(["style", "script", "xmp", "iframe"]);
    const same = (got, want, scripts) => {
      if (got.tag !== want.tag || JSON.stringify(Object.entries(got.attrs).sort()) !== JSON.stringify(Object.entries(want.attrs).sort())) return `${got.tag} ${JSON.stringify(got.attrs)} for ${want.tag} ${JSON.stringify(want.attrs)}`;
      if (raw.has(want.tag) || (want.tag === "noscript" && scripts)) return got.kids.every((k) => typeof k === "string") && got.kids.length < 2 ? "" : `markup in ${want.tag}`;
      if (got.kids.length !== want.kids.length) return `${got.kids.length} children for ${want.kids.length} in ${want.tag}`;
      for (let i = 0; i < want.kids.length; i++) {
        const w = want.kids[i], g = got.kids[i];
        if (typeof w === "string" || typeof g === "string") { if (w !== g) return `${JSON.stringify(g)} for ${JSON.stringify(w)}`; continue; }
        const r = same(g, w, scripts);
        if (r) return r;
      }
      return "";
    };
    for (const { html, want } of cases) {
      const r = same(read(new DOMParser().parseFromString(`<!doctype html><body>${html}`, "text/html").body.firstChild), want, false);
      if (r) return `${r}\n in ${html}`;
      document.body.innerHTML = html;
      const s = same(read(document.body.firstChild), want, true);
      if (s) return `with scripts: ${s}\n in ${html}`;
    }
    return "";
  },
  cases.map(({ html, want }) => ({ html, want: plain(want) })),
);
assert.equal(bad, "");
await page.goto(`data:text/html;charset=utf-8,${encodeURIComponent(`<!doctype html><script>function pwned(){window.gotIn=true}</script>${cases.slice(0, 400).map((c) => c.html).join("")}<p id=end>`)}`);
assert.equal(await page.eval("!!document.getElementById('end') && !window.gotIn"), true, "a script ran");
assert.equal(await page.eval("[...document.querySelectorAll('*')].some((e) => [...e.attributes].some((a) => a.name.startsWith('on')))"), false);
await browser.close();
