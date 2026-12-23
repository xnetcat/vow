// An experiment, not a part of Vow: the difference between two pages computed in JavaScript. The program gives the
// whole page (the string of `html.frame`) for every frame, and this file compares it with a copy of the one
// before. It does the same as `ui.children` in std/ui.vow: equal parts are passed over by comparing bytes, rows are
// made by copying the one before, moved ones are found with a longest increasing sequence. It has no adoption of
// the text of a server and no live values. `bench/WEB.md` says what came out.
import { loadVow } from "./vow.js";

export async function mount(root, module) {
  let page, old = new Uint8Array(0), a = new DataView(old.buffer), nw = old, b = a, caught = 0, frame = 0;
  const decoder = new TextDecoder();
  const string = (bytes, from, to) => {
    if (to - from > 32) return decoder.decode(bytes.subarray(from, to));
    let s = "";
    for (let i = from; i < to; i++) { const c = bytes[i]; if (c > 127) return decoder.decode(bytes.subarray(from, to)); s += String.fromCharCode(c); }
    return s;
  };
  const size = (d, i) => d.getInt32(i, true), flags = (d, i) => d.getUint8(i + 7);
  const same = (x, i, y, j, n) => {
    let k = 0;
    for (; k + 4 <= n; k += 4) if (x.getInt32(i + k, true) !== y.getInt32(j + k, true)) return false;
    for (; k < n; k++) if (x.getUint8(i + k) !== y.getUint8(j + k)) return false;
    return true;
  };
  const equal = (x, i, y, j) => { const n = size(x, i); return n === size(y, j) && same(x, i, y, j, n); };
  const element = (d, i) => {
    const tag = i + (flags(d, i) & 2 ? 24 : 16);
    return { tag, attrs: tag + d.getInt32(i + 12, true), inside: tag + d.getInt32(i + 8, true), end: i + size(d, i) };
  };
  const key = (d, i) => (flags(d, i) & 2 ? d.getInt32(i + 16, true) : null);
  const alike = (x, i, y, j) => {
    const v = flags(x, i), w = flags(y, j);
    if ((v & 251) !== (w & 251)) return false;
    if (w === 0) return true;
    const e = element(x, i), f = element(y, j);
    return e.attrs - e.tag === f.attrs - f.tag && same(x, e.tag, y, f.tag, f.attrs - f.tag) && key(x, i) === key(y, j);
  };
  const attributes = (el, x, xb, i, ie, j, je) => {
    if (ie - i === je - j && same(x, i, b, j, je - j)) return;
    const had = new Map();
    for (; i < ie; ) { const v = x.getInt32(i, true), n = x.getInt16(i + 4, true); if (x.getUint8(i + 7) === 1) had.set(string(xb, i + 8, i + 8 + n), string(xb, i + 8 + n, i + 8 + n + v)); i += 8 + n + v; }
    for (; j < je; ) {
      const v = b.getInt32(j, true), n = b.getInt16(j + 4, true), kind = b.getUint8(j + 7), name = string(nw, j + 8, j + 8 + n);
      if (kind === 1) { const value = string(nw, j + 8 + n, j + 8 + n + v); if (had.get(name) !== value) el.setAttribute(name, value); had.delete(name); }
      if (kind === 4) listen(name);
      j += 8 + n + v;
    }
    for (const n of had.keys()) el.removeAttribute(n);
  };
  const EMPTY = { attrs: 0, inside: 0, end: 0 };
  const make = (j, before, previous) => {
    if (flags(b, j) === 0) return document.createTextNode(string(nw, j + 8, j + size(b, j)));
    const f = element(b, j), tag = f.attrs - f.tag;
    if (before >= 0 && size(b, before) > 96 && size(b, j) > 96 && flags(b, before) === flags(b, j) && !(flags(b, j) & 4)) {
      const e = element(b, before);
      if (e.attrs - e.tag === tag && same(b, e.tag, b, f.tag, tag)) {
        const el = previous.cloneNode(true);
        attributes(el, b, nw, e.attrs, e.inside, f.attrs, f.inside);
        children(el, el.firstChild, b, nw, e.inside, e.end, f.inside, f.end);
        return el;
      }
    }
    const el = document.createElement(string(nw, f.tag, f.attrs));
    attributes(el, b, nw, 0, 0, f.attrs, f.inside);
    children(el, null, b, nw, 0, 0, f.inside, f.end);
    return el;
  };
  const patch = (node, x, xb, i, j) => {
    if (flags(b, j) === 0) { node.data = string(nw, j + 8, j + size(b, j)); return; }
    const e = element(x, i), f = element(b, j);
    attributes(node, x, xb, e.attrs, e.inside, f.attrs, f.inside);
    children(node, node.firstChild, x, xb, e.inside, e.end, f.inside, f.end);
  };
  const children = (p, c, x, xb, i, ie, j, je) => {
    let before = -1;
    for (; j < je; ) {
      const next = j + size(b, j);
      if (i >= ie) { p.insertBefore(make(j, before, c ? c.previousSibling : p.lastChild), c); before = j; j = next; continue; }
      const i2 = i + size(x, i);
      if (equal(x, i, b, j)) { c = c.nextSibling; i = i2; before = j; j = next; continue; }
      if (alike(x, i, b, j)) { const n = c.nextSibling; patch(c, x, xb, i, j); c = n; i = i2; before = j; j = next; continue; }
      if (key(x, i) !== null && key(b, j) !== null) return reorder(p, c, x, xb, i, ie, j, je, before);
      p.replaceChild(make(j, before, c.previousSibling), c); c = c.nextSibling; i = i2; before = j; j = next;
    }
    while (i < ie) { const n = c.nextSibling; c.remove(); c = n; i += size(x, i); }
  };
  const reorder = (p, c, x, xb, i, ie, j, je, before) => {
    const byKey = new Map(), nodes = [], olds = [];
    for (; i < ie; i += size(x, i)) { byKey.set(key(x, i), nodes.length); nodes.push(c); olds.push(i); c = c.nextSibling; }
    const end = c, news = [], from = [], ends = [], prev = [];
    for (; j < je; j += size(b, j)) {
      const k = byKey.get(key(b, j)) ?? -1;
      news.push(j); from.push(k);
      if (k < 0) { prev.push(-1); continue; }
      byKey.delete(key(b, j));
      let lo = 0, hi = ends.length;
      while (lo < hi) { const m = (lo + hi) >> 1; if (from[ends[m]] < k) lo = m + 1; else hi = m; }
      prev.push(lo ? ends[lo - 1] : -1);
      ends[lo] = news.length - 1;
    }
    for (const k of byKey.values()) nodes[k].remove();
    const stay = new Set();
    for (let n = ends.at(-1) ?? -1; n >= 0; n = prev[n]) stay.add(n);
    let last = nodes.length ? null : null, place = news.length;
    // From the last to the first: the place before the one after is known.
    let after = end;
    for (let n = news.length - 1; n >= 0; n--) {
      const k = from[n];
      let node;
      if (k < 0) node = make(news[n], -1, null);
      else { node = nodes[k]; if (!equal(x, olds[k], b, news[n])) patch(node, x, xb, olds[k], news[n]); }
      if (k < 0 || !stay.has(n)) p.insertBefore(node, after);
      after = node;
    }
  };
  const show = (view) => {
    nw = view; b = new DataView(view.buffer, view.byteOffset, view.length);
    children(root, root.firstChild, a, old, 0, old.length, 0, nw.length);
    old = view.slice(); a = new DataView(old.buffer);
  };
  const listening = new Set();
  const listen = (type) => { if (listening.has(type)) return; listening.add(type); root.addEventListener(type, dispatch, true); };
  const step = (e) => { caught = 0; page = app.exports["frame.step"](page, e); if (caught & 1 && !frame) frame = requestAnimationFrame(() => { frame = 0; step(new Uint8Array([3, 0, 0, 0, 0, 0, 0, 0])); }); };
  const dispatch = (e) => {
    const path = [];
    for (let n = e.target; n !== root; n = n.parentNode) { let k = 0; for (let s = n.previousSibling; s; s = s.previousSibling) k++; path.push(k); }
    const out = new Uint8Array(32 + 8 * path.length + e.type.length), d = new DataView(out.buffer);
    d.setInt32(0, 257, true); d.setInt32(4, path.length, true); d.setInt32(24, e.type.length, true);
    path.reverse().forEach((k, i) => d.setInt32(32 + 8 * i, k, true));
    for (let i = 0; i < e.type.length; i++) out[32 + 8 * path.length + i] = e.type.charCodeAt(i);
    step(out);
  };
  const none = { params: ["i64"], result: "unit", fn: () => {} };
  const app = await loadVow(module, { imports: {
    frame: { show: { params: ["view"], result: "unit", fn: show } },
    "vow-ui": { effect: { params: ["i64", "i64", "i64", "str", "str", "str"], result: "unit", fn: () => {} }, cancel: none, caught: { params: ["i64"], result: "unit", fn: (w) => { caught |= w; } }, apply: { params: ["view", "view"], result: "unit", fn: () => {} } },
  } });
  page = app.exports["page.start"]("", "/");
  step(new Uint8Array([3, 1, 0, 0, 0, 0, 0, 0]));
}
