/**
 * vow-ui.js: runs a page written in Vow with std/ui.vow. No dependencies besides vow.js.
 *
 *   import { mount } from "./vow-ui.js";
 *   const page = await mount(document.getElementById("app"), fetch("app.wasm"), {
 *     name: "page",                                     // the exports are `page.start`, `page.step`, `page.stop`
 *     effects: { copy: (text) => navigator.clipboard.writeText(text) },   // for `ui.custom`
 *     imports: { .. },                                  // for `extern` procs of the program, as in vow.js
 *     failed: (error) => {},                            // the program ended: the page stays as it is
 *     processors: 4,                                    // for a program with threads, as in vow.js
 *     patience: 10000,                                  // a program that computes longer than this in one go is ended
 *   });
 *   page.stop();
 *
 * What is inside of the element belongs to the program. When a server has put the same page there as text, its
 * elements are kept, with what the user has already typed into them. The program is given the text of the `script`
 * with the id `vow-data` that is not inside of the element, and the address.
 *
 * The page is a WebAssembly module that computes what to change; this file changes it. Everything that it is told
 * comes as one list of operations, described in std/ui.vow. It listens to each kind of event once, on the element
 * itself, and tells the program where in the page it happened; the program looks up the message.
 *
 * This file goes into every page that `vow build --target web` makes. You may use, copy and
 * change it for any purpose, without conditions: web/LICENSE.
 * SPDX-License-Identifier: 0BSD
 */

import { loadVow } from "./vow.js";

const HTML = "http://www.w3.org/1999/xhtml", SVG = "http://www.w3.org/2000/svg", MATH = "http://www.w3.org/1998/Math/MathML";
const XLINK = "http://www.w3.org/1999/xlink";

// Taken from the prototypes: in a form with a field named `firstChild`, `form.firstChild` is that field.
const getter = (name) => Object.getOwnPropertyDescriptor(Node.prototype, name).get;
const firstOf = getter("firstChild"), lastOf = getter("lastChild"), nextOf = getter("nextSibling"), previousOf = getter("previousSibling");
const parentOf = getter("parentNode"), kindOf = getter("nodeType"), isConnected = getter("isConnected");
const setter = (name, of) => Object.getOwnPropertyDescriptor(of, name).set;
const setText = setter("textContent", Node.prototype), setMarkup = setter("innerHTML", Element.prototype);
const elementGetter = (name) => Object.getOwnPropertyDescriptor(Element.prototype, name).get;
const nameOf = elementGetter("localName"), spaceOf = elementGetter("namespaceURI"), attributesOf = elementGetter("attributes"), markupOf = elementGetter("innerHTML");
const { insertBefore, cloneNode, contains } = Node.prototype;
const { setAttribute, setAttributeNS, removeAttribute, getAttribute, closest, remove, moveBefore } = Element.prototype;
const removeNode = (n) => (kindOf.call(n) === 1 ? remove.call(n) : n.remove());

// What the program last said about an element: its live value, its live state, and the markup inside of it.
const VALUE = Symbol("value"), STATE = Symbol("state"), MARKUP = Symbol("markup");

/** The name of a key with its modifiers, as `html.on_key` of std/html.vow has it. */
function keyName(e) {
  const { key } = e;
  const letter = [...key].length === 1;
  const typed = letter && (e.getModifierState("AltGraph") || !(e.ctrlKey || e.altKey || e.metaKey));
  if (typed) return key;
  return (e.ctrlKey ? "Ctrl+" : "") + (e.altKey ? "Alt+" : "") + (e.shiftKey ? "Shift+" : "") + (e.metaKey ? "Meta+" : "") + (letter ? key.toLowerCase() : key);
}

/**
 * Calls `f` after so many milliseconds, or `again` and again, and gives a function that stops that. The browser's own timers take 31 bits, which
 * are 24 days, and with a longer time they call at once: so that is waited for in parts.
 */
const PART = 2 ** 31 - 1;
function timer(f, ms, again) {
  let t;
  const wait = (left) => { t = setTimeout(() => { if (left > PART) wait(left - PART); else { if (again) wait(ms); f(); } }, Math.min(left, PART)); };
  if (!again || ms > PART) wait(ms); else t = setInterval(f, ms);
  return () => clearTimeout(t); // an interval, too: both have the same list
}

const address = () => location.pathname + location.search + location.hash;

/** The text and the number that go with an event. */
function details(e, target) {
  const { type } = e;
  if (type === "submit") {
    const fields = [...new FormData(target, e.submitter)].map(([k, v]) => [k, typeof v === "string" ? v : v.name]);
    return [String(new URLSearchParams(fields)), 0];
  }
  if (type === "click") return [target instanceof Element ? (closest.call(target, "a[href]")?.getAttribute("href") ?? "") : "", target.checked ? 1 : 0];
  if (type === "popstate" || type === "hashchange") return [address(), 0];
  if (e instanceof CustomEvent) return [typeof e.detail === "string" ? e.detail : "", 0];
  if (type === "wheel") return ["", e.deltaY];
  if (e instanceof KeyboardEvent) return [keyName(e), e.repeat ? 1 : 0];
  const data = e.clipboardData ?? e.dataTransfer;
  if (data) return [data.getData("text/plain"), data.files.length];
  if ("value" in target) return [String(target.value), target.checked ? 1 : 0];
  return [target.isContentEditable ? target.textContent : "", 0];
}

// ----- Pages of std/ui/dom.vow -----

// The elements for the roles of `draw.Role` in their order, each with its ARIA role; then the headings and the field of several lines.
// A paragraph is no `p`: a parser of HTML ends that one before the first box in it, and the page of a server would have other elements.
const KINDS = ("div|div paragraph||button|a|button checkbox|button switch|button radio|div slider|input|main|nav|header|footer|section|article|aside|form|" +
  "div group|div toolbar|div search|ul list|li|div listbox|div option|div radiogroup|div tablist|button tab|div tabpanel|div menu|button menuitem|" +
  "dialog|div alert|div status|div tooltip|div table|div rowgroup|div row|div columnheader|div cell|div tree|div treeitem|img|svg|path|" +
  "div progressbar|div separator|label|h1|h2|h3|h4|h5|h6|textarea").split("|");
const ATTRIBUTES = ("aria-label aria-description id aria-labelledby aria-describedby aria-controls aria-activedescendant aria-checked aria-selected " +
  "aria-expanded aria-disabled aria-busy aria-invalid aria-required aria-modal aria-readonly aria-pressed aria-current aria-hidden aria-sort " +
  "aria-multiselectable aria-orientation aria-level aria-posinset aria-setsize aria-valuenow aria-valuemin aria-valuemax aria-rowindex aria-colindex " +
  "aria-rowcount aria-colcount aria-valuetext href target placeholder type rows src d data-roam data-target autocomplete for alt disabled readonly " +
  "viewBox data-grab inputmode tabindex data-lift").split(" ");
const DIALOG = 31, TABLE = 35, CELL = 39;
const KIT = Symbol.for("std/ui/dom");
// What can have the focus; and of that what the arrow keys lead to.
const FOCUS = "button:not([disabled]),a[href],input:not([disabled]),textarea:not([disabled]),[tabindex]";
const ENTRIES = "button,a[href],input,textarea,[role=slider],[role=option],[role=treeitem],[role=row][aria-selected],[role=cell],[role=gridcell]";

/**
 * What a page of std/ui/dom.vow needs besides the changes of its elements: layers above the page, the focus, and the events of docs/internals/ui.md.
 * `host` has what the page itself does: `step`, `attempt`, `schedule`, `redraw`, `keyName`, `encoder`, `touched`, `busy`.
 */
function kitOf(root, host) {
  // The looks are classes of the whole document, numbered by the program.
  if (document[KIT]) throw new Error("vow: one page of std/ui/dom at a time in a document; stop the other one first, or put this one in an iframe");
  document[KIT] = true;
  const theme = new CSSStyleSheet(), looks = new CSSStyleSheet();
  document.adoptedStyleSheets.push(theme, looks);
  root.classList.add("vow");
  if (parentOf.call(root) === document.body) document.body.classList.add("vow-page");
  const over = new AbortController();
  const models = []; // an empty element of each kind, to be copied
  const heard = new Set(); // the numbers of the events that the program wants to know
  const tables = new Set(), grids = new WeakSet(), groups = new Set(), stops = new Map(), LAST = Symbol("last");
  let layers = []; // what lies above the page, the topmost last
  let hooks = [];
  let held = null; // what is dragged, or may be
  let quiet = false; // the click after dragging
  let unit = 1; // one pixel of the program in those of the browser
  const measure = () => { unit = parseFloat(getComputedStyle(document.documentElement).fontSize) / 16 || 1; };
  const on = (target, type, f, options) => target.addEventListener(type, (e) => { if (!host.busy()) host.attempt(() => f(e)); }, { capture: true, signal: over.signal, ...options });
  const sizes = new ResizeObserver((all) => host.attempt(() => { for (const { target: e } of all) if (isConnected.call(e)) tell(13, e, { number: e.clientHeight / unit, bubbles: false }); }));

  // ----- Changing the page -----

  function model(kind) {
    const [tag, role] = KINDS[kind].split(" ");
    const e = tag === "svg" || tag === "path" ? document.createElementNS(SVG, tag) : document.createElement(tag);
    if (role) e.setAttribute("role", role);
    if (tag === "button") e.type = "button";
    if (tag === "form") e.noValidate = true;
    if (tag === "svg") e.setAttribute("preserveAspectRatio", "none");
    if (tag === "input") e.type = "text";
    if (role === "slider") e.tabIndex = 0;
    return (models[kind] = e);
  }

  /** A new element of this kind inside of `parent`, which is inside of those that `above` gives. */
  function make(kind, look, parent, above) {
    const e = cloneNode.call(models[kind] ?? model(kind), false);
    if (look) setAttribute.call(e, "class", `k${look}`);
    if (kind === DIALOG) hooks.push([2, e]);
    else if (kind === TABLE) { tables.add(e); other = true; }
    else if (kind === CELL) {
      if (parent !== row) { row = parent; inGrid = grids.has(parent) || grids.has(above().findLast((n) => tables.has(n))); }
      if (inGrid) setAttribute.call(e, "role", "gridcell");
    }
    return e;
  }

  /** The role that the program gave an element. */
  const roleOf = (e) => { const r = getAttribute.call(e, "role"); return r === "grid" ? "table" : r === "gridcell" ? "cell" : e.localName === "svg" || e.localName === "input" ? null : r; };

  /** Makes an element that is there one like the new `e`, and gives the attributes that it may keep. What the program says about it follows. */
  function adopt(old, e) {
    const has = new Set([...e.attributes].map((a) => a.name.toLowerCase()));
    if (layers.some((l) => l.e === old)) for (const n of ["style", "open", "popover"]) has.add(n);
    else removeAttribute.call(old, "style");
    if (!has.has("tabindex")) removeAttribute.call(old, "tabindex");
    stops.delete(old);
    for (const h of hooks) if (h[1] === e) h[1] = old; // a dialog is still to be shown
    if (getAttribute.call(e, "role") === "table") { tables.add(old); grids.delete(old); }
    for (const { name, value } of e.attributes) setAttribute.call(old, name, value);
    other = true;
    return has;
  }

  /** What an attribute, of which `x` is the number, says about the role of an element. Gives what else it now has. */
  function also(x, e) {
    if (x === 9 && e.localName === "input") { setAttribute.call(e, "role", "combobox"); setAttribute.call(e, "aria-autocomplete", "list"); return ["role", "aria-autocomplete"]; }
    else if (x === 6 || x === 20 || x === 40) other = true;
    else if (x === 50 && stops.has(e)) stops.set(e, "0");
    else if (x === 0 && e.localName === "svg") { setAttribute.call(e, "role", "img"); return ["role"]; }
    return [];
  }

  /** The element has the attribute no more. */
  function without(x, e) {
    if (x === 6 || x === 20 || x === 40) other = true;
    else if (x === 50 && stops.has(e)) stops.set(e, null);
    else if (x === 0 && e.localName === "svg") removeAttribute.call(e, "role");
    else if (x === 9 && e.localName === "input") { removeAttribute.call(e, "role"); removeAttribute.call(e, "aria-autocomplete"); }
  }

  // Whether a table may have become a grid or the other way round; the row that the last new cell went into, and whether that is in a grid.
  let other = false, row = null, inGrid = false;
  /** A table in which something can be chosen or the arrow keys move the focus is a grid to those who cannot see it, and its cells are those of a grid. */
  function regrid() {
    row = null;
    for (const g of groups) if (!isConnected.call(g)) other = true;
    if (!other) return;
    other = false;
    const mine = (n, t) => closest.call(n, "[role=table],[role=grid]") === t;
    for (const t of tables) {
      if (!isConnected.call(t)) { tables.delete(t); continue; }
      const is = ["aria-activedescendant", "aria-multiselectable", "data-roam"].some((n) => t.hasAttribute(n)) || [...t.querySelectorAll("[data-roam]")].some((n) => mine(n, t));
      if (is === grids.has(t)) continue;
      if (is) grids.add(t); else grids.delete(t);
      setAttribute.call(t, "role", is ? "grid" : "table");
      for (const c of t.querySelectorAll(is ? "[role=cell]" : "[role=gridcell]")) if (mine(c, t)) setAttribute.call(c, "role", is ? "gridcell" : "cell");
    }
  }

  let left = 0; // the first half of a place
  function place(e, what, y) {
    const { style } = e, none = y === -2147483648, px = `${(y / 100) * unit}px`;
    if (what === 1) style.width = none ? "" : px;
    else if (what === 2) style.height = none ? "" : px;
    else if (what === 3) left = px;
    else if (what === 4) style.translate = none ? "" : `${left} ${px}`;
    else if (what === 5) style.scale = none ? "" : y / 10000;
    else if (what === 6) style.opacity = none ? "" : y / 10000;
    else style.rotate = none ? "" : `${y / 10000}turn`;
  }

  function hook(kind, e, y) {
    if (kind === 7) { groups.add(e); other = true; } else hooks.push([kind & 255, e, y, kind >>> 8]);
  }

  // ----- Layers -----

  function show(e, layer) {
    layers.push({ e, back: around(document.activeElement), ...layer });
    if (layer.dialog) { if (getAttribute.call(e, "aria-modal") === "true") e.showModal(); else e.show(); } else { e.popover = "manual"; e.showPopover(); }
  }

  /** Puts the layers next to what they belong to. */
  function arrange() {
    for (const { e, y, z } of layers) {
      if (y === undefined) continue;
      const { style } = e, gap = z * unit, edge = 8;
      if (!e.vowBeside) {
        const across = y & 3, down = y >> 2;
        style.inset = `${down === 3 ? "auto" : `${gap}px`} ${across === 1 ? "auto" : `${gap}px`} ${down === 1 ? "auto" : `${gap}px`} ${across === 3 ? "auto" : `${gap}px`}`;
        style.marginInline = across === 2 ? "auto" : "";
        style.marginBlock = down === 2 ? "auto" : "";
        continue;
      }
      const a = parentOf.call(e).getBoundingClientRect(), side = y & 15, along = y >> 4;
      if (along === 3) style.minWidth = `${a.width}px`;
      style.maxWidth = `${innerWidth - 2 * edge}px`;
      const w = e.offsetWidth, h = e.offsetHeight, upright = side < 2;
      const start = upright ? a.left : a.top, end = upright ? a.right : a.bottom, own = upright ? w : h, room = upright ? innerWidth : innerHeight;
      let at = along === 1 ? (start + end - own) / 2 : along === 2 ? end - own : start;
      at = Math.max(edge, Math.min(at, room - edge - own));
      // The other side when there is more room.
      const [near, far, size, all] = upright ? [a.top, a.bottom, h, innerHeight] : [a.left, a.right, w, innerWidth];
      const after = all - far - gap - edge, before = near - gap - edge;
      const follows = side === 0 || side === 2 ? size <= after || before <= after : !(size <= before || after <= before);
      const to = Math.max(edge, follows ? far + gap : near - gap - Math.min(size, before));
      if (upright && size > (follows ? after : before)) style.maxHeight = `${follows ? after : before}px`;
      style.left = `${upright ? at : to}px`;
      style.top = `${upright ? to : at}px`;
      style.transformOrigin = upright ? `${(start + end) / 2 - at}px ${follows ? 0 : 100}%` : `${follows ? 0 : 100}% 50%`;
    }
  }

  /** An element and those around it, up to the page. */
  function around(e) {
    const all = [];
    for (let n = e; n && n !== root && n !== document.body; n = parentOf.call(n)) all.push(n);
    return all;
  }

  /**
   * After the page was changed: layers are shown or are gone, boxes are scrolled, and the focus goes where it has to. `was`: where it was, from the inside out.
   * `first`: the program has just taken over what a server sent. The style sheet of that goes, and who was in a field already stays there.
   */
  function settle(was, first) {
    if (first) document.querySelector("head > style#vow-look")?.remove();
    const mine = hooks;
    hooks = [];
    let last = null;
    for (const l of layers) if (!isConnected.call(l.e)) last ??= l;
    layers = layers.filter((l) => isConnected.call(l.e));
    const lost = () => document.activeElement === document.body || !document.activeElement;
    // Back to where the focus was, or near it when that is gone or cannot have it any more. Not near it in the picture of a server: who is typing would go on in another field.
    if (last || was.length) for (const n of [...(last?.back ?? []), ...(first ? was.slice(0, 1) : was)]) {
      if (first && !isConnected.call(n)) break;
      if (!lost()) break;
      if (!isConnected.call(n)) continue;
      n.focus({ preventScroll: true });
      if (lost()) [...n.querySelectorAll(FOCUS)].find((k) => k.tabIndex >= 0)?.focus({ preventScroll: true });
    }
    for (const [kind, e, y, z] of mine) {
      if (!isConnected.call(e)) continue;
      if (kind === 2) { if (!layers.some((l) => l.e === e)) show(e, { dialog: mine.every(([k, n]) => n !== e || (k !== 3 && k !== 4)) }); }
      else if (kind === 3 || kind === 4) {
        const l = layers.find((l) => l.e === e);
        e.vowBeside = kind === 3;
        if (l) { l.y = y & 255; l.z = y >>> 8; } else show(e, { y: y & 255, z: y >>> 8 });
      } else if (kind === 5) sizes.observe(e);
    }
    arrange();
    regrid();
    tune();
    for (const [kind, e, y, z] of mine) {
      if (kind === 6) {
        const from = y * unit, to = (y + z) * unit;
        if (from < e.scrollTop) e.scrollTop = from; else if (to > e.scrollTop + e.clientHeight) e.scrollTop = to - e.clientHeight;
      } else if (kind === 1 && isConnected.call(e) && !(first && was.length)) {
        e.focus();
        // In a box that cannot have the focus it goes to where Tab would stop first.
        if (document.activeElement !== e) [...e.querySelectorAll(FOCUS)].find((n) => n.tabIndex >= 0)?.focus();
      }
    }
  }

  // ----- The focus -----

  function entries(g) {
    const all = [...g.querySelectorAll(ENTRIES)].filter((e) => !e.disabled && getAttribute.call(e, "aria-disabled") !== "true"), known = new Set(all);
    return all.filter((e) => {
      for (let n = parentOf.call(e); n !== g; n = parentOf.call(n)) if (known.has(n) || n.hasAttribute("data-roam")) return false;
      return true;
    });
  }
  const marked = (e, names) => names.some((n) => { const v = getAttribute.call(e, n); return v !== null && v !== "false"; });

  /** In a box in which the arrow keys move the focus Tab stops once. */
  function tune() {
    const now = new Set();
    for (const g of groups) {
      if (!isConnected.call(g) || !g.hasAttribute("data-roam")) { groups.delete(g); continue; }
      const all = entries(g), stop = all.find((e) => e === g[LAST]) ?? all.find((e) => marked(e, ["aria-selected", "aria-checked"])) ?? all.find((e) => marked(e, ["aria-current"])) ?? all[0];
      for (const e of all) {
        const t = e === stop ? "0" : "-1", is = getAttribute.call(e, "tabindex");
        now.add(e);
        if (!stops.has(e)) stops.set(e, is);
        if (is !== t) setAttribute.call(e, "tabindex", t);
      }
    }
    // What is in no such box any more is as the program made it.
    for (const [e, was] of stops) if (!now.has(e)) { stops.delete(e); if (was === null) removeAttribute.call(e, "tabindex"); else setAttribute.call(e, "tabindex", was); }
  }

  /** What the arrow keys do in a box with `draw.roam`. Whether they did something. */
  function roam(e, target) {
    const g = closest.call(target, "[data-roam]");
    if (!g || target.localName === "textarea" || (target.localName === "input" && !["ArrowUp", "ArrowDown"].includes(e.key)) || e.ctrlKey || e.metaKey || e.altKey) return false;
    const axis = Number(getAttribute.call(g, "data-roam")), all = entries(g);
    const at = all.findIndex((n) => n.contains(target));
    const { key } = e;
    let to = -1;
    // With both directions the keys up and down lead to the same place of the next row.
    const rowOf = (n) => closest.call(n, "[role=row]"), row = axis === 3 && all[at] && rowOf(all[at]) !== all[at] ? rowOf(all[at]) : null;
    if (row && (key === "ArrowDown" || key === "ArrowUp")) {
      const step = key === "ArrowDown" ? 1 : -1, k = all.filter((n) => rowOf(n) === row).indexOf(all[at]);
      let i = at;
      while (all[i] && rowOf(all[i]) === row) i += step;
      if (all[i]) { const next = rowOf(all[i]), mine = all.filter((n) => rowOf(n) === next); to = all.indexOf(mine[Math.min(k, mine.length - 1)]); }
    } else if (axis === 1 && getAttribute.call(g, "role") === "tree" && (key === "ArrowRight" || key === "ArrowLeft")) {
      // In a tree they lead into an open branch and to the one around it.
      const level = (n) => Number(getAttribute.call(n, "aria-level") ?? 1);
      if (key === "ArrowLeft") to = all.findLastIndex((n, i) => i < at && level(n) < level(all[at]));
      else if (getAttribute.call(all[at], "aria-expanded") === "true") to = at + 1;
    } else if ((axis & 1 && key === "ArrowDown") || (axis & 2 && key === "ArrowRight")) to = (at + 1) % all.length;
    else if ((axis & 1 && key === "ArrowUp") || (axis & 2 && key === "ArrowLeft")) to = at < 1 ? all.length - 1 : at - 1;
    else if (key === "Home") to = 0;
    else if (key === "End") to = all.length - 1;
    else if ([...key].length === 1 && key !== " " && target.localName !== "input") {
      const letter = key.toLowerCase();
      for (let i = 1; i <= all.length && to < 0; i++) if (all[(at + i) % all.length].textContent.trim().toLowerCase().startsWith(letter)) to = (at + i) % all.length;
    }
    if (at < 0 || to < 0 || !all[to]) return false;
    g[LAST] = all[to];
    all[to].focus();
    tune();
    // Among radio buttons and tabs the keys choose, too.
    if (["radio", "tab"].includes(getAttribute.call(all[to], "role"))) tell(1, all[to]);
    return true;
  }

  // ----- Events -----

  /** Tells the program that the event `n` of `draw.On` happened to `target`. What it says is `how` of `draw.deliver`. */
  function tell(n, target, { key = "", text = "", number = 0, x = 0, y = 0, target: below = -1, bubbles = true } = {}) {
    if (!heard.has(n)) return 0;
    const how = host.step(encode());
    if (how !== 4) return how;
    host.redraw(true); // the page is not what it was shown as
    return host.step(encode()) & 3;

    function encode() {
      const path = [], way = [];
      const top = firstOf.call(root);
      let e = target === root ? top : target;
      for (; e && e !== top; e = parentOf.call(e)) {
        let k = 0;
        for (let s = previousOf.call(e); s; s = previousOf.call(s)) k++;
        path.push(k);
        way.push(e);
      }
      if (!e) return new Uint8Array(0); // it was removed by an earlier listener
      way.push(e);
      const names = host.encoder.encode(key), bytes = host.encoder.encode(text), from = 48 + 8 * path.length, keys = from + 8 * way.length;
      const out = new Uint8Array(keys + names.length + bytes.length), d = new DataView(out.buffer);
      const word = (at, a, b) => { d.setInt32(at, a, true); d.setInt32(at + 4, b, true); };
      word(0, 1 | (bubbles ? 256 : 0), path.length);
      d.setBigInt64(8, BigInt(Math.round(number) || 0), true);
      word(16, x / unit, y / unit);
      word(24, n, names.length);
      word(32, below, 0);
      d.setBigInt64(40, BigInt(Math.round(performance.now())), true);
      path.reverse().forEach((k, i) => word(48 + 8 * i, k, 0));
      // The places are for the events of the pointer and of keys.
      if (n < 3 || (n > 8 && n < 12) || n > 15) {
        way.reverse().forEach((e, i) => {
          const r = e.getBoundingClientRect(), at = from + 8 * i;
          [r.left, r.top].forEach((v, k) => d.setInt16(at + 2 * k, Math.max(-32768, Math.min(32767, Math.round(v / unit))), true));
          [r.width, r.height].forEach((v, k) => d.setUint16(at + 4 + 2 * k, Math.min(65535, Math.round(v / unit)), true));
        });
      }
      out.set(names, keys);
      out.set(bytes, keys + names.length);
      return out;
    }
  }

  const at = (e) => { let n = e.target; if (kindOf.call(n) !== 1) n = parentOf.call(n); return n; };

  on(root, "click", (e) => {
    if (quiet) { quiet = false; e.preventDefault(); return; }
    const target = at(e);
    const link = closest.call(target, "a[href]");
    if (link && (e.ctrlKey || e.metaKey || e.shiftKey || e.altKey || e.button)) return;
    host.touched.add(target);
    if (tell(1, target, { x: e.clientX, y: e.clientY, text: link ? getAttribute.call(link, "href") : "" })) e.preventDefault();
  });
  on(root, "dblclick", (e) => tell(17, at(e), { x: e.clientX, y: e.clientY }));
  on(root, "contextmenu", (e) => { if (tell(16, at(e), { x: e.clientX, y: e.clientY })) e.preventDefault(); });
  for (const [type, n] of [["input", 3], ["change", 4]]) on(root, type, (e) => {
    if (e.isComposing) return;
    host.touched.add(e.target);
    tell(n, e.target, { text: String(e.target.value ?? "") });
    host.schedule(); // the field shows what the program says
  });
  on(root, "compositionend", (e) => { host.touched.add(e.target); tell(3, e.target, { text: String(e.target.value ?? "") }); });
  on(root, "focusin", (e) => {
    const g = closest.call(e.target, "[data-roam]");
    if (g) { const mine = entries(g).find((n) => n.contains(e.target)); if (mine) { g[LAST] = mine; tune(); } }
    tell(5, e.target);
  });
  on(root, "focusout", (e) => { if (e.relatedTarget !== e.target) tell(6, e.target); });
  // A finger does not hover.
  on(root, "pointerenter", (e) => { if (e.pointerType !== "touch" && e.target !== root) tell(7, e.target, { bubbles: false }); });
  on(root, "pointerleave", (e) => { if (e.pointerType !== "touch" && e.target !== root) tell(8, e.target, { bubbles: false }); });
  on(root, "scroll", (e) => { if (e.target.nodeType === 1) tell(12, e.target, { number: e.target.scrollTop / unit, bubbles: false }); }, { passive: true });
  on(document, "scroll", () => arrange(), { passive: true });
  on(root, "submit", (e) => e.preventDefault());
  on(root, "cancel", (e) => e.preventDefault());

  on(document, "keydown", (e) => {
    if (e.isComposing) return;
    const inside = root.contains(e.target);
    if (!inside && e.target !== document.body) return;
    // Without a focus the first box of the page gets the keys.
    const target = inside && e.target !== root ? e.target : (firstOf.call(root)?.firstElementChild ?? firstOf.call(root)), key = host.keyName(e);
    if (!target) return;
    if (held?.moving && key === "Escape") { release(e, -1); e.preventDefault(); return; }
    if (tell(2, target, { key, text: key, number: e.repeat ? 1 : 0 })) { e.preventDefault(); return; }
    if (key === "Escape") {
      // Of a dialog that stays the browser would close it by itself.
      if (layers.some((l) => l.dialog)) e.preventDefault();
      for (const l of layers.toReversed()) if (tell(15, l.e, { bubbles: false })) { e.preventDefault(); break; } else if (l.dialog) break;
      return;
    }
    if (inside && roam(e, target)) { e.preventDefault(); return; }
    if (key === "Enter" && target.localName === "input") {
      const form = closest.call(target, "form");
      if (form && tell(14, form, { bubbles: false })) e.preventDefault();
    } else if ((key === "Enter" || key === " ") && !e.repeat && ["option", "treeitem", "row", "cell", "gridcell"].includes(getAttribute.call(target, "role"))) {
      if (tell(1, target)) e.preventDefault();
    }
  });

  // ----- The pointer -----

  /** How far the pointer is from the left edge of the box around what is dragged. */
  const along = (e, box) => (e.clientX - parentOf.call(box).getBoundingClientRect().left) / unit;

  /** The number of the `draw.target` below the pointer that is not in what is dragged. */
  function below(e) {
    for (const n of document.elementsFromPoint(e.clientX, e.clientY)) {
      if (held.box.contains(n)) continue;
      const t = root.contains(n) && closest.call(n, "[data-target]");
      if (t && !held.box.contains(t)) return Number(getAttribute.call(t, "data-target"));
    }
    return -1;
  }

  function hold(e) {
    held.moving = true;
    try { root.setPointerCapture(held.id); } catch {} // the finger is gone already
    getSelection()?.removeAllRanges();
  }
  function lift(e) {
    clearTimeout(held.timer);
    if (tell(18, held.target, { x: held.x, y: held.y, number: along({ clientX: held.x }, held.box) })) { hold(e); quiet = true; } else held = null;
  }
  function release(e, over) {
    const { target, x, y } = held;
    clearTimeout(held.timer);
    if (held.moving) tell(11, target, { x: e.clientX ?? x, y: e.clientY ?? y, number: along({ clientX: e.clientX ?? x }, held.box), target: over ?? below(e) });
    held = null;
    setTimeout(() => { quiet = false; });
  }
  on(document, "pointerdown", (e) => {
    quiet = false;
    // A press outside of the topmost layer, and then of the one below it.
    for (const l of layers.toReversed()) {
      const r = l.e.getBoundingClientRect(), shade = l.dialog && e.target === l.e && (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom);
      if (!shade && (l.e.contains(e.target) || (e.target instanceof Node && l.e.vowBeside && parentOf.call(l.e).contains(e.target)))) break;
      if (tell(15, l.e, { bubbles: false }) === 0 && l.dialog) break;
    }
    if (e.button !== 0 || held || !root.contains(e.target)) return;
    const target = at(e), base = { id: e.pointerId, target, x: e.clientX, y: e.clientY };
    const grab = closest.call(target, "[data-grab]"), free = closest.call(target, "[data-lift]");
    if (grab && tell(9, target, { x: e.clientX, y: e.clientY, number: along(e, grab) })) { held = { ...base, box: grab }; hold(e); }
    else if (free && !closest.call(target, "input,textarea")) {
      held = { ...base, box: free, touch: e.pointerType === "touch" };
      if (held.touch) held.timer = setTimeout(() => { if (held) host.attempt(() => lift(e)); }, 330);
    }
  });
  // What cannot have the focus itself, like the lines below a field in which one types, leaves it where it is.
  on(root, "mousedown", (e) => { const o = closest.call(at(e), "[role=option]"); if (o && !o.hasAttribute("tabindex")) e.preventDefault(); });
  on(document, "pointermove", (e) => {
    if (!held || e.pointerId !== held.id) return;
    if (!held.moving) {
      if (Math.hypot(e.clientX - held.x, e.clientY - held.y) < 4) return;
      if (held.touch) { clearTimeout(held.timer); held = null; return; } // it scrolls
      lift(e);
      if (!held) return;
    }
    tell(10, held.target, { x: e.clientX, y: e.clientY, number: along(e, held.box), target: below(e) });
  });
  on(document, "pointerup", (e) => { if (held && e.pointerId === held.id) release(e); });
  on(document, "pointercancel", (e) => { if (held && e.pointerId === held.id) release(e, -1); });
  on(document, "touchmove", (e) => { if (held?.moving) e.preventDefault(); }, { passive: false });
  on(document, "selectstart", (e) => { if (held?.moving) e.preventDefault(); });

  // ----- The screen -----

  const dark = matchMedia("(prefers-color-scheme: dark)"), calm = matchMedia("(prefers-reduced-motion: reduce)"), finger = matchMedia("(pointer: coarse)");
  // Kept, since asking for them makes the browser lay out the page.
  let width = 0, height = 0, set = 0;
  const look = () => {
    measure();
    [width, height] = [Math.round(innerWidth / unit), Math.round(innerHeight / unit)];
    set = (dark.matches ? 1 : 0) | (calm.matches ? 2 : 0) | (finger.matches ? 4 : 0);
  };
  look();
  for (const m of [dark, calm, finger]) m.addEventListener("change", () => { look(); host.schedule(); }, { signal: over.signal });
  on(window, "resize", () => { look(); arrange(); host.schedule(); });

  /** What the program is told before it draws. */
  function screen(anew) {
    const out = new Uint8Array(32), d = new DataView(out.buffer);
    d.setInt32(0, 3 | (anew ? 256 : 0), true);
    d.setBigInt64(8, BigInt(Math.round(performance.now())), true);
    d.setInt32(16, width, true);
    d.setInt32(20, height, true);
    d.setInt32(24, set, true);
    return out;
  }

  function stop() {
    over.abort();
    sizes.disconnect();
    delete document[KIT];
    document.adoptedStyleSheets = document.adoptedStyleSheets.filter((s) => s !== theme && s !== looks);
  }

  return { theme, looks, heard, make, roleOf, adopt, place, also, without, hook, around, settle, screen, stop };
}

// ----- Marks of std/ui/prose.vow -----

/** The effect of `std/ui/prose.vow`: does something to what is chosen in a field for Markdown. `text` is what, a space, and the id of the field. */
function markOf(text) {
  const space = text.indexOf(" "), what = text.slice(0, space), e = document.getElementById(text.slice(space + 1));
  if (e?.localName !== "textarea" || e.disabled || e.readOnly) throw new Error("There is no such field.");
  const all = e.value;
  let from = e.selectionStart, to = e.selectionEnd;
  e.focus();
  /** Puts `s` in place of what is between `a` and `b`, as typing does, so that it can be undone. */
  const write = (a, b, s, start, end) => {
    e.setSelectionRange(a, b);
    if (all.slice(a, b) !== s && !(document.execCommand(s ? "insertText" : "delete", false, s) && e.value === all.slice(0, a) + s + all.slice(b))) {
      e.value = all.slice(0, a) + s + all.slice(b);
      e.dispatchEvent(new Event("input", { bubbles: true }));
    }
    e.setSelectionRange(start, end);
  };
  if (what === "heading" || what === "list") {
    // The whole lines. An entry in a line that is empty is one that will be written.
    const sign = what === "list" ? "- " : "## ", other = what === "list" ? /^(\s*)([-*+] |\d+[.)] )/ : /^()(#{1,6} )/;
    if (to > from && all[to - 1] === "\n") to--;
    const a = from === 0 ? 0 : all.lastIndexOf("\n", from - 1) + 1, next = all.indexOf("\n", to), b = next < 0 ? all.length : next;
    const lines = all.slice(a, b).split("\n"), one = lines.length === 1;
    const has = lines.every((l) => !l.trim() || other.test(l)) && lines.some((l) => l.trim());
    const now = lines.map((l) => (has ? l.replace(other, "$1") : (one || l.trim()) && !other.test(l) ? sign + l : l)).join("\n");
    // In one line the cursor stays at its letter.
    const same = (k) => Math.max(a, a + now.length - (b - k));
    write(a, b, now, one ? same(from) : a, one ? same(to) : a + now.length);
    return e.value;
  }
  // Signs stand next to the words and not next to a gap.
  while (from < to && /\s/.test(all[from])) from++;
  while (from < to && /\s/.test(all[to - 1])) to--;
  if (what === "link") {
    // What stands in a link already, or in its address, is only its words then. A picture and a piece of code are none.
    const a = all.lastIndexOf("\n\n", from - 1) + 1, next = all.indexOf("\n\n", to), near = all.slice(a, next < 0 ? all.length : next);
    for (const m of near.matchAll(/\\[^]|(\x60+)(?!\x60)[^]*?(?<!\x60)\1(?!\x60)|\x60+|!?\[((?:\\[^]|[^\\[\]])*)\]\([^()\s]*\)/g)) {
      const start = a + m.index, end = start + m[0].length;
      if (m[2] === undefined || m[0][0] === "!" || from < start || to > end || (from === to && (from === start || to === end))) continue;
      write(start, end, m[2], start, start + m[2].length);
      return e.value;
    }
    const address = "https://", s = `[${all.slice(from, to)}](${address})`;
    // First the words, when there are none, and then the address.
    if (from === to) write(from, to, s, from + 1, from + 1); else write(from, to, s, from + s.length - 1 - address.length, from + s.length - 1);
    return e.value;
  }
  const one = what === "bold" ? 2 : 1;
  if (from === to) {
    // No word: a place for one. How many stars there are on both sides: 1 is italic, 2 bold, 3 both.
    let n = 0;
    while (n < 3 && from - n > 0 && all[from - n - 1] === "*" && all[to + n] === "*") n++;
    const now = n & one ? n - one : n + one;
    write(from - n, to + n, "*".repeat(2 * now), from - n + now, from - n + now);
    return e.value;
  }
  // The paragraphs that are touched, each as its letters and which of them are bold or italic. The signs of a list, a heading or a quote stand before the letters.
  const parts = [];
  let at = 0;
  for (const line of all.split("\n")) {
    const [sign] = /^(\s*(>|#{1,6}|[-*+]|\d+[.)])(\s+|$)(\[[ xX]\]\s+)?)*/.exec(line), last = parts.at(-1);
    if (last?.open && line.trim() && !sign) last.end = at + line.length; else parts.push({ start: at + sign.length, end: at + line.length, open: line.trim() && !/^\s*#/.test(line) });
    at += line.length + 1;
  }
  const touched = parts.filter((p) => p.start < to && p.end > from && all.slice(p.start, p.end).trim());
  for (const p of touched) {
    p.letters = lettersOf(all.slice(p.start, p.end));
    // Of a piece of code all or nothing; signs do nothing in it.
    p.mine = p.letters.filter((l) => l.text.trim() && p.start + l.at < to && p.start + l.at + l.text.length > from);
  }
  const mine = touched.flatMap((p) => p.mine), off = mine.every((l) => l.how & one);
  if (!mine.length) return e.value;
  for (const p of touched) {
    if (!p.mine.length) continue;
    const a = p.letters.indexOf(p.mine[0]), b = p.letters.indexOf(p.mine.at(-1));
    for (const l of p.letters.slice(a, b + 1)) l.how = off ? l.how & ~one : l.how | one;
  }
  // What is written back; the first and the last letter that were chosen are chosen again.
  let out = "", done = touched[0].start, start = 0, end = 0;
  for (const p of touched) {
    out += all.slice(done, p.start);
    done = p.end;
    if (!p.mine.length) { out += all.slice(p.start, p.end); continue; }
    const { text, places } = starsOf(p.letters), same = lettersOf(text);
    // Stars that would mean something else, as with words that overlap within a word: nothing is done.
    if (same.length !== p.letters.length || same.some((l, k) => l.text !== p.letters[k].text || (l.text.trim() && l.how !== p.letters[k].how))) return e.value;
    if (p.mine[0] === mine[0]) start = touched[0].start + out.length + places[p.letters.indexOf(mine[0])];
    if (p.mine.at(-1) === mine.at(-1)) end = touched[0].start + out.length + places[p.letters.indexOf(mine.at(-1))] + mine.at(-1).text.length;
    out += text;
  }
  write(touched[0].start, done, out, start, end);
  return e.value;
}

/**
 * The letters of a paragraph of Markdown without the stars that are signs: `text`, `at` where it stands, and `how`: 1 italic, 2 bold, 3 both. A piece of code, an address and what follows a
 * backslash are one letter each. Stars belong together as CommonMark says it.
 */
function lettersOf(s) {
  const all = [], runs = [];
  for (const m of s.matchAll(/\\[^]|(\x60+)(?!\x60)[^]*?(?<!\x60)\1(?!\x60)|\x60+|\]\([^()\s]*\)|<[a-zA-Z][^<>\s]*>|\*+|[^]/gu)) {
    const [text] = m, l = { text, at: m.index, how: 0 };
    if (/^\*+$/.test(text)) {
      const before = s[m.index - 1] ?? " ", after = s[m.index + text.length] ?? " ";
      const gap = (c) => /\s/.test(c), sign = (c) => /[\p{P}\p{S}]/u.test(c);
      const opens = !gap(after) && (!sign(after) || gap(before) || sign(before)), closes = !gap(before) && (!sign(before) || gap(after) || sign(after));
      const stars = Array.from(text, (c, k) => ({ text: c, at: m.index + k, how: 0, n: all.length + k }));
      all.push(...stars);
      runs.push({ opens, closes, size: stars.length, stars });
    } else all.push(l);
  }
  // `marks`: how many pairs of one and of two stars begin (or end, below 0) before a letter.
  const gone = new Set(), open = [], marks = [0, 1, 2].map(() => new Int32Array(all.length + 1));
  for (const r of runs) {
    while (r.closes && r.stars.length) {
      const k = open.findLastIndex((o) => !((o.closes || r.opens) && (o.size + r.size) % 3 === 0 && (o.size % 3 || r.size % 3)));
      if (k < 0) break;
      const o = open[k], n = o.stars.length > 1 && r.stars.length > 1 ? 2 : 1;
      open.length = k + 1;
      const a = o.stars.splice(-n), b = r.stars.splice(0, n);
      marks[n][a[0].n]++;
      marks[n][b[0].n]--;
      for (const l of [...a, ...b]) gone.add(l);
      if (!o.stars.length) open.pop();
    }
    if (r.opens && r.stars.length) open.push(r);
  }
  let one = 0, two = 0;
  all.forEach((l, k) => { one += marks[1][k]; two += marks[2][k]; l.how = (one > 0 ? 1 : 0) + (two > 0 ? 2 : 0); });
  return all.filter((l) => !gone.has(l));
}

/** The text of letters with stars for how they look, and where each letter stands in it. */
function starsOf(letters) {
  const how = letters.map((l) => l.how);
  // No star next to a gap.
  for (const one of [1, 2]) for (let k = 0; k < how.length; k++) if (how[k] & one) {
    const a = k;
    while (how[k] & one) k++;
    let b = k;
    for (let i = a; i < b && !letters[i].text.trim(); i++) how[i] &= ~one;
    while (b > a && !letters[b - 1].text.trim()) how[--b] &= ~one;
  }
  const until = (k, one) => { while (how[k] & one) k++; return k; };
  const places = [], open = [];
  let text = "";
  for (let k = 0; k <= letters.length; k++) {
    const now = how[k] ?? 0;
    // What ends here, and what stands inside of it.
    while (open.some((n) => !(now & n))) text += "*".repeat(open.pop());
    for (const n of [1, 2].filter((n) => now & n && !open.includes(n)).sort((a, b) => until(k, b) - until(k, a) || a - b)) { open.push(n); text += "*".repeat(n); }
    if (k < letters.length) { places.push(text.length); text += letters[k].text; }
  }
  return { text, places };
}

// ----- Files of std/ui/files.vow -----

/**
 * The effects of `std/ui/files.vow`. Each is given what the program asks as JSON, and a signal that says when nobody waits any more. It gives a text, an array of whether it went well, a
 * number and a text, or null when there is nothing to say. The program names a file by its number, so only what it still has in its list can be read or sent.
 */
function filesOf() {
  const files = new Map(); // by number: the file, and the key of the choice that it is from
  let last = 0;
  let asked = null; // kept, since the browser forgets an element that nobody has, with its dialog
  const file = (id) => { const f = files.get(id)?.[0]; if (!f) throw new Error("There is no such file."); return f; };
  /** Reads all of `f`, into `bytes` if they are wanted. A Chromium reads no file that has changed since it was chosen. A Firefox reads what is there now, and sends
   * a longer one without its end and never ends with a shorter one, so the bytes are counted. */
  const pass = async (f, bytes) => {
    const reader = f.stream().getReader();
    let n = 0;
    try {
      for (let part; !(part = await reader.read()).done; n += part.value.length) {
        if (n + part.value.length > f.size) throw new Error("longer");
        bytes?.set(part.value, n);
      }
      if (n < f.size) throw new Error("shorter");
    } catch {
      reader.cancel().catch(() => {});
      throw new Error(`${f.name} could not be read. It may have changed since it was chosen.`);
    }
  };
  return {
    "files.choose": (text, signal) => new Promise((done, failed) => {
      const { key, kinds, many } = JSON.parse(text);
      if (navigator.userActivation?.isActive === false) { failed(new Error("A file can only be chosen right after a press or a key.")); return; }
      asked = document.createElement("input");
      Object.assign(asked, { type: "file", accept: kinds, multiple: many });
      asked.addEventListener("change", (e) => {
        // Nobody waits for these any more, and the program still has those before.
        if (signal?.aborted) return;
        for (const [id, [, k]] of files) if (k === key) files.delete(id);
        done(JSON.stringify([...e.target.files].map((f) => { files.set(++last, [f, key]); return { id: last, name: f.name, size: f.size, kind: f.type }; })));
      });
      asked.addEventListener("cancel", () => done(null));
      asked.click();
    }),
    "files.read": async (text) => {
      const { id, most } = JSON.parse(text), f = file(id);
      if (f.size > most) throw new Error(`${f.name} has ${f.size} bytes, and ${most} are allowed.`);
      const bytes = new Uint8Array(f.size);
      await pass(f, bytes);
      try { return new TextDecoder("utf-8", { fatal: true }).decode(bytes); } catch { throw new Error(`${f.name} is not text in UTF-8.`); }
    },
    "files.send": async (text, signal) => {
      const { ids, url } = JSON.parse(text), body = new FormData();
      if (!ids.length) throw new Error("No file is chosen.");
      for (const f of ids.map(file)) { await pass(f); body.append("file", f, f.name); }
      const r = await fetch(url, { method: "POST", headers: { accept: "application/json, text/plain;q=0.9, */*;q=0.1" }, body, signal });
      return [r.ok, r.status, await r.text()];
    },
  };
}

// ----- A page -----

export async function mount(root, module, { name = "page", effects = {}, imports = {}, failed, processors, patience } = {}) {
  const encoder = new TextEncoder(), decoder = new TextDecoder("utf-8", { ignoreBOM: true });
  let page = null; // the handle of the program's state
  let applying = false, frame = 0, stopped = false;
  let adopting = false, foreign = false; // whether the page is compared with what is there; whether something else changed it
  let caught = 0; // what the program said about the event that it is handling
  let first = true; // whether the program has not drawn yet
  const touched = new Set(); // elements whose live value the user may have changed since the last frame
  const differing = []; // elements that the user changed before the program ran
  const running = new Map(); // effects that may still give a result: how to end each
  const channels = new Map(); // of std/work.vow, by number: the effect that listens to each
  const sockets = new Map(); // what sends a text over the connection of each effect that is one
  let lastChannel = 0;
  let later = []; // effects that wait for the next frame
  const listening = new Map(); // events listened to: whether their listener may prevent
  const scrolled = new Set(); // elements that the user scrolled
  let kit = null; // for a page of std/ui/dom.vow
  const ours = { ...filesOf(), "prose.mark": async (text) => markOf(text) }; // the effects of the library

  // ----- Changing the page -----

  function setValue(e, value) {
    if (e.value === value || e.type === "file") return;
    const at = e === document.activeElement ? e.selectionStart : null;
    e.value = value;
    if (at !== null) try { e.setSelectionRange(at, at); } catch {} // an input without a text cursor
  }

  /** Makes what a field shows the same as what the program last said. */
  function assert(e) {
    if (VALUE in e) setValue(e, e[VALUE]);
    const all = e.localName === "select" ? e.options : e.type === "radio" ? root.querySelectorAll("input[type=radio]") : [e];
    for (const o of all) if (STATE in o) { const p = o.localName === "option" ? "selected" : "checked"; if (o[p] !== o[STATE]) o[p] = o[STATE]; }
  }

  function create(tag, parent) {
    const outer = spaceOf.call(parent);
    const space = tag === "svg" ? SVG : tag === "math" ? MATH : outer === HTML || nameOf.call(parent) === "foreignObject" ? HTML : outer;
    return space === HTML ? document.createElement(tag) : document.createElementNS(space, tag);
  }

  function put(e, key, value) {
    if (key.startsWith("xlink:")) setAttributeNS.call(e, XLINK, key, value); else setAttribute.call(e, key, value);
  }

  /** Puts the node `n` before `c` in `p`, where it was somewhere else. */
  function move(p, n, c) {
    if (n === c) return;
    if (moveBefore && isConnected.call(n)) { moveBefore.call(p, n, c); return; }
    const places = [...scrolled].filter((e) => n.contains(e)).map((e) => [e, e.scrollLeft, e.scrollTop]);
    insertBefore.call(p, n, c);
    for (const [e, left, top] of places) { e.scrollLeft = left; e.scrollTop = top; }
  }

  function apply(ops, texts) {
    const words = new Int32Array(ops.buffer, ops.byteOffset, ops.length >> 2);
    const all = decoder.decode(texts);
    let at = 0;
    const text = (n) => all.slice(at, (at += n));
    // The open element and the child before which something is done; those further out; lists of children.
    let p = root, c = firstOf.call(root);
    const outer = [], lists = [];
    let list = null;
    // The elements that the open one is inside of. New ones are not in the page before they are complete, so that they cannot be asked for it.
    const above = () => outer.filter((_, k) => (adopting ? k % 3 === 1 : k % 2 === 0));
    // While adopting: the attributes that the open element should have, or null when it is new.
    let has = null;
    // While adopting: the fields that were there, by their ids. What somebody typed into one or ticked is meant for that field and for no other.
    const fields = new Map();
    if (adopting) for (const e of root.querySelectorAll("input[id],textarea[id],select[id]")) if (!fields.has(e.id)) fields.set(e.id, e);
    /** The attributes `id`, `name` and `type` that the operations after the one at `i` give to the element that it opens. */
    const named = (i) => {
      const r = { id: "", name: "", type: "text" };
      for (let from = at; ; ) {
        i += 2;
        const w = words[i], kind = w & 255, x = w >>> 8, y = words[i + 1];
        const key = kind === 5 ? all.slice(from, from + x).toLowerCase() : kind === 27 ? ATTRIBUTES[x] : "";
        if (kind === 5 || kind === 6 || kind === 12) from += x;
        if (Object.hasOwn(r, key)) r[key] = all.slice(from, from + y);
        if (kind === 5 || kind === 20 || kind === 22 || kind === 27) from += y;
        else if (![6, 12, 21, 23, 24, 28, 29, 30].includes(kind)) return r;
      }
    };
    /** Whether the element that the operation at `i` opens is there already. Then it is `c`. `fits`: whether an element is of the right kind. */
    const there = (i, fits) => {
      const { id, name, type } = named(i), old = fields.get(id);
      if (old && old !== c && fits(old)) {
        // It stood somewhere else.
        for (let k = 0; k < outer.length; k++) if (outer[k] === old) outer[k] = nextOf.call(old);
        if (isConnected.call(p)) move(p, old, c); else insertBefore.call(p, old, c);
        c = old;
      }
      if (!c || kindOf.call(c) !== 1 || !fits(c) || (getAttribute.call(c, "id") ?? "") !== id) return false;
      if (!id && /^(input|textarea|select)$/.test(nameOf.call(c)) && ((getAttribute.call(c, "name") ?? "") !== name || (getAttribute.call(c, "type") ?? "text") !== type)) return false;
      fields.delete(id);
      return true;
    };
    for (let i = 0; i < words.length; i += 2) {
      const w = words[i], x = w >>> 8, y = words[i + 1];
      switch (w & 255) {
        case 1: for (let n = y; n > 0; n--) c = nextOf.call(c); break;
        case 2: outer.push(p, c); p = c; c = firstOf.call(p); break;
        case 3: c = nextOf.call(outer.pop()); p = outer.pop(); break;
        case 4: c.data = text(y); c = nextOf.call(c); break;
        case 5: {
          const key = text(x), value = text(y);
          if (has) { has.add(key.toLowerCase()); if (getAttribute.call(p, key) === value) break; }
          put(p, key, value);
          break;
        }
        case 6: removeAttribute.call(p, text(x)); break;
        case 7: {
          const tag = text(x);
          if (adopting) {
            while (c && kindOf.call(c) === 8) { const n = c; c = nextOf.call(c); n.remove(); }
            outer.push(has);
            if (there(i, (c) => nameOf.call(c) === (spaceOf.call(c) === HTML ? tag.toLowerCase() : tag))) {
              outer.push(p, c); p = c; c = firstOf.call(p); has = new Set();
              break;
            }
            has = null;
          }
          outer.push(p, c); p = create(tag, p); c = null;
          break;
        }
        case 8: {
          const e = p;
          if (has) {
            if (nameOf.call(e) !== "textarea" && !(MARKUP in e)) while (c) { const n = c; c = nextOf.call(c); removeNode(n); }
            for (const a of [...attributesOf.call(e)]) if (!has.has(a.name.toLowerCase())) removeAttribute.call(e, a.name);
            c = nextOf.call(outer.pop()); p = outer.pop();
          } else { c = outer.pop(); p = outer.pop(); insertBefore.call(p, e, c); }
          if (adopting) has = outer.pop();
          break;
        }
        case 9: {
          const s = text(y);
          if (adopting) {
            while (c && kindOf.call(c) === 8) { const n = c; c = nextOf.call(c); n.remove(); }
            if (c && kindOf.call(c) === 3) { if (c.data !== s) c.data = s; c = nextOf.call(c); break; }
          }
          insertBefore.call(p, document.createTextNode(s), c);
          break;
        }
        case 10: {
          const e = cloneNode.call(c ? previousOf.call(c) : lastOf.call(p), true);
          outer.push(p, c); p = e; c = firstOf.call(e);
          break;
        }
        case 11:
          // All children at once are gone faster than one after the other.
          if (y > 8 && !previousOf.call(c) && p.childNodes.length === y) { setText.call(p, ""); c = null; break; }
          for (let n = y; n > 0; n--) { const e = c; c = nextOf.call(c); removeNode(e); }
          break;
        case 12: listen(text(x), y === 1); break;
        case 13: {
          list = [];
          let n = c;
          for (let k = y; k > 0; k--) { list.push(n); n = nextOf.call(n); }
          list.end = n;
          lists.push(list);
          break;
        }
        case 14: if (c === list[y]) c = nextOf.call(c); removeNode(list[y]); break;
        case 15: c = list[y]; break;
        case 16: move(p, list[y], c); c = list[y]; break;
        case 17: c = list.end; lists.pop(); list = lists.at(-1) ?? null; break;
        case 18: {
          const s = text(y);
          if (has && !(MARKUP in p)) {
            const t = document.createElement("template");
            t.innerHTML = s;
            if (t.innerHTML === markupOf.call(p)) p[MARKUP] = s;
          }
          if (p[MARKUP] !== s) { setMarkup.call(p, s); p[MARKUP] = s; }
          c = null;
          break;
        }
        case 19: {
          const s = text(y);
          if (!has || p.textContent !== s) setText.call(p, s);
          c = null;
          break;
        }
        case 20: {
          const s = text(y);
          if (x === 1) { delete p[VALUE]; break; }
          p[VALUE] = s;
          if (has && (!kit || first) && p.value !== s && p.value !== p.defaultValue) differing.push(p); else setValue(p, s);
          if (has) has.add("value");
          break;
        }
        case 21: {
          const key = x === 1 ? "checked" : "selected", start = x === 1 ? "defaultChecked" : "defaultSelected";
          if (y === 2) { delete p[STATE]; break; }
          p[STATE] = y === 1;
          if (has && p[key] !== p[STATE] && p[key] !== p[start]) differing.push(p); else p[key] = p[STATE];
          if (has) has.add(key);
          break;
        }
        // Pages of std/ui/dom.vow.
        case 22: kit.looks.insertRule(text(y), kit.looks.cssRules.length); break;
        case 23: if (x) removeAttribute.call(p, "class"); else setAttribute.call(p, "class", `k${y}`); break;
        case 24: if (has) has.add("style"); kit.place(p, x, y); break;
        case 25: {
          const e = kit.make(y, x, p, above);
          if (adopting) {
            while (c && kindOf.call(c) === 8) { const n = c; c = nextOf.call(c); n.remove(); }
            outer.push(has);
            if (there(i, (c) => nameOf.call(c) === nameOf.call(e) && kit.roleOf(c) === kit.roleOf(e))) {
              outer.push(p, c); p = c; c = firstOf.call(p); has = kit.adopt(p, e);
              if (x) { has.add("class"); setAttribute.call(p, "class", `k${x}`); }
              break;
            }
            has = null;
          }
          outer.push(p, c); p = e; c = null;
          break;
        }
        case 26: kit.theme.replaceSync(text(y)); break;
        case 27: { const key = ATTRIBUTES[x]; if (has) has.add(key.toLowerCase()); setAttribute.call(p, key, text(y)); for (const n of kit.also(x, p)) has?.add(n); break; }
        case 28: removeAttribute.call(p, ATTRIBUTES[x]); kit.without(x, p); break;
        case 29: kit.hook(x, p, y); break;
        case 30: kit.heard.add(y); break;
        case 31: firstOf.call(c).data = text(y); c = nextOf.call(c); break;
      }
    }
    // What else a server or something else has put after the page.
    if (adopting) while (c) { const n = c; c = nextOf.call(c); removeNode(n); }
  }

  // ----- Events -----

  function listen(type, prevent) {
    const old = listening.get(type);
    if (old === prevent || old === true) return;
    if (old !== undefined) root.removeEventListener(type, dispatch, { capture: true });
    root.addEventListener(type, dispatch, { capture: true, passive: !prevent });
    listening.set(type, prevent);
  }

  /** Gives the program one event or result, as std/ui.vow describes it. Returns what it said about it. */
  function step(event) {
    caught = 0;
    const p = page;
    page = null;
    page = app.exports[`${name}.step`](p, event);
    if (caught & 1) schedule();
    return caught;
  }

  function attempt(f) {
    if (stopped) return 0;
    try { return f(); } catch (error) {
      stop(false);
      if (failed) failed(error); else console.error(error);
      return 0;
    }
  }

  function numbers(d, number, x, y, from) {
    d.setBigInt64(from, BigInt(Math.trunc(number) || 0), true);
    d.setInt32(from + 8, x, true);
    d.setInt32(from + 12, y, true);
  }

  function dispatch(e) {
    if (applying || stopped || e.isComposing) return;
    let target = e.target;
    if (kindOf.call(target) !== 1) target = parentOf.call(target);
    if (e.type === "click" && (e.ctrlKey || e.metaKey || e.shiftKey || e.altKey || e.button) && closest.call(target, "a[href]")) return;
    if (e.type === "input" || e.type === "change" || e.type === "click") touched.add(target);
    attempt(() => {
      if (observer.takeRecords().some(strange)) foreign = true;
      if (foreign) draw(true);
      let what = step(encode(e, target));
      // The page is not what it was shown as, and the program found out before the observer did.
      if (what === 4) { draw(true); what = step(encode(e, target)); }
      if (what & 2) e.preventDefault();
    });
  }

  function encode(e, target) {
    const path = [];
    for (let n = target; n !== root; n = parentOf.call(n)) {
      if (!n) return new Uint8Array(0); // it was removed by an earlier listener
      let k = 0;
      for (let s = previousOf.call(n); s; s = previousOf.call(s)) k++;
      path.push(k);
    }
    const [text, number] = details(e, target);
    const type = encoder.encode(e.type), key = encoder.encode(e instanceof KeyboardEvent ? text : ""), bytes = encoder.encode(text);
    const from = 32 + path.length * 8;
    const out = new Uint8Array(from + type.length + key.length + bytes.length), d = new DataView(out.buffer);
    d.setInt32(0, 1 | (e.bubbles ? 256 : 0), true);
    d.setInt32(4, path.length, true);
    numbers(d, number, e.clientX ?? 0, e.clientY ?? 0, 8);
    d.setInt32(24, type.length, true);
    d.setInt32(28, key.length, true);
    path.reverse().forEach((k, i) => d.setInt32(32 + i * 8, k, true));
    out.set(type, from);
    out.set(key, from + type.length);
    out.set(bytes, from + type.length + key.length);
    return out;
  }

  // ----- Frames -----

  /** Whether a change of the document came from somewhere else than this file. */
  const strange = (r) => {
    for (let n = r.target; n && n !== root; n = parentOf.call(n)) if (MARKUP in n) return false;
    return true;
  };
  const observer = new MutationObserver((records) => { if (records.some(strange)) { foreign = true; schedule(); } });

  function schedule() { if (!frame && !stopped) frame = requestAnimationFrame(() => { frame = 0; attempt(() => draw(false)); }); }

  /** Shows the state now. `anew`: every element is compared with what the program says. */
  function draw(anew) {
    if (observer.takeRecords().some(strange)) foreign = true;
    observer.disconnect();
    const active = document.activeElement;
    const inside = active && active !== document.body && root.contains(active);
    const from = inside ? active.selectionStart : null, to = inside ? active.selectionEnd : null;
    const near = kit && inside ? kit.around(active) : [];
    // What a button of a server says, which has no name but that.
    const words = (e) => (e.id || "value" in e && e.localName !== "button" ? "" : `${getAttribute.call(e, "aria-label") ?? ""} ${e.textContent}`);
    const spoke = first && inside ? words(active) : null;
    applying = true;
    adopting = anew || foreign;
    try { step(kit ? kit.screen(adopting) : new Uint8Array([3, adopting ? 1 : 0, 0, 0, 0, 0, 0, 0])); if (kit) kit.settle(near, first); } finally {
      applying = adopting = foreign = first = false;
      observer.observe(root, { childList: true, characterData: true, subtree: true });
    }
    for (const e of touched) assert(e);
    touched.clear();
    if (inside && document.activeElement !== active && active.isConnected && (!kit || document.activeElement === document.body)) {
      applying = true;
      active.focus({ preventScroll: true });
      if (from !== null) try { active.setSelectionRange(from, to); } catch {}
      applying = false;
    }
    if (spoke !== null && document.activeElement === active && words(active) !== spoke) { applying = true; active.blur(); applying = false; } // it is another button now
    if (caught & 8) schedule(); // something moves
    const effects = later;
    later = [];
    for (const f of effects) f();
  }

  // ----- Effects -----

  function answer(id, ok, number, text, x = 0, y = 0) {
    if (!running.has(id)) return 0; // it was ended, or another one took its place
    const bytes = encoder.encode(text), from = kit ? 40 : 32, out = new Uint8Array(from + bytes.length), d = new DataView(out.buffer);
    d.setInt32(0, (kit ? 4 : 2) | (ok ? 0 : 256), true);
    d.setInt32(8, id, true);
    numbers(d, number, x, y, 16);
    if (kit) d.setBigInt64(32, BigInt(Math.round(performance.now())), true);
    out.set(bytes, from);
    return attempt(() => step(out));
  }
  const once = (id, ...rest) => { answer(id, ...rest); running.delete(id); };
  // Results never come while the program is still in the step that asked for them.
  const soon = (f) => queueMicrotask(() => { if (!stopped) f(); });
  const said = (error) => (error instanceof Error ? error.message : String(error));

  async function request(id, method, url, body) {
    const stop = new AbortController();
    running.set(id, () => stop.abort());
    let result;
    try {
      const headers = { accept: "application/json, text/plain;q=0.9, */*;q=0.1" };
      if (body) headers["content-type"] = "application/json";
      const signal = AbortSignal.any([stop.signal, AbortSignal.timeout(30000)]);
      const r = await fetch(url, { method, headers, body: body || undefined, signal });
      result = [r.ok, r.status, await r.text()];
    } catch (error) { result = [false, 0, said(error)]; }
    once(id, ...result);
  }

  function hear(id, type, key) {
    const f = (e) => {
      if (type === "keydown" && (e.isComposing || (key && keyName(e) !== key))) return;
      if (key) e.preventDefault();
      const [text, number] = details(e, e.target);
      const size = type === "resize";
      answer(id, true, number, text, size ? innerWidth : (e.clientX ?? 0), size ? innerHeight : (e.clientY ?? 0));
    };
    // The addresses that the program itself goes to are told in the same way.
    f.address = type === "popstate" ? () => answer(id, true, 0, address()) : null;
    window.addEventListener(type, f);
    const end = () => window.removeEventListener(type, f);
    end.address = f.address;
    running.set(id, end);
  }

  /** A text from a channel of the program, or its end. Whether the page still listens. */
  function tell(channel, over, text) {
    const id = channels.get(channel);
    if (id === undefined) return false;
    if (over) channels.delete(channel);
    (over ? once : answer)(id, !over, 0, text);
    return channels.has(channel);
  }

  /** A connection for messages in both directions. */
  function socket(id, url) {
    let ws, waiting = [];
    const over = (code, why) => { sockets.delete(id); once(id, false, code, why); };
    running.set(id, () => { sockets.delete(id); ws?.close(); });
    try {
      const whole = new URL(url, location.href);
      whole.protocol = whole.protocol.replace("http", "ws");
      ws = new WebSocket(whole);
    } catch (error) { soon(() => over(1006, said(error))); return; }
    sockets.set(id, (text) => { if (waiting) waiting.push(text); else ws.send(text); });
    ws.onopen = () => { for (const text of waiting) ws.send(text); waiting = null; };
    ws.onmessage = (e) => {
      if (typeof e.data === "string") answer(id, true, 0, e.data);
      else { ws.close(); over(1003, "a message that is no text"); }
    };
    ws.onclose = (e) => over(e.code, e.reason || (e.code === 1006 ? "no connection" : ""));
  }

  function events(id, url, type) {
    const from = new EventSource(url);
    running.set(id, () => from.close());
    from.addEventListener(type, (e) => { if (e instanceof MessageEvent) answer(id, true, 0, e.data); });
    from.addEventListener("error", () => { if (from.readyState === EventSource.CLOSED) once(id, false, 0, "no events"); });
  }

  /** The element that a fragment of an address names, if any. */
  function named(fragment) {
    try { return fragment && document.getElementById(decodeURIComponent(fragment)); } catch { return document.getElementById(fragment); }
  }

  const start = {
    1: (id, _, method, url, body) => soon(() => request(id, method, url, body)),
    2: (id, ms) => running.set(id, timer(() => once(id, true, 0, ""), ms, false)),
    3: (id, ms) => running.set(id, timer(() => answer(id, true, 0, ""), ms, true)),
    // From a channel when there is the number of one, else from the window.
    4: (id, channel, type, key) => {
      if (!channel) { hear(id, type, key); return; }
      channels.set(channel, id);
      running.set(id, () => channels.delete(channel));
    },
    5: (id, _, kind, text) => {
      const stop = new AbortController(), own = Object.hasOwn(effects, kind) ? effects : ours;
      running.set(id, () => stop.abort());
      soon(async () => {
        try {
          if (!Object.hasOwn(own, kind)) throw new Error(`mount was given no effect "${kind}"`);
          const r = own === ours ? await ours[kind](text, stop.signal) : await effects[kind](text);
          if (own === ours && r === null) running.delete(id); else if (own === ours && Array.isArray(r)) once(id, ...r); else once(id, true, 0, String(r ?? ""));
        } catch (error) { once(id, false, 0, said(error)); }
      });
    },
    6: (id, _, key) => {
      running.set(id, () => {});
      soon(() => {
        let value = null;
        try { value = localStorage.getItem(key); } catch {} // there is no storage here
        once(id, value !== null, 0, value ?? "");
      });
    },
    8: (id, one, url, type) => { if (one) events(id, url, type); else socket(id, url); },
    9: (id, _, text) => sockets.get(id)?.(text),
    10: (_, __, key, value) => { try { localStorage.setItem(key, value); } catch (error) { console.warn(`"${key}" was not stored: ${said(error)}`); } },
    11: (_, __, key) => { try { localStorage.removeItem(key); } catch {} },
    12: (_, __, url) => {
      try { history.pushState(null, "", url); } catch (error) { console.error(error); return; }
      later.push(() => { const e = named(location.hash.slice(1)); if (e) e.scrollIntoView(); else scrollTo(0, 0); });
      soon(() => { for (const end of [...running.values()]) end.address?.(); });
    },
    13: (_, __, url) => { try { history.replaceState(null, "", url); } catch (error) { console.error(error); } },
    14: (_, n) => history.go(-n),
    15: (_, __, url) => location.assign(url),
    16: (_, all, id) => later.push(() => { const e = document.getElementById(id); e?.focus(); if (all === 1) e?.select?.(); }),
    17: (_, __, id) => later.push(() => document.getElementById(id)?.scrollIntoView({ block: "nearest" })),
    18: (_, __, title) => { document.title = title; },
  };

  const app = await loadVow(module, {
    processors,
    patience,
    usually: 10000,
    ended: (error) => attempt(() => { throw error; }), // by one of its threads
    imports: {
      ...imports,
      // A module imports only what its program can need: one without effects has no `effect`.
      "vow-ui": {
        apply: { params: ["view", "view"], result: "unit", fn: apply, optional: true },
        paint: { params: ["view", "view"], result: "unit", fn: apply, optional: true },
        effect: { params: ["i64", "i64", "i64", "str", "str", "str"], result: "unit", fn: (id, kind, number, a, b, c) => start[kind](id, number, a, b, c), optional: true },
        cancel: { params: ["i64"], result: "unit", fn: (id) => { running.get(id)?.(); running.delete(id); }, optional: true },
        caught: { params: ["i64"], result: "unit", fn: (what) => { caught |= what; }, optional: true },
        channel: { params: [], result: "i64", fn: () => ++lastChannel, optional: true },
        tell: { params: ["i64", "bool", "str"], result: "bool", fn: tell, optional: true },
      },
    },
  });

  function stop(free = true) {
    if (stopped) return;
    stopped = true;
    cancelAnimationFrame(frame);
    observer.disconnect();
    for (const type of listening.keys()) root.removeEventListener(type, dispatch, { capture: true });
    if (kit) kit.stop();
    root.removeEventListener("scroll", onScroll, { capture: true });
    for (const end of running.values()) end();
    running.clear();
    const p = page;
    page = null;
    if (free && p && app.exports[`${name}.stop`]) app.exports[`${name}.stop`](p);
    if (app.threads) app.stop();
  }

  const onScroll = (e) => { if (e.target.nodeType === 1) scrolled.add(e.target); };
  if (!moveBefore) root.addEventListener("scroll", onScroll, { capture: true, passive: true });
  if (app.uses?.("vow-ui", "paint")) kit = kitOf(root, { step, attempt, schedule, redraw: draw, keyName, encoder, touched, busy: () => applying || stopped });
  attempt(() => {
    // The view may have elements with this id, too: from a text of a visitor.
    const data = [...document.querySelectorAll("script#vow-data")].find((e) => !contains.call(root, e));
    page = app.exports[`${name}.start`](data?.textContent ?? "", address());
    draw(true);
    // What the user did before the program ran is told as if it had happened now.
    for (const e of differing.splice(0)) {
      const field = e.localName === "option" ? closest.call(e, "select") : e;
      for (const type of ["input", "change"]) if (kit || listening.has(type)) field?.dispatchEvent(new Event(type, { bubbles: true }));
      if (field) { touched.add(field); schedule(); }
    }
  });
  return { stop: () => stop(true), exports: app.exports, live: app.live };
}
