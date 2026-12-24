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
 *   });
 *   page.stop();
 *
 * What is inside of the element belongs to the program. When a server has put the same page there as text, its
 * elements are kept, with what the user has already typed into them. The program is given the text of the element
 * with the id `vow-data` and the address.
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
const { insertBefore, cloneNode } = Node.prototype;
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

export async function mount(root, module, { name = "page", effects = {}, imports = {}, failed, processors } = {}) {
  const encoder = new TextEncoder(), decoder = new TextDecoder("utf-8", { ignoreBOM: true });
  let page = null; // the handle of the program's state
  let applying = false, frame = 0, stopped = false;
  let adopting = false, foreign = false; // whether the page is compared with what is there; whether something else changed it
  let caught = 0; // what the program said about the event that it is handling
  const touched = new Set(); // elements whose live value the user may have changed since the last frame
  const differing = []; // elements that the user changed before the program ran
  const running = new Map(); // effects that may still give a result: how to end each
  const channels = new Map(); // of std/work.vow, by number: the effect that listens to each
  let lastChannel = 0;
  let later = []; // effects that wait for the next frame
  const listening = new Map(); // events listened to: whether their listener may prevent
  const scrolled = new Set(); // elements that the user scrolled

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
    // While adopting: the attributes that the open element should have, or null when it is new.
    let has = null;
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
            if (c && kindOf.call(c) === 1 && nameOf.call(c) === (spaceOf.call(c) === HTML ? tag.toLowerCase() : tag)) {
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
            const attributes = attributesOf.call(e);
            if (attributes.length !== has.size) for (const a of [...attributes]) if (!has.has(a.name.toLowerCase())) removeAttribute.call(e, a.name);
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
        case 11: for (let n = y; n > 0; n--) { const e = c; c = nextOf.call(c); removeNode(e); } break;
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
          if (has && p.value !== s && p.value !== p.defaultValue) differing.push(p); else setValue(p, s);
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
    applying = true;
    adopting = anew || foreign;
    try { step(new Uint8Array([3, adopting ? 1 : 0, 0, 0, 0, 0, 0, 0])); } finally {
      applying = adopting = foreign = false;
      observer.observe(root, { childList: true, characterData: true, subtree: true });
    }
    for (const e of touched) assert(e);
    touched.clear();
    if (inside && document.activeElement !== active && active.isConnected) {
      applying = true;
      active.focus({ preventScroll: true });
      if (from !== null) try { active.setSelectionRange(from, to); } catch {}
      applying = false;
    }
    const effects = later;
    later = [];
    for (const f of effects) f();
  }

  // ----- Effects -----

  function answer(id, ok, number, text, x = 0, y = 0) {
    if (!running.has(id)) return 0; // it was ended, or another one took its place
    const bytes = encoder.encode(text), out = new Uint8Array(32 + bytes.length), d = new DataView(out.buffer);
    d.setInt32(0, 2 | (ok ? 0 : 256), true);
    d.setInt32(8, id, true);
    numbers(d, number, x, y, 16);
    out.set(bytes, 32);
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
    answer(id, !over, 0, text);
    return channels.has(channel);
  }

  /** The element that a fragment of an address names, if any. */
  function named(fragment) {
    try { return fragment && document.getElementById(decodeURIComponent(fragment)); } catch { return document.getElementById(fragment); }
  }

  const start = {
    1: (id, _, method, url, body) => soon(() => request(id, method, url, body)),
    2: (id, ms) => { const t = setTimeout(() => once(id, true, 0, ""), ms); running.set(id, () => clearTimeout(t)); },
    3: (id, ms) => { const t = setInterval(() => answer(id, true, 0, ""), ms); running.set(id, () => clearInterval(t)); },
    // From a channel when there is the number of one, else from the window.
    4: (id, channel, type, key) => {
      if (!channel) { hear(id, type, key); return; }
      channels.set(channel, id);
      running.set(id, () => channels.delete(channel));
    },
    5: (id, _, kind, text) => {
      running.set(id, () => {});
      soon(async () => {
        try {
          if (!Object.hasOwn(effects, kind)) throw new Error(`mount was given no effect "${kind}"`);
          once(id, true, 0, String((await effects[kind](text)) ?? ""));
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
    ended: (error) => attempt(() => { throw error; }), // by one of its threads
    imports: {
      ...imports,
      // A module imports only what its program can need: one without effects has no `effect`.
      "vow-ui": {
        apply: { params: ["view", "view"], result: "unit", fn: apply },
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
  attempt(() => {
    page = app.exports[`${name}.start`](document.getElementById("vow-data")?.textContent ?? "", address());
    draw(true);
    // What the user did before the program ran is told as if it had happened now.
    for (const e of differing.splice(0)) {
      const field = e.localName === "option" ? closest.call(e, "select") : e;
      for (const type of ["input", "change"]) if (listening.has(type)) field?.dispatchEvent(new Event(type, { bubbles: true }));
      if (field) { touched.add(field); schedule(); }
    }
  });
  return { stop: () => stop(true), exports: app.exports, live: app.live };
}
