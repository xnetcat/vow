// The part of `ui.mjs` that runs in the browser: trees described for `ui.vow`, and what they must look like.
import { mount } from "/vow-ui.js";

const assert = (ok, what) => { if (!ok) throw new Error(what); };

let seed = 1;
const random = (n) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return Math.floor((seed / 4294967296) * n); };
const pick = (list) => list[random(list.length)];

const TEXTS = ["a", "b", "some text", "é", "\ud83d\ude00", "<b>", "&amp;", "x".repeat(40), "\u4e2d\u6587 text \ud83d\ude00 mixed", " ", "0"];
const TAGS = ["div", "p", "span", "ul", "section", "custom-box"];

/** The description of a tree in the lines that ui.vow reads. */
export function describe(t) {
  const lines = [];
  const go = (n) => {
    if (typeof n === "string") { lines.push(`"${n}`); return; }
    lines.push(`<${n.tag}`);
    if (n.key !== undefined) lines.push(`#${n.key}`);
    for (const [k, v] of Object.entries(n.attrs ?? {})) lines.push(`=${k}\t${v}`);
    for (const [e, k, m] of n.on ?? []) lines.push(`!${e}\t${k}\t${m}`);
    for (const [e, m] of n.instead ?? []) lines.push(`?${e}\t${m}`);
    if (n.value !== undefined) lines.push(`v${n.value}`);
    if (n.checked !== undefined) lines.push(`c${n.checked ? 1 : 0}`);
    if (n.selected !== undefined) lines.push(`s${n.selected ? 1 : 0}`);
    if (n.raw !== undefined) lines.push(`R${n.raw}`);
    for (const k of n.kids ?? []) go(k);
    lines.push(">");
  };
  go(t);
  return lines.join("\n");
}

/** Whether the node is the described one, in everything that can be seen of it. */
export function check(node, t, path = "") {
  if (typeof t === "string") { assert(node?.nodeType === 3 && node.data === t, `${path}: ${node?.data ?? node?.nodeName} for the text ${t}`); return; }
  path += `/${t.tag}`;
  assert(node?.nodeType === 1 && node.localName === t.tag, `${path}: ${node?.nodeName}`);
  const attrs = { ...t.attrs };
  const got = Object.fromEntries([...node.attributes].map((a) => [a.name, a.value]));
  // Live values are properties; the attributes that a server writes for them are what they began with.
  for (const k of ["value", "checked", "selected"]) if (t[k] !== undefined) { delete got[k]; }
  assert(JSON.stringify(Object.entries(got).sort()) === JSON.stringify(Object.entries(attrs).sort()), `${path}: ${JSON.stringify(got)} for ${JSON.stringify(attrs)}`);
  if (t.value !== undefined) assert(node.value === t.value, `${path}: the value ${node.value} for ${t.value}`);
  if (t.checked !== undefined) assert(node.checked === t.checked, `${path}: checked`);
  if (t.selected !== undefined) assert(node.selected === t.selected, `${path}: selected`);
  if (t.raw !== undefined) { assert(node.innerHTML === t.raw, `${path}: markup`); return; }
  if (t.tag === "textarea") return;
  const kids = merge(t.kids ?? []);
  assert(node.childNodes.length === kids.length, `${path}: ${node.childNodes.length} children for ${kids.length}`);
  kids.forEach((k, i) => check(node.childNodes[i], k, `${path}[${i}]`));
}
const merge = (kids) => {
  const out = [];
  for (const k of kids) if (k === "") continue; else if (typeof k === "string" && typeof out.at(-1) === "string") out[out.length - 1] += k; else out.push(k);
  return out;
};

let nextKey = 1;
function element(depth) {
  if (depth < 3 && random(8) === 0) return { tag: "input", attrs: random(2) ? { placeholder: pick(TEXTS) } : {}, value: pick(TEXTS) };
  if (depth < 3 && random(12) === 0) return { tag: "input", attrs: { type: "checkbox" }, checked: random(2) === 1 };
  if (depth < 3 && random(12) === 0) { const n = 1 + random(4), s = random(n); return { tag: "select", kids: Array.from({ length: n }, (_, i) => ({ tag: "option", selected: i === s, kids: [`o${i}`] })) }; }
  if (depth < 3 && random(14) === 0) return { tag: "b", raw: pick(["<i>raw</i>", "plain", "<i>a</i><u>b</u>"]) };
  if (depth < 3 && random(14) === 0) return { tag: "svg", attrs: { viewBox: "0 0 1 1" }, kids: [{ tag: "g", kids: [{ tag: "circle", attrs: { r: "1" } }] }] };
  const attrs = {};
  for (let n = random(3); n > 0; n--) attrs[pick(["title", "class", "data-a", "hidden", "lang"])] = pick(TEXTS);
  return { tag: pick(TAGS), attrs, kids: children(depth - 1) };
}
function children(depth) {
  if (depth <= 0) return random(3) ? [pick(TEXTS)] : [];
  const keyed = random(2) === 0;
  return Array.from({ length: random(7) }, () => {
    if (!keyed && random(3) === 0) return pick(TEXTS);
    const e = element(depth);
    if (keyed) e.key = nextKey++;
    return e;
  });
}
const shuffle = (list) => { for (let i = list.length - 1; i > 0; i--) { const j = random(i + 1); [list[i], list[j]] = [list[j], list[i]]; } return list; };

/** A tree that differs from `t` in a few places. */
function change(t, depth = 3) {
  if (typeof t === "string") return random(6) ? t : pick(TEXTS);
  t = { ...t };
  if (t.attrs && random(5) === 0) { t.attrs = { ...t.attrs, [t.tag === "input" ? "title" : pick(["title", "class"])]: pick(TEXTS) }; if (random(2)) delete t.attrs[pick(Object.keys(t.attrs))]; if (t.checked !== undefined) t.attrs.type = "checkbox"; }
  if (t.value !== undefined && random(3) === 0) t.value = pick(TEXTS);
  if (t.checked !== undefined && random(3) === 0) t.checked = !t.checked;
  if (t.raw !== undefined && random(3) === 0) t.raw = pick(["<i>raw</i>", "plain"]);
  if (t.tag === "select") { const s = random(t.kids.length); t.kids = t.kids.map((k, i) => ({ ...k, selected: i === s })); return t; }
  if (!t.kids || t.tag === "svg") return t;
  let kids = t.kids.map((k) => change(k, depth - 1));
  const keyed = kids.length > 0 && kids.every((k) => k.key !== undefined);
  const make = () => { if (!keyed && random(3) === 0) return pick(TEXTS); const e = element(Math.max(1, depth - 1)); if (keyed) e.key = nextKey++; return e; };
  switch (random(12)) {
    case 0: kids.splice(random(kids.length + 1), 0, make()); break;
    case 1: kids.splice(random(kids.length + 1), random(3)); break;
    case 2: shuffle(kids); break;
    case 3: if (kids.length > 1) { const i = random(kids.length), j = random(kids.length); [kids[i], kids[j]] = [kids[j], kids[i]]; } break;
    case 4: kids.reverse(); break;
    case 5: kids = shuffle([...kids, make(), make()]).slice(random(3)); break;
    case 6: kids = []; break;
    case 7: kids.push(make(), make(), make()); break;
    case 8: kids.unshift(...kids.splice(-1)); break;
    default:
  }
  return { ...t, kids };
}

/** Which element shows which description: those with a key under a parent that stayed. */
function identities(node, t, prefix, out) {
  if (typeof t === "string") return out;
  merge(t.kids ?? []).forEach((k, i) => {
    if (typeof k === "string") return;
    const child = node.childNodes[i];
    const name = k.key === undefined ? `${prefix}/?${i}${k.tag}` : `${prefix}/${k.key}${k.tag}${k.raw !== undefined}`;
    if (k.key !== undefined) out.set(name, child);
    if (k.key !== undefined || true) identities(child, k, k.key === undefined ? `${prefix}/?` : name, out);
  });
  return out;
}

export const log = [];
let app, root, counter = 0;
const frame = () => new Promise((r) => requestAnimationFrame(() => r()));
export const act = (what) => window.dispatchEvent(new CustomEvent("set-tree", { detail: what }));
export async function set(t) { act(describe(t)); await frame(); }
const imports = { "test.log": { params: ["i64", "str", "i64"], result: "unit", fn: (n, text, number) => log.push([n, text, number]) } };
const load = (path) => fetch(path).then((r) => (r.ok ? r.arrayBuffer() : null));
const wasm = load("/ui.wasm"), withParts = load("/ui_parts.wasm");
/** Whether `boot` takes `ui_parts.vow`, where each element below the outermost one is a part. */
let parts = false;
export const useParts = (on) => { parts = on; };

/** Shows `t` in a new element. `text`: what a server has put there, else nothing. */
export async function boot(t, text = "", effects = {}) {
  if (app) { app.stop(); assert(app.live().blocks === 0, `${app.live().blocks} blocks leaked`); root.remove(); }
  log.length = 0;
  document.getElementById("vow-data")?.remove();
  const data = document.createElement("script");
  data.type = "application/json";
  data.id = "vow-data";
  data.textContent = describe(t);
  root = document.createElement("div");
  root.id = "app";
  root.innerHTML = text;
  document.body.append(data, root);
  app = await (window.other ?? mount)(root, await (parts ? withParts : wasm), { imports, effects });
  log.shift();
  return root;
}
export const textOf = (t) => app.exports.text_of(describe(t));
export const theApp = () => app;

/** Random trees, each made from the one before. Returns how many operations were compared. */
export async function transitions(first, count) {
  let checked = 0;
  for (let s = first; s < first + count; s++) {
    seed = s * 7919;
    let t = { tag: "main", kids: children(3) };
    await boot(t);
    check(root.firstChild, t, `seed ${s}`);
    for (let i = 0; i < 12; i++) {
      const next = change(t);
      const before = identities(root.firstChild, t, "", new Map());
      await set(next);
      check(root.firstChild, next, `seed ${s} step ${i}`);
      const after = identities(root.firstChild, next, "", new Map());
      for (const [name, node] of after) if (!name.includes("?") && before.has(name)) assert(before.get(name) === node, `seed ${s} step ${i}: ${name} was made again`);
      t = next;
      checked++;
    }
  }
  return checked;
}

/** What a server wrote is kept, element by element, without touching anything. */
export async function adoption(first, count) {
  const plain = (t) => typeof t === "string" || (t.tag !== "p" && (t.kids ?? []).every(plain)); // a parser ends a `p` at a `div`
  let done = 0;
  await boot({ tag: "main" });
  for (let s = first; done < count; s++) {
    seed = s * 104729;
    const t = { tag: "main", kids: children(3) };
    if (!plain(t)) continue;
    const text = textOf(t);
    const old = new DOMParser().parseFromString(text, "text/html").body.innerHTML;
    // The element is filled before anyone watches it.
    const watched = [];
    const observer = new MutationObserver((r) => watched.push(...r));
    const { append } = document.body;
    document.body.append = function (...nodes) { append.apply(this, nodes); observer.observe(nodes[1], { childList: true, subtree: true, characterData: true, attributes: true }); };
    try { await boot(t, text); } finally { document.body.append = append; }
    watched.push(...observer.takeRecords());
    observer.disconnect();
    assert(watched.length === 0, `seed ${s}: ${watched[0]?.type} of ${watched[0]?.target.nodeName} ${watched[0]?.attributeName} in ${old}`);
    check(root.firstChild, t, `adopted ${s}`);
    const next = change(t);
    await set(next);
    check(root.firstChild, next, `after adopting ${s}`);
    done++;
  }
  return done;
}

Object.assign(window, { ui: { useParts, boot, set, act, check, describe, transitions, adoption, log, textOf, theApp, frame, get root() { return root; } } });
