// The part of `kit.mjs` that runs in a frame: a page of `kit.vow`, and what it is in the end, whichever way it came about.
import { mount } from "/vow-ui.js";

const root = document.getElementById("app"), data = document.getElementById("vow-data");
const wasm = fetch("/kit.wasm").then((r) => r.arrayBuffer());
let page = null;
window.failures = [];

/** Begins with the picture `n`. */
window.begin = async (n) => {
  if (page) { page.stop(); const l = page.live(); if (l.blocks) failures.push(`${l.blocks} blocks are left`); }
  root.replaceChildren();
  data.textContent = n;
  page = await mount(root, await wasm, { failed: (e) => failures.push(String(e)) });
};
/** What a second page in this document says while the first one is there. */
window.second = async () => {
  const other = document.body.appendChild(document.createElement("div"));
  try { await mount(other, await wasm); return ""; } catch (e) { return String(e); } finally { other.remove(); }
};
window.press = (key, ctrlKey = false) => document.body.dispatchEvent(new KeyboardEvent("keydown", { key, ctrlKey, bubbles: true, cancelable: true }));

/** The page as text. A class is what its rules say: its number depends on which look came first. */
window.canon = () => {
  const rules = new Map();
  const read = (list, around) => {
    for (const r of list) {
      if (r.selectorText === undefined) { read(r.cssRules, `${around}${r.conditionText ?? r.cssText.slice(0, 20)}`); continue; }
      const m = /\.k(\d+)/.exec(r.selectorText);
      if (m) rules.set(m[1], `${rules.get(m[1]) ?? ""}${around}${r.cssText.replaceAll(m[0], ".k")}`);
    }
  };
  read(document.adoptedStyleSheets.at(-1).cssRules, "");
  const lines = [];
  const go = (n, depth) => {
    const pad = " ".repeat(depth);
    if (n.nodeType === 3) { lines.push(`${pad}"${n.data}"`); return; }
    const all = [...n.attributes].filter((a) => a.name !== "style" && a.name !== "class").map((a) => `${a.name}=${JSON.stringify(a.value)}`).sort();
    const style = [...n.style].map((p) => `${p}:${n.style.getPropertyValue(p)}`).sort().join(";");
    lines.push(`${pad}<${n.localName} ${all.join(" ")} {${style}} [${rules.get(/^k(\d+)$/.exec(n.getAttribute("class"))?.[1]) ?? n.getAttribute("class")}]${"value" in n && n.localName !== "li" && n.localName !== "button" ? ` = ${JSON.stringify(n.value)}` : ""}`);
    // What a field shows is its value.
    if (n.localName !== "textarea") for (const c of n.childNodes) go(c, depth + 1);
  };
  for (const c of root.childNodes) go(c, 0);
  return lines.join("\n");
};

/** Someone else changes the page. `x` says what. */
window.meddle = (x) => {
  // Not the outermost boxes: the key that asks for the next picture goes to them.
  const all = [...root.querySelectorAll("main *")], e = all[x % all.length];
  if (!e) return;
  if (x % 3 === 0) e.remove(); else if (x % 3 === 1) e.append("strange"); else e.prepend(document.createElement("i"));
};
window.ready = true;
