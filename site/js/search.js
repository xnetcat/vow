// Search in an index of headings, functions and error codes, which is made with the site and loaded when it is first needed. SPDX-License-Identifier: 0BSD
import { plain } from "./text.js";

const $ = (s, el = document) => el.querySelector(s);
const box = $(".search"), field = $("input", box), list = $("ol", box), docs = new URL("../docs/", import.meta.url);
let index, at = 0;

export async function open(words = "") {
  if (words) field.value = words;
  if (!box.open) box.showModal();
  field.select();
  index ??= await fetch(new URL("index.json", docs)).then((r) => r.json()).catch(() => null);
  look();
}

const marked = (s, words) => {
  // Letters are marked in the text, and only then it becomes HTML.
  const low = s.toLowerCase(), on = new Uint8Array(s.length);
  for (const w of words) for (let i = low.indexOf(w); i >= 0; i = low.indexOf(w, i + 1)) on.fill(1, i, i + w.length);
  let out = "";
  for (let i = 0; i < s.length;) { let k = i; while (k < s.length && on[k] === on[i]) k++; out += on[i] ? `<mark>${plain(s.slice(i, k))}</mark>` : plain(s.slice(i, k)); i = k; }
  return out;
};

function look() {
  const words = field.value.toLowerCase().split(/\s+/).filter(Boolean);
  if (!index) return (list.innerHTML = '<li class="none">The index did not load. All pages are in the list on the left.</li>');
  const found = !words.length ? [] : index
    .map((e) => {
      const name = e.name.toLowerCase(), all = `${name} ${e.page.toLowerCase()} ${e.text.toLowerCase()}`;
      if (!words.every((w) => all.includes(w))) return null;
      return { e, score: words.reduce((n, w) => n + (name === w ? 20 : name.startsWith(w) ? 6 : name.includes(w) ? 3 : 1), 0) + (name === words.join(" ") ? 30 : 0) + (e.name === e.page ? 4 : 0) - e.name.length / 100 };
    })
    .filter(Boolean).sort((a, b) => b.score - a.score).slice(0, 30);
  list.innerHTML = found.map(({ e }, i) => `<li role="option" id="found-${i}"><a tabindex="-1" href="${plain(new URL(e.url, docs).href)}"><b>${marked(e.name, words)}</b><small>${e.name === e.page ? "" : `${plain(e.page)}${e.text ? ": " : ""}`}${marked(e.text, words)}</small></a></li>`).join("")
    || (words.length ? '<li class="none">Nothing has all of these words. Try one of them, or an error code such as E2035.</li>' : "");
  choose(0);
}
function choose(i) {
  const all = list.querySelectorAll("[role=option]");
  at = Math.max(0, Math.min(all.length - 1, i));
  all.forEach((li, k) => li.setAttribute("aria-selected", String(k === at)));
  all[at]?.scrollIntoView({ block: "nearest" });
  all.length ? field.setAttribute("aria-activedescendant", `found-${at}`) : field.removeAttribute("aria-activedescendant");
}
$(".find").onclick = () => open();
field.addEventListener("input", look);
field.addEventListener("keydown", (e) => {
  if (e.key === "ArrowDown" || e.key === "ArrowUp") { e.preventDefault(); choose(at + (e.key === "ArrowDown" ? 1 : -1)); }
  if (e.key === "Enter" && !e.isComposing) { e.preventDefault(); $("[aria-selected=true] a", list)?.click(); }
});
list.addEventListener("pointermove", (e) => { const li = e.target.closest("[role=option]"); if (li && li.getAttribute("aria-selected") !== "true") choose([...li.parentNode.children].indexOf(li)); });
list.addEventListener("click", (e) => { if (e.target.closest("a")) box.close(); });
box.addEventListener("click", (e) => { if (e.target === box) box.close(); });
addEventListener("keydown", (e) => {
  if (box.open || e.target.closest?.("input, textarea, select, [contenteditable]")) return;
  if ((e.key === "/" && !e.ctrlKey && !e.metaKey && !e.altKey) || (e.key.toLowerCase() === "k" && (e.ctrlKey || e.metaKey))) { e.preventDefault(); open(); }
});
const asked = () => { const w = /^#find=(.+)$/.exec(location.hash)?.[1]; if (w) open(decodeURIComponent(w)); };
addEventListener("hashchange", asked);
asked();
