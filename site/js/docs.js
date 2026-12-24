// The pages of the documentation: lamp, search, copying, and programs that run where they stand. SPDX-License-Identifier: 0BSD
import { braid } from "./guilloche.js";
import { lamp } from "./lamp.js";

const $ = (s, el = document) => el.querySelector(s);
lamp($(".lamp"));
braid($(".braid"));

// On a small screen the list of pages is closed until it is asked for.
if (matchMedia("(max-width: 820px)").matches) $(".tree details")?.removeAttribute("open");
$(".tree [aria-current]")?.scrollIntoView({ block: "center" });

// Which part of the page is being read.
const links = new Map([...document.querySelectorAll(".here a")].map((a) => [decodeURIComponent(a.hash.slice(1)), a]));
const seen = new IntersectionObserver((all) => {
  for (const e of all) if (e.isIntersecting) for (const [id, a] of links) id === e.target.id ? a.setAttribute("aria-current", "true") : a.removeAttribute("aria-current");
}, { rootMargin: "0px 0px -72% 0px" });
for (const id of links.keys()) { const h = document.getElementById(id); if (h) seen.observe(h); }

// Search: an index of headings, functions and error codes that is loaded when it is first needed.
const box = $(".search");
const field = $("input", box);
const list = $("ol", box);
let index;
async function open() {
  box.showModal();
  field.select();
  index ??= await (await fetch(new URL("../docs/index.json", import.meta.url))).json();
  look();
}
function look() {
  const words = field.value.toLowerCase().split(/\s+/).filter(Boolean);
  const found = !words.length || !index ? [] : index
    .map((e) => {
      const name = e.name.toLowerCase();
      const all = `${name} ${e.page.toLowerCase()} ${e.text.toLowerCase()}`;
      if (!words.every((w) => all.includes(w))) return null;
      return { e, score: words.reduce((n, w) => n + (name === w ? 9 : name.startsWith(w) ? 5 : name.includes(w) ? 3 : 1), 0) };
    })
    .filter(Boolean).sort((a, b) => b.score - a.score).slice(0, 24);
  list.replaceChildren(...found.map(({ e }) => {
    const li = document.createElement("li");
    const a = document.createElement("a");
    a.href = new URL(`../docs/${e.url}`, import.meta.url);
    a.textContent = e.name;
    const small = document.createElement("small");
    small.textContent = e.text ? `${e.page}: ${e.text}` : e.page;
    a.append(small);
    li.append(a);
    return li;
  }));
  if (words.length && !found.length) {
    const li = document.createElement("li");
    li.textContent = "Nothing has all of these words. Try one of them, or an error code such as E2035.";
    list.append(li);
  }
}
$(".find").onclick = open;
field.addEventListener("input", look);
field.addEventListener("keydown", (e) => { if (e.key === "Enter") { e.preventDefault(); $("a", list)?.click(); } });
list.addEventListener("click", () => box.close());
addEventListener("keydown", (e) => {
  if (e.key === "/" && !box.open && !e.target.closest("input, textarea, [contenteditable]")) { e.preventDefault(); open(); }
});

for (const p of document.querySelectorAll(".program")) {
  const copy = $(".copy", p);
  if (copy) copy.onclick = async () => {
    await navigator.clipboard.writeText($("pre", p).textContent);
    copy.textContent = "Copied";
    setTimeout(() => (copy.textContent = "Copy"), 1400);
  };
}
