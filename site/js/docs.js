// The pages of the documentation: the lists beside the text, search, and what one can do with a program. SPDX-License-Identifier: 0BSD
import "./theme.js";
import "./search.js";
import { copy } from "./text.js";

const $ = (s, el = document) => el.querySelector(s);

// ----- The lists -----

const tree = $(".tree"), here = $(".here"), narrow = matchMedia("(max-width: 820px)"), current = $(".tree [aria-current]");
// On a small screen the list of all pages is closed until it is asked for; without this script its heading is a link to it.
$(".tree > .fold")?.addEventListener("click", (e) => {
  if (!narrow.matches || e.ctrlKey || e.metaKey) return;
  e.preventDefault();
  e.currentTarget.setAttribute("aria-expanded", String(tree.classList.toggle("open")));
});
$(".here > .fold")?.addEventListener("click", (e) => e.currentTarget.setAttribute("aria-expanded", String(here.classList.toggle("open"))));
here?.addEventListener("click", (e) => { if (e.target.closest("a")) here.classList.remove("open"); });
// Only the list moves to the page that is open, not the page itself.
if (current && !narrow.matches && tree.scrollHeight > tree.clientHeight) tree.scrollTop += current.getBoundingClientRect().top - tree.getBoundingClientRect().top - tree.clientHeight / 2;

// Which part of the page is being read
const links = new Map([...document.querySelectorAll(".here a")].map((a) => [decodeURIComponent(a.hash.slice(1)), a]));
if (links.size) {
  const seen = new IntersectionObserver((all) => {
    for (const e of all) if (e.isIntersecting) for (const [id, a] of links) id === e.target.id ? a.setAttribute("aria-current", "true") : a.removeAttribute("aria-current");
    const at = $(".here [aria-current]");
    if (at && here.scrollHeight > here.clientHeight) here.scrollTop += at.getBoundingClientRect().top - here.getBoundingClientRect().top - here.clientHeight / 2;
  }, { rootMargin: "0px 0px -72% 0px" });
  for (const id of links.keys()) { const h = document.getElementById(id); if (h) seen.observe(h); }
}

// ----- Programs: all can be copied; where the site has the compiler, they can be changed, checked and run where they stand -----

const live = "live" in document.body.dataset;
for (const p of document.querySelectorAll(".program")) {
  const acts = document.createElement("div"), use = p.dataset.use, text = () => $("textarea", p)?.value ?? $("pre", p).textContent.trimEnd();
  acts.className = "acts";
  acts.innerHTML = `<p role="status"></p><button type="button" class="copy">Copy</button>${use === "copy" || !live ? "" : `<a class="away" href="${new URL("../play/", import.meta.url).pathname}">Open in the playground</a>`}`;
  const away = $(".away", acts);
  $(".copy", acts).onclick = (e) => copy(e.target, text());
  if (away) {
    const to = async () => { const { hash } = await import("./link.js"); away.href = away.href.replace(/#.*$|$/, await hash(`${text()}\n`)); };
    for (const e of ["pointerenter", "focus"]) away.addEventListener(e, to);
    away.addEventListener("click", async (e) => { if (e.ctrlKey || e.metaKey || e.shiftKey) return; e.preventDefault(); await to(); location.href = away.href; });
  }
  p.append(acts);
  if (live && use !== "copy") import("./program.js").then((m) => m.wake(p));
}
if ($(".loose")) import("./loose.js").then((m) => m.loose($(".loose")));
