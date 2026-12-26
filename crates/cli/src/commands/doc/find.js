"use strict";
// Finds declarations by a part of their names or of the first sentence about them. `NAMES` is in names.js: name, kind, address, sentence.
{
  const field = document.getElementById("find"), found = document.getElementById("found"), modules = document.getElementById("modules");
  const MOST = 60;
  // The better the match, the smaller: the whole name, its end, its beginning, a part of it, the sentence.
  const rank = ([name, , , about], wanted) => {
    const n = name.toLowerCase(), last = n.slice(n.lastIndexOf(".") + 1);
    if (n === wanted || last === wanted) return 0;
    if (last.startsWith(wanted)) return 1;
    if (n.startsWith(wanted)) return 2;
    if (n.includes(wanted)) return 3;
    return wanted.length > 2 && about.toLowerCase().includes(wanted) ? 4 : -1;
  };
  const search = () => {
    const wanted = field.value.trim().toLowerCase();
    found.hidden = !wanted;
    modules.hidden = !!wanted;
    if (!wanted) return;
    const all = NAMES.map(n => [rank(n, wanted), n]).filter(r => r[0] >= 0).sort((a, b) => a[0] - b[0] || a[1][0].length - b[1][0].length);
    found.replaceChildren(...all.slice(0, MOST).map(([, [name, kind, to, about]]) => {
      const a = Object.assign(document.createElement("a"), { href: to, textContent: name, title: about });
      const li = document.createElement("li");
      li.className = kind;
      li.append(a);
      return li;
    }));
    if (all.length === 0) found.append(Object.assign(document.createElement("li"), { textContent: "Nothing has this name." }));
    if (all.length > MOST) found.append(Object.assign(document.createElement("li"), { textContent: `and ${all.length - MOST} more` }));
  };
  field.addEventListener("input", search);
  field.addEventListener("keydown", e => {
    if (e.key === "Enter") found.querySelector("a")?.click();
    if (e.key === "Escape") { field.value = ""; search(); }
  });
  found.addEventListener("click", e => { if (e.target.closest("a")) { field.value = ""; search(); } });
  addEventListener("keydown", e => {
    if (e.key === "/" && !e.ctrlKey && !e.metaKey && document.activeElement !== field) { e.preventDefault(); field.focus(); }
  });
}
