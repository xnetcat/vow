// While one writes: what a name is, for the pointer, and how a word can go on, for the keyboard. SPDX-License-Identifier: 0BSD
import { plain } from "./text.js";

/** `ask` gives the compiler and the files, or null for them where the compiler cannot say it. */
export function help(editor, ask) {
  const f = editor.field, tip = document.createElement("div"), list = document.createElement("ul");
  tip.className = "tip";
  list.className = "tip offers";
  list.id = "offers";
  list.role = "listbox";
  list.ariaLabel = "Completions";
  tip.hidden = list.hidden = true;
  document.body.append(tip, list);
  const stand = (el, x, top, bottom) => {
    el.hidden = false;
    const w = el.offsetWidth, h = el.offsetHeight;
    el.style.left = `${Math.max(12, Math.min(x, innerWidth - w - 12))}px`;
    el.style.top = `${bottom + h + 12 > innerHeight && top - h - 6 > 0 ? top - h - 6 : bottom + 6}px`;
  };

  // ----- What is below the pointer -----
  let rest;
  const away = () => { clearTimeout(rest); tip.hidden = true; };
  f.addEventListener("pointermove", (e) => {
    if (e.pointerType !== "mouse") return;
    away();
    if (e.buttons) return;
    rest = setTimeout(() => about(e.clientX, e.clientY), 380);
  });
  for (const e of ["pointerleave", "pointerdown", "input", "keydown"]) f.addEventListener(e, away);
  editor.host.addEventListener("scroll", () => { away(); close(); });
  async function about(x, y) {
    const lines = editor.lines(), n = lines.findIndex((l) => { const r = l.getBoundingClientRect(); return y >= r.top && y < r.bottom; });
    if (n < 0) return;
    const box = lines[n].getBoundingClientRect(), text = editor.text, begin = text.split("\n").slice(0, n).join("\n").length + (n ? 1 : 0), line = text.split("\n")[n];
    const column = Math.floor((x - box.left) / (editor.ten.offsetWidth / 10));
    if (column < 0 || column >= line.length || !/[\w.]/.test(line[column])) return;
    const { vow, files } = await ask();
    if (!vow || !files) return;
    const h = await vow.hover(files, begin + column).catch(() => null);
    if (!h || text !== editor.text || !f.matches(":hover")) return;
    tip.innerHTML = `<pre>${plain(h.code)}</pre>${h.comment ? `<p>${plain(h.comment)}</p>` : ""}`;
    stand(tip, x - 20, box.top, box.bottom);
  }

  // ----- How a word can go on -----
  let offers = [], at = 0, range, asked = 0; // `range.place`: where the caret was then
  function close() { asked++; list.hidden = true; offers = []; f.removeAttribute("aria-activedescendant"); f.removeAttribute("aria-controls"); }
  const choose = (i) => {
    at = (i + offers.length) % offers.length;
    [...list.children].forEach((li, k) => li.setAttribute("aria-selected", String(k === at)));
    list.children[at].scrollIntoView({ block: "nearest" });
    f.setAttribute("aria-activedescendant", `offer-${at}`);
  };
  /** Writes the chosen name. Letters may have been typed since the list came: they belong to the word, or the name no longer fits. */
  const take = () => {
    const { label } = offers[at], { from, to, place } = range, now = f.selectionEnd, word = editor.text.slice(from, now);
    close();
    if (now !== place && (now < from || !label.toLowerCase().startsWith(word.toLowerCase()))) return false;
    editor.put(label, from, to + now - place);
    return true;
  };
  async function offer() {
    const mine = ++asked, text = editor.text, place = f.selectionEnd;
    const { vow, files } = await ask();
    if (!vow || !files || mine !== asked) return;
    const r = await vow.complete(files, place).catch(() => null);
    if (mine !== asked || text !== editor.text || place !== f.selectionEnd) return;
    const word = r ? text.slice(r.from, r.to) : "";
    offers = (r?.items ?? []).slice(0, 8);
    if (!offers.length || (offers.length === 1 && offers[0].label === word)) return close();
    range = { from: r.from, to: r.to, place };
    list.innerHTML = offers.map((o, i) => `<li role="option" id="offer-${i}"><span>${plain(o.label)}</span><small>${plain(o.detail)}</small></li>`).join("");
    const caret = editor.pre.querySelector(".caret")?.getBoundingClientRect();
    if (!caret) return close();
    stand(list, caret.left - (place - r.from) * (editor.ten.offsetWidth / 10) - 14, caret.top, caret.bottom);
    f.setAttribute("aria-controls", "offers");
    choose(0);
  }
  let later;
  f.addEventListener("input", (e) => {
    clearTimeout(later);
    const before = editor.text.slice(0, f.selectionEnd);
    // Only while a name is typed: not when something is pasted, and not in a comment or a text.
    if (e.inputType !== "insertText" && !(e.inputType === "deleteContentBackward" && !list.hidden)) return close();
    if (!/[A-Za-z_][\w.]*$/.test(before) || (/[A-Za-z_]\w?$/.test(before) && /(^|[^\w.])\w$/.test(before)) || /\/\/.*$|^[^"\n]*"[^"\n]*$/m.test(before.slice(before.lastIndexOf("\n") + 1))) return close();
    later = setTimeout(offer, 90);
  });
  // Before the editor and the page see the key.
  f.addEventListener("keydown", (e) => {
    if ((e.ctrlKey || e.metaKey) && e.key === " ") { e.preventDefault(); return void offer(); }
    if (list.hidden) return;
    if (e.key === "ArrowDown" || e.key === "ArrowUp") choose(at + (e.key === "ArrowDown" ? 1 : -1));
    else if ((e.key === "Enter" || e.key === "Tab") && !e.ctrlKey && !e.metaKey && !e.shiftKey) { if (!take()) return; }
    else if (e.key === "Escape") close();
    else { if (["ArrowLeft", "ArrowRight", "Home", "End"].includes(e.key)) close(); return; }
    e.preventDefault();
    e.stopImmediatePropagation();
  }, true);
  list.addEventListener("pointerdown", (e) => { e.preventDefault(); const li = e.target.closest("li"); if (li) { at = [...list.children].indexOf(li); take(); } });
  f.addEventListener("blur", () => setTimeout(close, 100));
}
