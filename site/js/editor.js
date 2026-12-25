// A small editor. A text field takes the typing and shows nothing; the painted copy below it shows the text, the
// selection, the caret, and under a line what the compiler says about it. SPDX-License-Identifier: 0BSD
import { plain } from "./text.js";

const KINDS = ["", "c", "s", "k", "t", "n", "p"];
const WORDS = /(\/\/.*)|("(?:[^"\\\n]|\\.)*")|\b(fn|proc|let|if|else|match|loop|continue|break|type|ghost|ref|import|with|where|lemma|rec|derive|decreases|par|spawn|return|service|needs|provide|export|extern|axiom)\b|\b(i64|f64|Bool|Str|Unit|Array|Bytes|Eq|Own|Type)\b|\b(\d[\d_]*(?:\.\d+)?)\b|([a-z_]\w*(?:\.\w+)*)(?=\()/g;

// Colours without the compiler, for the time until it is loaded.
export function guess(text) {
  return [...text.matchAll(WORDS)].map((m) => ({ from: m.index, to: m.index + m[0].length, kind: KINDS[m.slice(1).findIndex((x) => x !== undefined) + 1] }));
}

/** The lines of a text as HTML. `tokens` and `marks` are ranges of it, each in order; marks lie over tokens and may cut them. */
export function painted(text, tokens, marks = []) {
  const cuts = new Set([0, text.length]);
  for (const r of [...tokens, ...marks]) cuts.add(Math.min(r.from, text.length)).add(Math.min(r.to, text.length));
  for (let i = text.indexOf("\n"); i >= 0; i = text.indexOf("\n", i + 1)) cuts.add(i).add(i + 1);
  const at = [...cuts].sort((a, b) => a - b), lines = [""];
  let t = 0;
  for (let i = 0; i + 1 < at.length; i++) {
    const [from, to] = [at[i], at[i + 1]];
    while (t < tokens.length && tokens[t].to <= from) t++;
    const over = marks.filter((m) => m.from <= from && to <= m.to).map((m) => m.kind);
    if (text[from] === "\n") {
      // The end of a line shows that it is selected.
      if (over.includes("sel")) lines[lines.length - 1] += '<span class="sel"> </span>';
      lines.push("");
      continue;
    }
    const token = tokens[t]?.from <= from ? tokens[t].kind : "";
    const cls = [token && `t-${token}`, ...over].filter(Boolean).join(" "), s = plain(text.slice(from, to));
    lines[lines.length - 1] += cls ? `<span class="${cls}">${s}</span>` : s;
  }
  return lines;
}

/** The colours that a painted `pre` has, as `painted` takes them. */
export function colours(pre) {
  let at = 0;
  return [...pre.childNodes].flatMap((n) => {
    const from = at;
    at += n.textContent.length;
    const kind = n.className?.slice(2);
    return kind ? [{ from, to: at, kind }] : [];
  });
}

export class Editor {
  /** Makes `host` an editor with `text`. `change` is called with each new text. */
  constructor(host, { text = "", tokens = [], label = "Program", change = () => {} } = {}) {
    host.classList.add("editor");
    host.innerHTML = `<div class="hold"><pre aria-hidden="true"></pre><i class="ten" aria-hidden="true">0000000000</i><textarea spellcheck="false" autocapitalize="off" autocorrect="off" autocomplete="off" aria-label="${plain(label)}"></textarea></div>`;
    this.host = host;
    [this.pre, this.ten, this.field] = host.firstChild.children;
    this.known = { text, tokens }; // the colours of the compiler, and of which text
    this.marks = [];
    this.notes = []; // { at, html, title }: under the line of the place `at`
    this.field.value = text;
    const f = this.field;
    f.addEventListener("input", () => { this.marks = []; this.draw(); change(this.text); });
    f.addEventListener("keydown", (e) => this.key(e));
    for (const e of ["focus", "blur", "select", "keyup"]) f.addEventListener(e, () => this.select());
    document.addEventListener("selectionchange", () => { if (document.activeElement === f) this.select(); });
    // The field has no room for the notes, so it moves down by their height while the pointer is below them.
    for (const e of ["pointermove", "pointerdown", "pointerover"]) f.addEventListener(e, (at) => this.shift(at.clientY));
    f.addEventListener("pointerup", () => setTimeout(() => this.select()));
    this.draw();
    let wide = 0;
    new ResizeObserver(() => { if (host.clientWidth !== wide) { wide = host.clientWidth; if (this.notes.length) this.draw(); } }).observe(host);
  }

  get text() { return this.field.value; }
  set text(t) { this.field.value = t; this.marks = []; this.notes = []; this.draw(); }

  tokens(text, tokens) { this.known = { text, tokens }; }

  /** Marks, and notes under the lines they belong to. */
  show(marks, notes = []) {
    // A mark needs something to stand under: take the character before an empty one.
    this.marks = marks.map((m) => (m.to > m.from ? m : { ...m, from: Math.max(0, m.from - 1), to: Math.max(1, m.from) }));
    this.notes = notes;
    this.draw();
  }

  /** Replaces what is selected as typing does, so that it can be undone. */
  put(s, from = this.field.selectionStart, to = this.field.selectionEnd) {
    this.field.focus();
    this.field.setSelectionRange(from, to);
    if (!document.execCommand("insertText", false, s)) { this.field.setRangeText(s, from, to, "end"); this.field.dispatchEvent(new Event("input")); }
  }

  key(e) {
    if (e.isComposing || e.altKey) return;
    const f = this.field, [from, to] = [f.selectionStart, f.selectionEnd], begin = this.text.lastIndexOf("\n", from - 1) + 1;
    if (e.key === "Enter" && !e.ctrlKey && !e.metaKey) {
      const line = this.text.slice(begin, from), deep = /^ */.exec(line)[0] + (/[{(]\s*$/.test(line) ? "  " : "");
      if (!deep) return;
      e.preventDefault();
      this.put(`\n${deep}`);
    } else if ((e.ctrlKey || e.metaKey) && e.key === "/") {
      e.preventDefault();
      const end = this.text.indexOf("\n", to), last = end < 0 ? this.text.length : end, lines = this.text.slice(begin, last).split("\n");
      const off = lines.every((l) => !l.trim() || /^\s*\/\//.test(l));
      const next = lines.map((l) => (off ? l.replace(/^(\s*)\/\/ ?/, "$1") : l.trim() ? l.replace(/^(\s*)/, "$1// ") : l)).join("\n");
      this.put(next, begin, last);
      f.setSelectionRange(begin, begin + next.length);
    }
  }

  draw() {
    const text = this.text, [from, to] = [this.field.selectionStart, this.field.selectionEnd], here = document.activeElement === this.field;
    const marks = here && to > from ? [...this.marks, { from, to, kind: "sel" }] : this.marks;
    const lines = painted(text, this.known.text === text ? this.known.tokens : guess(text), marks);
    const bad = this.notes.reduce((m, n) => { const l = this.line(n.at); return m.set(l, [...(m.get(l) ?? []), n]); }, new Map()), at = here ? this.line(to) : -1;
    this.drawn = [from, to, here];
    // A note begins below its mark, or further left where it would have no room.
    const left = parseFloat(getComputedStyle(this.pre).paddingLeft), room = this.host.clientWidth - 2 * left, one = this.ten.offsetWidth / 10;
    const begin = (n) => Math.round(Math.max(0, Math.min(this.column(n.at) * one, room - 470)));
    this.pre.innerHTML = lines.map((l, i) => {
      const notes = bad.get(i) ?? [];
      return `<span class="l${notes.length ? " wrong" : ""}">${l || "\u200b"}</span>${notes.map((n) => `<span class="note" style="margin-left:${begin(n)}px;max-width:${room - begin(n)}px">${n.html}</span>`).join("")}`;
    }).join("");
    if (at >= 0) this.caret(at, to);
    this.shift();
  }

  /** Draws again when the selection is another one. */
  select() {
    const now = [this.field.selectionStart, this.field.selectionEnd, document.activeElement === this.field];
    if (now.some((x, i) => x !== this.drawn[i])) this.draw();
  }

  line(at) { let n = 0; for (let i = this.text.indexOf("\n"); i >= 0 && i < at; i = this.text.indexOf("\n", i + 1)) n++; return n; }
  column(at) { return at - this.text.lastIndexOf("\n", at - 1) - 1; }

  caret(line, at) {
    const l = this.pre.querySelectorAll(".l")[line];
    if (!l) return;
    let left = this.column(at), node, where = document.createRange();
    const walk = document.createTreeWalker(l, NodeFilter.SHOW_TEXT);
    while ((node = walk.nextNode()) && left > node.length) left -= node.length;
    if (!node) return;
    where.setStart(node, Math.min(left, node.length));
    const r = where.getBoundingClientRect(), box = this.pre.getBoundingClientRect(), i = document.createElement("i");
    i.className = "caret";
    i.style.left = `${(r.width || r.height ? r.left : l.getBoundingClientRect().left) - box.left - 1}px`;
    i.style.top = `${(r.height ? r.top : l.getBoundingClientRect().top) - box.top}px`;
    this.pre.append(i);
  }

  /** Puts the field where its lines lie on the painted ones, for the line at the height `y`, or else that of the caret. */
  shift(y) {
    let by = 0;
    const lines = this.notes.length ? [...this.pre.children] : [];
    if (y === undefined) {
      const at = this.line(this.field.selectionEnd);
      for (let i = 0, n = 0; i < lines.length && n <= at; i++) lines[i].classList.contains("l") ? n++ : (n <= at ? by += this.high(lines[i]) : 0);
    } else for (const l of lines) if (l.classList.contains("note") && y > l.getBoundingClientRect().bottom) by += this.high(l);
    if (by !== this.by) { this.by = by; this.field.style.transform = by ? `translateY(${by}px)` : ""; }
  }

  high(note) { const s = getComputedStyle(note); return note.offsetHeight + parseFloat(s.marginTop) + parseFloat(s.marginBottom); }

  lines() { return [...this.pre.querySelectorAll(".l")]; }
}
