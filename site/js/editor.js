// A small editor: a text field over a painted copy of itself. SPDX-License-Identifier: 0BSD

const plain = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;");
const KINDS = ["", "c", "s", "k", "t", "n", "p"];
const WORDS = /(\/\/.*)|("(?:[^"\\\n]|\\.)*")|\b(fn|proc|let|if|else|match|loop|continue|break|type|ghost|ref|import|with|where|lemma|rec|derive|decreases|par|spawn|return|service|needs|provide|export|extern|axiom)\b|\b(i64|f64|Bool|Str|Unit|Array|Bytes|Eq|Own|Type)\b|\b(\d[\d_]*(?:\.\d+)?)\b|([a-z_]\w*(?:\.\w+)*)(?=\()/g;

// Colours without the compiler, for the time until it is loaded.
export function guess(text) {
  return [...text.matchAll(WORDS)].map((m) => ({ from: m.index, to: m.index + m[0].length, kind: KINDS[m.slice(1).findIndex((x) => x !== undefined) + 1] }));
}

// `tokens` and `marks` are ranges of the text; marks lie over tokens and may cut them.
export function painted(text, tokens, marks = []) {
  const cuts = new Set([0, text.length]);
  for (const r of [...tokens, ...marks]) cuts.add(r.from).add(Math.min(r.to, text.length));
  const at = [...cuts].sort((a, b) => a - b);
  let out = "";
  let t = 0;
  for (let i = 0; i + 1 < at.length; i++) {
    const [from, to] = [at[i], at[i + 1]];
    while (t < tokens.length && tokens[t].to <= from) t++;
    const token = tokens[t]?.from <= from ? tokens[t].kind : "";
    const over = marks.filter((m) => m.from <= from && to <= m.to).map((m) => m.kind);
    const cls = [token && `t-${token}`, ...over].filter(Boolean).join(" ");
    out += cls ? `<span class="${cls}">${plain(text.slice(from, to))}</span>` : plain(text.slice(from, to));
  }
  // A place without width, such as the end of a line: a small sign in it.
  return out + "\n";
}

export class Editor {
  // `host` holds a `pre` and a `textarea`.
  constructor(host, { change = () => {} } = {}) {
    this.pre = host.querySelector("pre");
    this.field = host.querySelector("textarea");
    this.known = {}; // the colours of the compiler, and of which text
    this.marks = [];
    this.field.addEventListener("input", () => { this.marks = []; this.draw(); change(this.text); });
    this.field.addEventListener("keydown", (e) => {
      if (e.key !== "Enter" || e.isComposing || e.ctrlKey || e.metaKey) return;
      const at = this.field.selectionStart;
      const line = this.text.slice(this.text.lastIndexOf("\n", at - 1) + 1, at);
      const deep = /^ */.exec(line)[0] + (/[{(]\s*$/.test(line) ? "  " : "");
      if (!deep) return;
      e.preventDefault();
      this.field.setRangeText(`\n${deep}`, at, this.field.selectionEnd, "end");
      this.field.dispatchEvent(new Event("input"));
    });
  }

  get text() { return this.field.value; }
  set text(t) { this.field.value = t; this.marks = []; this.draw(); }

  tokens(text, tokens) { this.known = { text, tokens }; }

  mark(marks) {
    // A mark needs something to stand under: take the character before an empty one.
    this.marks = marks.map((m) => (m.to > m.from ? m : { ...m, from: Math.max(0, m.from - 1), to: Math.max(1, m.from) }));
    this.draw();
  }

  draw() { this.pre.innerHTML = painted(this.text, this.known.text === this.text ? this.known.tokens : guess(this.text), this.marks); }
}
