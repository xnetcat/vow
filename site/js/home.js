// The start page. SPDX-License-Identifier: 0BSD
import { Seal, frame, underprint } from "./guilloche.js";

const $ = (s, el = document) => el.querySelector(s);
const START = `// Whoever books a seat has to prove that it exists.
fn book(n: i64, seats: Array(i64, n), at: i64,
        ghost ok: Eq(Bool, 0 <= at && at < n, true)) -> Array(i64, n) {
  Array.set(i64, n, seats, at, 1)
}

proc main() -> i64 {
  let seats = Array.new(i64, 40, 0);
  let seats = book(40, seats, 12);
  io.print_i64(Array.get(i64, 40, seats, 12));
  Array.drop(i64, 40, seats);
  0
}
`;
const swap = (a, b) => START.replace(a, b);
// Edits, each with what the checker answers. (To be asked live as soon as the checker's module is in.)
const TRIES = [
  { name: "Book seat 40", text: swap("seats, 12);\n  io", "seats, 40);\n  io"), mark: [9, "40)"], head: "There is no seat 40.",
    say: "Seats run from 0 to 39, so <code>0 <= 40 && 40 < 40</code> is false, and <code>book</code> demands it from every caller." },
  { name: "Promise too little", text: swap("at < n,", "at <= n,"), mark: [4, "at, 1)"], head: "It breaks when <span class=v>at = 0</span> and <span class=v>n = 0</span>.",
    say: "<code>Array.set</code> needs <code>at < n</code>. The promise only says <code>at <= n</code>, and these numbers fit it." },
  { name: "Forget to free", text: swap("  Array.drop(i64, 40, seats);\n", ""), mark: [9, "seats"], head: "<code>seats</code> is never freed.",
    say: "Free it with <code>Array.drop(i64, 40, ..)</code>, return it, or pass it on. There is no garbage collector to clean up after you." },
  { name: "Free it twice", text: swap("  0\n}\n", "  Array.drop(i64, 40, seats);\n  0\n}\n"), mark: [12, "seats"], head: "<code>seats</code> is freed twice.",
    say: "The first time is one line above. After that the name is dead: Vow does not let you use it again." },
];

const el = { pre: $(".editor pre"), text: $(".editor textarea"), word: $(".word"), verdict: $(".verdict"), micro: $("textPath"), edge: $(".edge"), tries: $(".tries") };
const seal = new Seal($(".seal canvas"));
const redraw = frame(el.edge, { seal: $(".seal") });
underprint($(".under"));

const esc = (s) => s.replace(/&(?!\w+;)/g, "&amp;").replace(/<(?!\/?(code|span)\b)/g, "&lt;");
const plain = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;");
const WORDS = /(\/\/.*)|("(?:[^"\\]|\\.)*")|\b(fn|proc|let|if|else|match|loop|continue|break|type|ghost|ref|import|with|lemma|rec|derive|decreases|par|spawn|return)\b|\b(i64|f64|Bool|Str|Unit|Array|Bytes|Eq|Own|Type)\b|\b(\d[\d_]*)\b|([a-z_]\w*(?:\.\w+)*)(?=\()/g;

function paint(text, mark) {
  const kind = ["", "c", "s", "k", "t", "n", "p"];
  const show = (s) => {
    let out = "", at = 0;
    for (const m of s.matchAll(WORDS)) {
      const k = m.slice(1).findIndex((x) => x !== undefined) + 1;
      out += plain(s.slice(at, m.index)) + `<span class="t-${kind[k]}">${plain(m[0])}</span>`;
      at = m.index + m[0].length;
    }
    return out + plain(s.slice(at));
  };
  el.pre.innerHTML = text.split("\n").map((line, i) => {
    if (!mark || mark[0] !== i + 1) return show(line);
    const at = line.lastIndexOf(mark[1]);
    return at < 0 ? show(line) : show(line.slice(0, at)) + `<span class="bad">${show(mark[1])}</span>` + show(line.slice(at + mark[1].length));
  }).join("\n") + "\n";
}

// Until the checker brings its own: 32 bytes of the text without comments and white space.
function digest(text) {
  const s = text.replace(/\/\/.*/g, "").replace(/\s+/g, " ");
  const out = new Uint8Array(32);
  for (let i = 0; i < 32; i++) {
    let h = 0x811c9dc5 ^ (i * 0x9e3779b1);
    for (let k = 0; k < s.length; k++) h = Math.imul(h ^ s.charCodeAt(k), 0x01000193);
    h ^= h >>> 15; h = Math.imul(h, 0x2c1b3c6d); h ^= h >>> 12;
    out[i] = h & 255;
  }
  return out;
}

function show(text) {
  const t = TRIES.find((x) => x.text === text);
  const kept = text === START;
  el.text.value = text;
  paint(text, t?.mark);
  const bytes = digest(text);
  seal.set(bytes, kept);
  const id = [...bytes].map((b) => b.toString(16).padStart(2, "0")).join("");
  el.micro.textContent = `${kept ? "every proof holds" : "not every proof holds"} ${id} ${kept ? "vow kept" : "vow broken"} ${id} `;
  el.word.innerHTML = kept ? "vow<br>kept" : "vow<br>broken";
  el.verdict.innerHTML = kept
    ? "<h2>Every proof holds.</h2><p>The seat exists, the array is freed once, and nothing is tested at run time. The seal is drawn from the program&rsquo;s own hash.</p>"
    : t ? `<h2>${esc(t.head)}</h2><p>${esc(t.say)}</p>` : "<h2>Not checked in this draft.</h2><p>The checker itself moves in here next.</p>";
  el.edge.dataset.state = kept ? "kept" : "broken";
  redraw();
  for (const b of el.tries.querySelectorAll("button")) b.setAttribute("aria-pressed", String(b.dataset.text === text));
}

for (const t of TRIES) {
  const b = document.createElement("button");
  b.type = "button";
  b.textContent = t.name;
  b.dataset.text = t.text;
  b.onclick = () => show(b.getAttribute("aria-pressed") === "true" ? START : t.text);
  el.tries.append(b);
}
el.text.addEventListener("input", () => show(el.text.value));
show(START);

// The lamp.
const root = document.documentElement;
const lamp = $(".lamp");
const lit = () => root.dataset.lamp === "on";
lamp.setAttribute("aria-pressed", String(lit()));
lamp.onclick = () => {
  root.dataset.lamp = lit() ? "off" : "on";
  lamp.setAttribute("aria-pressed", String(lit()));
  try { localStorage.lamp = root.dataset.lamp; } catch { /* private window */ }
  dispatchEvent(new Event("vow-lamp"));
};

// Install.
const COMMANDS = {
  agent: `Read ${new URL("llms.txt", location.href)} and set up Vow in this project.`,
  shell: "curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh",
};
const cmd = $(".cmd code");
for (const b of document.querySelectorAll(".who button")) {
  b.onclick = () => {
    for (const o of document.querySelectorAll(".who button")) o.setAttribute("aria-selected", String(o === b));
    cmd.textContent = COMMANDS[b.dataset.cmd];
  };
}
cmd.textContent = COMMANDS.agent;
$(".cmd button").onclick = async (e) => {
  await navigator.clipboard.writeText(cmd.textContent);
  e.target.textContent = "Copied";
  setTimeout(() => (e.target.textContent = "Copy"), 1400);
};
