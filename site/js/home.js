// The start page. SPDX-License-Identifier: 0BSD
import { Seal, frame, underprint } from "./guilloche.js";
import { bytes, compiler, explain } from "./checker.js";
import { Editor } from "./editor.js";
import { lamp } from "./lamp.js";
import { box, mistakes, ring, speed } from "./sections.js";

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
// Edits to try. `code` is what the checker answers to each (a test asks it); the words are ours.
export const TRIES = [
  { name: "Book seat 40", code: "E2035", text: swap("seats, 12);\n  io", "seats, 40);\n  io"), at: [9, "40)"], head: "There is no seat 40.",
    say: "Seats run from 0 to 39, so <code>0 &lt;= 40 &amp;&amp; 40 &lt; 40</code> is false, and <code>book</code> demands it from every caller." },
  { name: "Promise too little", code: "E2035", text: swap("at < n,", "at <= n,"), at: [4, "at, 1)"], head: "It breaks when <span class=v>at = 0</span> and <span class=v>n = 0</span>.",
    say: "<code>Array.set</code> needs <code>at &lt; n</code>. The promise only says <code>at &lt;= n</code>, and these numbers fit it." },
  { name: "Forget to free", code: "E2503", text: swap("  Array.drop(i64, 40, seats);\n", ""), at: [9, "seats"], head: "<code>seats</code> is never freed.",
    say: "Free it with <code>Array.drop(i64, 40, ..)</code>, return it, or pass it on. There is no garbage collector to clean up after you." },
  { name: "Free it twice", code: "E2502", text: swap("  0\n}\n", "  Array.drop(i64, 40, seats);\n  0\n}\n"), at: [12, "seats"], head: "<code>seats</code> is freed twice.",
    say: "The first time is one line above. After that the name is dead: Vow does not let you use it again." },
];

const el = { word: $(".word"), verdict: $(".verdict"), micro: $("textPath"), edge: $(".edge"), tries: $(".tries") };
const seal = new Seal($(".seal canvas"));
const redraw = frame(el.edge, { seal: $(".seal") });
for (const c of document.querySelectorAll(".under")) underprint(c);

// Until the checker is loaded: 32 bytes of the text without comments and white space.
function digest(text) {
  const s = text.replace(/\/\/.*/g, "").replace(/\s+/g, " ");
  return Uint8Array.from({ length: 32 }, (_, i) => {
    let h = 0x811c9dc5 ^ (i * 0x9e3779b1);
    for (let k = 0; k < s.length; k++) h = Math.imul(h ^ s.charCodeAt(k), 0x01000193);
    h ^= h >>> 15;
    h = Math.imul(h, 0x2c1b3c6d);
    return (h ^ (h >>> 12)) & 255;
  });
}

function stamp(hash, kept, { head, say }) {
  seal.set(hash, kept);
  const id = [...hash].map((b) => b.toString(16).padStart(2, "0")).join("");
  el.micro.textContent = `${kept ? "every proof holds" : "not every proof holds"} ${id} ${kept ? "vow kept" : "vow broken"} ${id} `;
  el.word.innerHTML = kept ? "vow<br>kept" : "vow<br>broken";
  el.verdict.innerHTML = `<h2>${head}</h2><p>${say}</p>`;
  if (el.edge.dataset.state !== (kept ? "kept" : "broken")) {
    el.edge.dataset.state = kept ? "kept" : "broken";
    redraw();
  }
}

const KEPT = { head: "Every proof holds.", say: "The seat exists, the array is freed once, and nothing is tested at run time. The seal is drawn from the program&rsquo;s own hash." };
const editor = new Editor($(".editor"), { change: () => check() });
let latest = 0;

// The answer that is known beforehand comes at once; the checker's own as soon as it is there.
async function check() {
  const text = editor.text;
  const mine = ++latest;
  const known = TRIES.find((t) => t.text === text);
  for (const b of el.tries.querySelectorAll("button")) b.setAttribute("aria-pressed", String(b.dataset.text === text));
  if (known) {
    const line = text.split("\n").slice(0, known.at[0] - 1).reduce((n, l) => n + l.length + 1, 0);
    const from = text.lastIndexOf(known.at[1], text.indexOf("\n", line));
    editor.mark([{ from, to: from + known.at[1].length, kind: "bad" }]);
  }
  if (known || text === START) stamp(digest(text), !known, known ?? KEPT);
  let vow;
  try { vow = await compiler(); } catch (e) {
    if (mine === latest && !known && text !== START) stamp(digest(text), false, { head: "The checker did not load.", say: "Your browser could not start it. The programs behind the buttons still show what it says." });
    console.warn(e);
    return;
  }
  const result = await vow.check({ "main.vow": text });
  if (mine !== latest || !result) return;
  editor.paint = vow.paint ? (t) => vow.paint(t) : editor.paint;
  editor.mark(result.diagnostics.filter((d) => d.file === "main.vow").map((d) => ({ from: d.from, to: d.to, kind: "bad" })));
  stamp(bytes(result.hash), result.ok, text === START && result.ok ? KEPT : known && result.diagnostics[0]?.code === known.code ? known : explain(result));
}

for (const t of TRIES) {
  const b = document.createElement("button");
  b.type = "button";
  b.textContent = t.name;
  b.dataset.text = t.text;
  b.onclick = () => { editor.text = b.getAttribute("aria-pressed") === "true" ? START : t.text; check(); };
  el.tries.append(b);
}
editor.text = START;
check();

lamp($(".lamp"));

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

mistakes($("#mistakes"));
ring($("#overflow"));
speed($("#speed"));
box($("#box"));
