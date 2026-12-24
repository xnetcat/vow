// The playground. SPDX-License-Identifier: 0BSD
import { Seal } from "./guilloche.js";
import { bytes, compiler, explain } from "./checker.js";
import { Editor } from "./editor.js";
import { lamp } from "./lamp.js";

const $ = (s, el = document) => el.querySelector(s);
lamp($(".lamp"));
const seal = new Seal($(".seal canvas"));
const el = { word: $(".word"), verdict: $(".verdict"), found: $(".found"), out: $(".out pre"), view: $(".out .view"), lines: $(".lines"), pick: $("select"), go: $(".go") };
const editor = new Editor($(".editor"), { change: () => { count(); check(); keep(); } });
const plain = (s) => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;");

function count(bad = new Set()) {
  const n = editor.text.split("\n").length;
  el.lines.innerHTML = Array.from({ length: n }, (_, i) => `<li${bad.has(i + 1) ? " class=bad-line" : ""}>${i + 1}</li>`).join("");
}
const lineOf = (at) => editor.text.slice(0, at).split("\n").length;

let latest = 0;
async function check() {
  const mine = ++latest;
  const text = editor.text;
  let vow;
  try { vow = await compiler(); } catch (e) {
    el.verdict.innerHTML = "<h2>The compiler did not load.</h2><p>It is a WebAssembly module of about a megabyte. Look at the console for the reason, and load the page again.</p>";
    console.warn(e);
    return;
  }
  const r = await vow.check({ "main.vow": text });
  if (mine !== latest || !r) return;
  editor.paint = vow.paint ? (t) => vow.paint(t) : editor.paint;
  const here = r.diagnostics.filter((d) => d.file === "main.vow");
  editor.mark(here.map((d) => ({ from: d.from, to: d.to, kind: "bad" })));
  count(new Set(here.map((d) => lineOf(d.from))));
  seal.set(bytes(r.hash), r.ok);
  el.word.innerHTML = r.ok ? "vow<br>kept" : "vow<br>broken";
  const { head, say } = explain(r);
  el.verdict.innerHTML = `<h2>${head}</h2><p>${say.replace('href="docs/', 'href="../docs/')}</p>`;
  el.found.innerHTML = (r.ok ? r.proved ?? [] : []).map((p) => `<li><button type="button" data-from="${p.from}" data-to="${p.to}"><small>${lineOf(p.from)}</small><span><code>${plain(p.goal)}</code>${p.by ? ` <small>${plain(p.by)}</small>` : ""}</span></button></li>`).join("")
    + r.diagnostics.map((d) => `<li class="wrong"><button type="button" data-from="${d.from}" data-to="${d.to}"><small>${lineOf(d.from)}</small><span><b>${d.code}</b> ${plain(d.message)}</span></button><pre>${plain((d.notes ?? []).join("\n"))}</pre></li>`).join("");
}
// Pointing at a fact shows where it is needed; choosing it goes there.
const light = (e, on) => {
  const b = e.target.closest?.("button[data-from]");
  if (!b) return;
  const lit = { from: +b.dataset.from, to: +b.dataset.to, kind: "lit" };
  editor.mark([...editor.marks.filter((m) => m.kind !== "lit"), ...(on ? [lit] : [])]);
};
el.found.addEventListener("pointerover", (e) => light(e, true));
el.found.addEventListener("pointerout", (e) => light(e, false));
el.found.addEventListener("click", (e) => {
  const b = e.target.closest("button[data-from]");
  if (b) { editor.field.focus(); editor.field.setSelectionRange(+b.dataset.from, +b.dataset.to); }
});

async function run() {
  el.out.textContent = "";
  el.view.replaceChildren();
  el.go.disabled = true;
  try {
    const vow = await compiler();
    const r = await vow.run({ "main.vow": editor.text }, { seconds: 10, onOutput: (t) => { el.out.textContent += t; el.out.scrollTop = el.out.scrollHeight; } });
    el.out.textContent += r.code === undefined ? "Not run: a proof is missing." : `${el.out.textContent && !el.out.textContent.endsWith("\n") ? "\n" : ""}(status ${r.code}, ${Math.round(r.ms)} ms)`;
  } catch (e) { el.out.textContent += `Stopped: ${e.message}`; }
  el.go.disabled = false;
}
el.go.onclick = run;
addEventListener("keydown", (e) => { if ((e.ctrlKey || e.metaKey) && e.key === "Enter") { e.preventDefault(); run(); } });
$(".format").onclick = async () => { const t = await (await compiler()).format(editor.text); if (t && t !== editor.text) { editor.text = t; count(); check(); keep(); } };

// The program is kept in the address, packed, so that a link is a program and no server has it.
const pack = async (s) => {
  const z = new Response(new Blob([s]).stream().pipeThrough(new CompressionStream("deflate-raw")));
  return btoa(String.fromCharCode(...new Uint8Array(await z.arrayBuffer()))).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
};
const unpack = async (s) => {
  const b = Uint8Array.from(atob(s.replace(/-/g, "+").replace(/_/g, "/")), (c) => c.charCodeAt(0));
  return await new Response(new Blob([b]).stream().pipeThrough(new DecompressionStream("deflate-raw"))).text();
};
let later;
function keep() { clearTimeout(later); later = setTimeout(async () => history.replaceState(null, "", `#p=${await pack(editor.text)}`), 400); }
$(".share").onclick = async (e) => {
  history.replaceState(null, "", `#p=${await pack(editor.text)}`);
  await navigator.clipboard.writeText(location.href);
  e.target.textContent = "Copied";
  setTimeout(() => (e.target.textContent = "Copy link"), 1400);
};

const examples = await (await fetch(new URL("../data/examples.json", import.meta.url))).json();
el.pick.innerHTML = examples.map((x, i) => `<option value="${i}">${plain(x.name)}</option>`).join("");
el.pick.onchange = () => { editor.text = examples[el.pick.value].text; el.out.textContent = ""; count(); check(); keep(); };
const given = /^#p=(.+)$/.exec(location.hash)?.[1];
editor.text = (given && (await unpack(given).catch(() => null))) || examples[0].text;
count();
check();
