// The playground. SPDX-License-Identifier: 0BSD
import { Seal } from "./guilloche.js";
import { compiler, explain, paint, place, print } from "./checker.js";
import { Editor } from "./editor.js";
import { lamp } from "./lamp.js";
import { plain, ticked } from "./text.js";

const $ = (s, el = document) => el.querySelector(s);
lamp($(".lamp"));
const seal = new Seal($(".seal canvas"));
const el = { word: $(".word"), verdict: $(".verdict"), found: $(".found"), out: $(".out pre"), view: $(".out .view"), lines: $(".lines"), pick: $("select"), go: $(".go") };
const editor = new Editor($(".editor"), { change: () => { count(); check(); keep(); } });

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
    el.verdict.innerHTML = "<h2>The compiler did not load.</h2><p>It is a WebAssembly module of about one and a half megabytes. Look at the console for the reason, and load the page again.</p>";
    console.warn(e);
    return;
  }
  const [r, colours] = await Promise.all([vow.check(text, { proved: true }), paint(vow, text)]);
  if (mine !== latest || !r) return;
  editor.tokens(text, colours);
  const here = r.diagnostics.filter((d) => d.file === "main.vow");
  editor.mark(here.map((d) => ({ ...place(text, d), kind: "bad" })));
  count(new Set(here.map((d) => lineOf(d.from))));
  seal.set(print(r.hash, text), r.ok);
  el.word.innerHTML = r.ok ? "vow<br>kept" : "vow<br>broken";
  const { head, say } = explain(r);
  el.verdict.innerHTML = `<h2>${head}</h2><p>${say.replace('href="docs/', 'href="../docs/')}</p>`;
  el.found.innerHTML = (r.ok ? r.proved ?? [] : []).map((p) => `<li><button type="button" data-from="${p.from}" data-to="${p.to}"><small>${lineOf(p.from)}</small><span><code>${plain(p.goal)}</code>${p.by ? `<br><small>for ${ticked(p.by)}</small>` : ""}</span></button></li>`).join("")
    + r.diagnostics.map((d) => `<li class="wrong"><button type="button" data-from="${d.from}" data-to="${d.to}"><small>${lineOf(d.from)}</small><span><b>${plain(d.code)}</b> ${plain(d.message)}</span></button><pre>${plain((d.notes ?? []).join("\n"))}</pre></li>`).join("");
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

// Threads share memory, which the browser allows only with headers that this host may not send. A service worker adds
// them (shared-memory.js), and then the page has to be loaded once more. False when that did not help or is not possible.
async function shareMemory() {
  if (crossOriginIsolated || !navigator.serviceWorker || sessionStorage.again) return false;
  const script = new URL("../shared-memory.js", import.meta.url);
  for (const scope of ["../play/", "../compiler/"]) {
    const r = await navigator.serviceWorker.register(script, { scope: new URL(scope, import.meta.url) });
    const it = r.installing ?? r.waiting;
    if (it) await new Promise((resolve) => { it.onstatechange = () => { if (["activated", "redundant"].includes(it.state)) resolve(); }; });
  }
  sessionStorage.again = "run";
  history.replaceState(null, "", `#p=${await pack(editor.text)}`);
  location.reload();
  return true;
}

let page; // the page that runs
async function run() {
  const text = editor.text;
  page?.stop();
  page = undefined;
  el.out.textContent = "";
  el.view.replaceChildren();
  el.go.disabled = true;
  const end = (s) => { el.out.textContent += `${el.out.textContent && !el.out.textContent.endsWith("\n") ? "\n" : ""}${s}`; };
  try {
    const vow = await compiler();
    if (!/\bproc\s+main\s*\(/.test(text)) {
      page = await vow.runPage(text, el.view, { failed: (e) => end(`Stopped: ${e.message}`) });
      if (!page.ok) end("Not run: it does not check, or it has neither a main nor a view.");
    } else {
      const r = await vow.run(text, { onOutput: (t) => { el.out.textContent += t; el.out.scrollTop = el.out.scrollHeight; } });
      if (r.code === 126 && /share memory/.test(r.errors)) {
        el.out.textContent = "";
        if (await shareMemory()) return end("This program has threads. The page is loaded again so that they can share memory.");
        end("Not run: this program has threads, and your browser does not let them share memory here. It runs with `vow run`.");
      } else if (r.code === 125) end("Not run: it does not check.");
      else if (r.stopped === "time") end("Stopped after 10 seconds.");
      else if (r.stopped) end("Stopped: that is a lot of output.");
      else end(`(status ${r.code}, ${Math.round(r.ran)} ms)`);
    }
  } catch (e) { end(`Stopped: ${e.message}`); }
  el.go.disabled = false;
}
el.go.onclick = run;
addEventListener("keydown", (e) => { if ((e.ctrlKey || e.metaKey) && e.key === "Enter") { e.preventDefault(); run(); } });
$(".format").onclick = async () => { const { text } = await (await compiler()).format(editor.text); if (text && text !== editor.text) { editor.text = text; count(); check(); keep(); } };

// The program is kept in the address, packed, so that a link is a program and no server has it.
const pack = async (s) => {
  const z = new Response(new Blob([s]).stream().pipeThrough(new CompressionStream("deflate-raw")));
  return btoa(String.fromCharCode(...new Uint8Array(await z.arrayBuffer()))).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
};
const unpack = async (s) => {
  const b = Uint8Array.from(atob(s.replace(/-/g, "+").replace(/_/g, "/")), (c) => c.charCodeAt(0));
  // A short link can unpack to very much: no program has more than this.
  let room = 1 << 20;
  const most = new TransformStream({ transform(part, to) { if ((room -= part.length) < 0) throw new Error("the program in the link is too long"); to.enqueue(part); } });
  return await new Response(new Blob([b]).stream().pipeThrough(new DecompressionStream("deflate-raw")).pipeThrough(most)).text();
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
if (sessionStorage.again === "run") { sessionStorage.again = "done"; run(); }
