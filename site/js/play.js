// The playground: files, an editor, and what comes of them. SPDX-License-Identifier: 0BSD
import "./theme.js";
import { again, load, paint, parts, shareMemory, tell } from "./checker.js";
import { Editor, painted } from "./editor.js";
import { files as unpacked, hash } from "./link.js";
import { help } from "./help.js";
import { copy, plain, ticked } from "./text.js";

const $ = (s, el = document) => el.querySelector(s), $$ = (s, el = document) => [...el.querySelectorAll(s)];
const MAIN = "main.vow", NAME = /^[\w-]+(\/[\w-]+)*\.vow$/;
const out = $(".printed"), view = $(".view"), nothing = $(".nothing"), state = $(".state p"), args = $("#args"), input = $("#input"), live = $(".state input"), go = $(".go"), box = $(".examples");

// ----- The files -----

let files = { [MAIN]: "" }, open = MAIN; // by their names, the main one first
let hint = ""; // what is said beside the names of the files
const looks = {}; // where the caret and the text were, by file
const editor = new Editor($(".write .editor"), { label: "The program", change: () => { files[open] = editor.text; hint = ""; changed(); } });

function show(name) {
  looks[open] = [editor.field.selectionStart, editor.host.scrollTop];
  open = name;
  editor.text = files[name];
  const [at, top] = looks[name] ?? [0, 0];
  editor.field.setSelectionRange(at, at);
  editor.host.scrollTop = top;
  if (said) tell(editor, said, name);
  tabs();
  colour();
}
async function colour() {
  const vow = await load(say), text = editor.text;
  if (!vow) return;
  const tokens = await paint(vow, text);
  if (text === editor.text) { editor.tokens(text, tokens); editor.draw(); }
}
function tabs() {
  const wrong = new Set(said?.diagnostics.map((d) => d.file)), names = Object.keys(files);
  $(".files").innerHTML = names.map((n) => `<button type="button" data-file="${plain(n)}" aria-pressed="${n === open}"${wrong.has(n) ? ' class="wrong"' : ""}>${plain(n)}</button>${n === open && n !== MAIN ? `<button type="button" class="off" aria-label="Remove ${plain(n)}">×</button>` : ""}`).join("") + '<button type="button" class="add" aria-label="Add a file" title="Add a file">+</button>' + (hint && `<p role="status">${hint}</p>`);
}
let gone; // the last file that was removed
$(".files").addEventListener("click", (e) => {
  const b = e.target.closest("button");
  if (!b) return;
  if (b.dataset.file) { if (b.dataset.file !== open) show(b.dataset.file); return; }
  if (b.classList.contains("off")) {
    gone = [open, files[open], Object.keys(files)];
    delete files[open];
    hint = `${plain(gone[0])} is removed. <button type="button" class="back">Take it back</button>`;
    open = MAIN;
    show(MAIN);
    return changed();
  }
  if (b.classList.contains("back")) {
    const [name, text, order] = gone;
    files = Object.fromEntries(order.map((n) => [n, n === name ? text : files[n] ?? ""]));
    hint = "";
    show(name);
    return changed();
  }
  hint = "";
  const field = document.createElement("input");
  Object.assign(field, { value: "part.vow", spellcheck: false, ariaLabel: "The name of the new file" });
  b.replaceWith(field);
  field.focus();
  field.setSelectionRange(0, 4);
  let done = false;
  const end = (yes) => {
    if (done) return;
    done = true;
    const name = field.value.trim().replace(/(\.vow)?$/, ".vow");
    if (!yes || files[name] !== undefined) return tabs();
    if (!NAME.test(name)) { hint = "A name has only letters, digits, <code>_</code> and <code>-</code>."; return tabs(); }
    files[name] = "";
    hint = `Write <code>import "${plain(name)}";</code> in the file that uses it.`;
    show(name);
    changed();
    editor.field.focus();
  };
  field.onkeydown = (k) => { if (k.key !== "Enter" && k.key !== "Escape") return; k.preventDefault(); end(k.key === "Enter"); };
  field.onblur = () => end(true);
});

// ----- What to show of it -----

const views = $$(".views button"), narrow = matchMedia("(max-width: 899px)");
let shown = "out";
function turn(id, focus) {
  if (id === "code" && !narrow.matches) id = "out";
  shown = id;
  document.body.dataset.show = id;
  for (const b of views) { const on = b.id === `t-${id}`; b.setAttribute("aria-selected", String(on)); b.tabIndex = on ? 0 : -1; if (on && focus) b.focus(); }
  for (const p of $$(".read")) p.hidden = p.id !== id && !(id === "code" && p.id === "out");
  fill();
}
for (const b of views) b.onclick = () => turn(b.id.slice(2));
$(".views").addEventListener("keydown", (e) => {
  const some = views.filter((b) => b.offsetParent), i = some.indexOf(document.activeElement);
  const to = { ArrowRight: i + 1, ArrowLeft: i - 1, Home: 0, End: some.length - 1 }[e.key];
  if (i < 0 || to === undefined) return;
  e.preventDefault();
  turn(some[(to + some.length) % some.length].id.slice(2), true);
});
narrow.addEventListener("change", () => turn(shown === "code" ? "out" : shown));

const say = (html, wrong = false) => { state.innerHTML = html; state.classList.toggle("wrong", wrong); };
const line = (name, at) => files[name].slice(0, at).split("\n").length;
const where = (name, from, to) => `data-file="${plain(name)}" data-from="${from}" data-to="${to}"`;
const named = (name, at) => `${name === open || Object.keys(files).length === 1 ? "Line" : `${plain(name)}, line`} ${line(name, at)}`;

/** Goes to a place in the program. */
function visit(b) {
  const { file, from, to } = b.dataset;
  if (narrow.matches) turn("code");
  if (file !== open) show(file);
  editor.field.focus({ preventScroll: true });
  editor.field.setSelectionRange(+from, +to);
  editor.select();
  const l = editor.lines()[editor.line(+from)], room = editor.host.clientHeight;
  if (l && (l.offsetTop < editor.host.scrollTop || l.offsetTop > editor.host.scrollTop + room - 60)) editor.host.scrollTo({ top: l.offsetTop - room / 3, behavior: "instant" });
}
addEventListener("click", (e) => { const b = e.target.closest?.("button[data-from]"); if (b) visit(b); });
// Pointing at a proof shows in the program where it is needed.
$("#proofs").addEventListener("pointerover", (e) => light(e.target.closest("button[data-from]")));
$("#proofs").addEventListener("pointerleave", () => light());
function light(b) {
  if (said?.ok && !narrow.matches) editor.show(b?.dataset.file === open ? [{ from: +b.dataset.from, to: +b.dataset.to, kind: "lit" }] : []);
}

// ----- Checking -----

let said, latest = 0, waits, saves; // the last answer of the compiler; the number of the last question
const isPage = () => /\b(proc|fn)\s+view\s*\(/.test(files[MAIN]) && /std\/ui\.vow/.test(files[MAIN]);
const isProgram = () => /\bproc\s+main\s*\(/.test(files[MAIN]);

function changed() {
  latest++;
  clearTimeout(waits);
  waits = setTimeout(check, 160);
  clearTimeout(saves);
  saves = setTimeout(save, 500);
}
async function save() { clearTimeout(saves); saves = 0; const h = await hash(files); if (location.hash !== h) history.replaceState(null, "", h); mark(""); }

async function check(run = live.checked && allowed) {
  clearTimeout(waits);
  const mine = ++latest, name = open, text = editor.text, vow = await load(say);
  if (!vow) return;
  stopRun();
  const [r, tokens] = await Promise.all([vow.check(files, { proved: true }), paint(vow, text)]);
  if (mine !== latest || !r) return;
  said = r;
  if (name === open) { editor.tokens(text, tokens); tell(editor, r, open); }
  tabs();
  const n = r.proved?.length ?? 0;
  $("#t-proofs").innerHTML = `Proofs${r.ok ? ` <small>${n}</small>` : ""}`;
  fill();
  $(".call").hidden = isPage() || !isProgram();
  if (!r.ok) return refused(r);
  if (run) return start(vow, mine);
  say(`${count(n, "proof")} found.${allowed ? "" : " Press Run to start it."}`);
}
const count = (n, what) => `${n} ${what}${n === 1 ? "" : "s"}`;

function refused(r) {
  const [d] = r.diagnostics, here = files[d?.file] !== undefined;
  page?.stop();
  page = undefined;
  view.hidden = nothing.hidden = true;
  say(`${count(r.diagnostics.length, "error")}, so it is not run.${here ? ` <button type="button" ${where(d.file, d.from, d.to)}>${named(d.file, d.from)}</button>` : ""}`, true);
  out.classList.remove("old");
  out.innerHTML = r.diagnostics.slice(0, 20).map((d) => `<div class="told">${files[d.file] === undefined ? "" : `<button type="button" ${where(d.file, d.from, d.to)}>${named(d.file, d.from)}</button>`}<pre>${plain(d.text.trimEnd())}</pre></div>`).join("");
}

// ----- Running -----

// A program from a link is not started before somebody asks for it: it may be a page, which can load things.
let allowed = false, page, running;
function stopRun() { running?.abort(); running = undefined; }

/** Runs a program that is known to check. */
async function start(vow, mine, asked = false) {
  if (isPage() || isProgram()) say(`${count(said?.proved?.length ?? 0, "proof")} found. Building.`);
  if (isPage()) return draw(vow, mine);
  page?.stop();
  page = undefined;
  view.hidden = true;
  if (!isProgram()) return idle();
  nothing.hidden = true;
  // What the last run has printed stays until this one prints something.
  out.classList.add("old");
  let fresh = true;
  const stop = (running = new AbortController());
  const clear = () => { if (fresh) { fresh = false; out.textContent = ""; out.classList.remove("old"); } };
  const words = [...args.value.matchAll(/"([^"]*)"|\S+/g)].map((m) => m[1] ?? m[0]);
  const r = await vow.run(files, {
    args: words, input: input.value, signal: stop.signal,
    onOutput(text, stream) {
      if (stop.signal.aborted) return;
      clear();
      const part = stream === 1 ? document.createTextNode(text) : Object.assign(document.createElement("span"), { className: "errors", textContent: text });
      out.append(part);
    },
  });
  if (stop.signal.aborted || mine !== latest) return;
  running = undefined;
  if (r.code === 126 && /share memory/.test(r.errors)) {
    clear();
    out.textContent = "";
    if (!asked) return say('It has threads. <button type="button" class="threads">Load the page again</button> to let them share memory.');
    return threads();
  }
  clear();
  const n = said?.proved?.length ?? 0, time = `${Math.max(1, Math.round(r.ran ?? 0))} ms`;
  if (r.stopped === "time") return say("Stopped after 10 seconds.", true);
  if (r.stopped === "output") return say("Stopped: it printed more than a million characters.", true);
  if (r.code === 125) return say("It was not built.", true);
  if (!out.textContent) out.textContent = "";
  say(`${count(n, "proof")} found. Ran for ${time}${r.code ? ` and ended with status ${plain(r.code)}` : ""}${out.textContent ? "" : ", and printed nothing"}.`);
}
async function threads() {
  // An example that nobody changed stays at its own address.
  if (!/^#x=/.test(location.hash) || saves) await save();
  if (!(await shareMemory("play"))) say("It has threads, and this browser does not let them share memory here. <code>vow run</code> starts it.", true);
}
state.addEventListener("click", (e) => { if (e.target.closest(".threads")) threads(); });

async function draw(vow, mine) {
  // Each page gets an element of its own, so that the old one stays until the new one is there.
  const next = document.createElement("div"), one = await vow.runPage(files, next, { failed: (e) => say(`It stopped: ${plain(e.message)}`, true) });
  if (mine !== latest) return one.ok && one.stop();
  if (!one.ok) return one.diagnostics.length ? refused(one) : idle();
  page?.stop();
  page = one;
  out.textContent = "";
  nothing.hidden = true;
  view.hidden = false;
  view.replaceChildren(next);
  say(`${count(said?.proved?.length ?? 0, "proof")} found. The page is ${size(one.size)} of WebAssembly.`);
}
let rope;
function idle() {
  out.textContent = "";
  out.classList.remove("old");
  view.hidden = true;
  nothing.hidden = false;
  $("p", nothing).innerHTML = Object.values(files).some((t) => t.trim()) ? "It has no <code>proc main</code>, so there is nothing to run. The proofs are found all the same." : "Write a <code>proc main</code>, or begin with one of the examples.";
  say(`${count(said?.proved?.length ?? 0, "proof")} found.`);
  rope ??= import("./loose.js").then((m) => m.loose($(".loose")));
}
async function run() {
  allowed = true;
  if (narrow.matches || shown !== "out") turn("out");
  go.disabled = true;
  try {
    await check(false);
    if (said?.ok) await start(await load(say), latest, true);
  } finally { go.disabled = false; }
}
go.onclick = run;
$(".call").onsubmit = (e) => { e.preventDefault(); run(); };
$(".call button").onclick = (e) => { input.hidden = !input.hidden; e.target.setAttribute("aria-expanded", String(!input.hidden)); if (!input.hidden) input.focus(); };
live.onchange = () => { if (live.checked) { allowed = true; check(); } };

// ----- The other views -----

const size = (n) => (n < 10000 ? `${n.toLocaleString("en")} bytes` : `${(n / 1024).toFixed(0)} kB`);
let filled = {}; // for which state of the program a view was made
function fill() {
  const make = { proofs, long, wasm }[shown], key = JSON.stringify(files);
  if (!make || !said || filled[shown] === key) return;
  filled[shown] = key;
  make($(`#${shown}`)).catch((e) => { filled = {}; console.error(e); });
}
async function proofs(el) {
  const all = said.proved ?? [];
  el.innerHTML = `${said.ok ? "" : "<p>These hold in the parts of the program that check.</p>"}${all.map((p) => `<button type="button" class="fact" ${where(p.file, p.from, p.to)}><b>${line(p.file, p.from)}</b><span><code>${plain(p.goal.replace(/^Eq\(Bool, (.*), true\)$/, "$1"))}</code>${p.by ? `<small>for ${ticked(p.by)}</small>` : ""}</span></button>`).join("") || "<p>The program needs none: nothing in it has a condition.</p>"}`;
}
async function long(el) {
  const vow = await load(say), key = JSON.stringify(files), r = await vow.expand({ ...files });
  if (key !== JSON.stringify(files)) return;
  if (!r.text?.trim()) return (el.innerHTML = `<p>${r.ok === false && r.diagnostics?.length ? "It does not check yet." : "Every declaration in this file is in its long form already."}</p>`);
  const tokens = await paint(vow, r.text);
  el.innerHTML = `<p>What the short forms and each <code>derive</code> stand for, as <code>vow expand</code> prints it.</p><pre class="code" tabindex="0">${painted(r.text, tokens).map((l) => `<span class="l">${l || "\u200b"}</span>`).join("")}</pre>`;
}

const SECTIONS = ["Names", "Types", "Imports", "Function list", "Tables", "Memory", "Globals", "Exports", "Start", "Elements", "Code", "Data", "Data count"];
/** The sizes of the parts of a module. */
export function sections(b) {
  const all = new Map();
  for (let i = 8; i < b.length;) {
    const from = i, id = b[i++];
    let n = 0, by = 0, c;
    do { c = b[i++]; n += (c & 127) * 2 ** by; by += 7; } while (c & 128);
    i += n;
    all.set(id, (all.get(id) ?? 0) + i - from);
  }
  return [...all].map(([id, n]) => [SECTIONS[id] ?? `Section ${id}`, n]).sort((a, b) => b[1] - a[1]);
}
let link;
async function wasm(el) {
  const vow = await load(say), key = JSON.stringify(files);
  el.innerHTML = "<p>Building.</p>";
  const r = said.ok && (isPage() || isProgram()) ? await vow.build(files, { page: isPage() }) : null;
  if (key !== JSON.stringify(files)) return;
  if (!r?.wasm) return (el.innerHTML = `<p>${said.ok ? "It has no <code>proc main</code>, so there is nothing to build." : "It is not built before it checks."}</p>`);
  const packed = (await new Response(new Blob([r.wasm]).stream().pipeThrough(new CompressionStream("gzip"))).arrayBuffer()).byteLength;
  const all = sections(r.wasm), most = all[0][1], asks = [...new Set(WebAssembly.Module.imports(new WebAssembly.Module(r.wasm)).map((x) => x.name))];
  if (link) URL.revokeObjectURL(link);
  link = URL.createObjectURL(new Blob([r.wasm], { type: "application/wasm" }));
  el.innerHTML = `<p class="size">${r.size.toLocaleString("en")}<small>bytes</small></p><p>${packed.toLocaleString("en")} bytes with gzip.</p>
<table><tbody>${all.map(([name, n]) => `<tr><th>${name}</th><td>${n.toLocaleString("en")}</td><td><i style="width:${(100 * n) / most}%"></i></td></tr>`).join("")}</tbody></table>
<h3>What it asks the browser for</h3><p>${asks.map((a) => `<code>${plain(a)}</code>`).join(", ") || "Nothing."}</p><a class="do get" href="${link}" download="main.wasm">Download</a>`;
}

// ----- What the buttons do -----

$(".format").onclick = async () => {
  const vow = await load(say), text = editor.text;
  if (!vow) return;
  const r = await vow.format(text), at = editor.line(editor.field.selectionStart), top = editor.host.scrollTop;
  if (!r.text) return say("It cannot be formatted before it can be read.", true);
  if (r.text === text || editor.text !== text) return;
  editor.put(r.text, 0, text.length);
  const lines = r.text.split("\n"), to = lines.slice(0, Math.min(at, lines.length - 1)).join("\n").length + (at ? 1 : 0);
  editor.field.setSelectionRange(to, to);
  editor.host.scrollTop = top;
  editor.select();
};
$(".share").onclick = async (e) => { await save(); copy(e.target, location.href); };
addEventListener("keydown", (e) => {
  if (!(e.ctrlKey || e.metaKey) || e.shiftKey || e.altKey) return;
  if (e.key === "Enter") { e.preventDefault(); run(); }
  if (e.key === "s") { e.preventDefault(); $(".format").click(); }
});

// ----- Examples and links -----

let examples = [];
function mark(id) {
  for (const a of $$("a", box)) a.dataset.id === id ? a.setAttribute("aria-current", "true") : a.removeAttribute("aria-current");
  const x = examples.find((x) => x.id === id);
  $(".about").innerHTML = x ? `<b>${plain(x.name)}</b> ${ticked(x.about)}` : "";
}
$(".pick").onclick = () => { box.showModal(); const a = $("[aria-current]", box) ?? $("a", box); a?.focus({ preventScroll: true }); a?.scrollIntoView({ block: "center" }); };
box.addEventListener("click", (e) => {
  const a = e.target.closest("a");
  if (e.target === box || a) box.close();
  if (a && a.hash === location.hash) begin();
});
const data = (name) => fetch(new URL(`../data/${name}.json`, import.meta.url)).then((r) => { if (!r.ok) throw new Error(`${name}: ${r.status}`); return r.json(); });

function put(all, words = "") {
  clearTimeout(waits);
  clearTimeout(saves);
  stopRun();
  files = all;
  open = MAIN;
  hint = "";
  said = undefined;
  filled = {};
  for (const n in looks) delete looks[n];
  args.value = words;
  input.value = "";
  editor.text = files[MAIN];
  editor.field.setSelectionRange(0, 0);
  editor.host.scrollTop = 0;
  tabs();
}
/** Opens what the address says. */
async function begin() {
  const x = /^#x=(.+)$/.exec(location.hash)?.[1];
  let given;
  if (!x) try { given = await unpacked(location.hash); } catch (e) { console.warn(e); say("The link has no program that can be read.", true); }
  if (given) {
    put({ [MAIN]: "", ...given });
    mark("");
    allowed = false;
  } else {
    const e = examples.find((e) => e.id === x) ?? examples[0], [first, ...rest] = await data(`examples/${e.id}`);
    put(Object.fromEntries([[MAIN, first[1]], ...rest]), e.args);
    mark(e.id);
    allowed = true;
  }
  if (again() === "play") { allowed = true; return run(); }
  await check();
}

turn(narrow.matches ? "code" : "out");
tabs();
help(editor, async () => ({ vow: await load(say), files: open === MAIN ? files : null }));
try {
  examples = await data("examples");
  const groups = Map.groupBy ? Map.groupBy(examples, (x) => x.group) : examples.reduce((m, x) => m.set(x.group, [...(m.get(x.group) ?? []), x]), new Map());
  $("div", box).innerHTML = [...groups].map(([name, all]) => `<section><h3>${plain(name)}</h3>${all.map((x) => `<a href="#x=${plain(x.id)}" data-id="${plain(x.id)}"><b>${plain(x.name)}</b>${ticked(x.about)}</a>`).join("")}</section>`).join("");
} catch (e) { console.warn(e); say("The examples did not load.", true); }
addEventListener("hashchange", begin);
begin();
