// What the demonstrations on the start page share. SPDX-License-Identifier: 0BSD
import { sheet } from "./rope.js";
import { Editor, colours } from "./editor.js";
import { compiler, inTurn, paint } from "./checker.js";

export const $ = (s, el = document) => el.querySelector(s);
export const $$ = (s, el = document) => [...el.querySelectorAll(s)];
export const css = (name) => { const s = getComputedStyle(probe()); return (probe().style.color = `var(${name})`, s.color); };
let point;
const probe = () => (point ??= Object.assign(document.body.appendChild(document.createElement("i")), { hidden: true }));
export const mono = (size, weight = 600) => `${weight} ${size}px "Overpass Mono"`;
export const sans = (size, weight = 600) => `${weight} ${size}px Overpass`;

/** Calls `draw` with a clean sheet: now, when the size or the colours change, and when it asks for it. */
export function stage(canvas, draw) {
  let size = "";
  const again = () => { if (canvas.clientWidth) draw(sheet(canvas)); };
  new ResizeObserver(() => { const now = `${canvas.clientWidth} ${canvas.clientHeight}`; if (now !== size) { size = now; again(); } }).observe(canvas);
  addEventListener("vow-theme", again);
  document.fonts.ready.then(again);
  return again;
}

/** Buttons of which one is pressed. */
export function choice(group, choose) {
  const all = $$("button", group);
  const press = (b) => { for (const x of all) x.setAttribute("aria-pressed", String(x === b)); };
  for (const b of all) b.onclick = () => { press(b); choose(b); };
  return press;
}

const sources = new Map();
/** The text of a program in programs/. */
export function source(name) {
  if (!sources.has(name)) sources.set(name, fetch(new URL(`../programs/${name}.vow`, import.meta.url)).then((r) => { if (!r.ok) throw new Error(`${name}: ${r.status}`); return r.text(); }));
  return sources.get(name);
}

/** The editor for a painted `pre` that is in the page already. */
export function edit(host, change) {
  const pre = $("pre", host), text = pre.textContent.trimEnd();
  return new Editor(host, { text, tokens: colours(pre), label: host.dataset.label, change });
}

/** Calls the last of quick calls only, `ms` later. */
export function soon(f, ms = 160) { let t; return (...a) => { clearTimeout(t); t = setTimeout(() => f(...a), ms); }; }

/** Checks the text of an editor and paints it. Undefined when it was changed in the meantime. */
export async function check(editor, vow) {
  const text = editor.text, [r, tokens] = await Promise.all([inTurn(vow, text, () => text === editor.text), paint(vow, text)]);
  if (!r || text !== editor.text) return;
  editor.tokens(text, tokens);
  return r;
}

/** The numbers and lines of a run, or null after `say` was told what went wrong. */
export async function run(files, options, say) {
  const vow = await compiler(), r = await vow.run(files, options);
  if (r.code === 0) return r;
  say(r.code === 125 ? r.diagnostics[0]?.message ?? "It does not check." : r.stopped === "time" ? "Stopped after 10 seconds." : r.errors || `It ended with status ${r.code}.`);
  return null;
}
