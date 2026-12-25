// The compiler in the page, loaded when it is first needed, and what it says as notes in a text. SPDX-License-Identifier: 0BSD
import { plain, ticked } from "./text.js";

let loading;
export const compiler = () => (loading ??= import("../compiler/play.js").then(async (m) => {
  const vow = m.startPlay();
  await vow.ready;
  return vow;
}));

/** The compiler, or null: then `say` is told why. */
export async function load(say) {
  const slow = setTimeout(() => say("The compiler is loading."), 300);
  try { return await compiler(); } catch (e) {
    console.warn(e);
    say("The compiler did not load. Load the page again.");
    return null;
  } finally { clearTimeout(slow); }
}

let line = Promise.resolve();
/**
 * Checks `text` when the checks before it are done: the compiler answers only the newest of several, and the programs of a page share it.
 * Undefined when `same()` is false by then, because the text is another one.
 */
export function inTurn(vow, text, same) {
  const mine = line.then(async () => (same() ? await vow.check(text, { proved: true }) : undefined));
  line = mine.catch(() => {});
  return mine;
}

const goal = (d) => {
  const [, what, is] = /^Eq\(Bool, (.*), (true|false)\)$/.exec(d.goal) ?? [0, d.goal, "true"];
  return is === "true" ? what : / == /.test(what) && !/&&|\|\|/.test(what) ? what.replace(" == ", " != ") : `!(${what})`;
};
const first = (s) => `${s[0].toUpperCase()}${s.slice(1)}`;
const code = (d) => `<a href="${new URL("../docs/", import.meta.url).pathname}#find=${plain(d.code)}" data-code="${plain(d.code)}">${plain(d.code)}</a>`;

/** What a diagnostic says, as HTML in three parts: `head`, the `values` that break the program, and `more`. */
export function parts(d) {
  const notes = d.notes ?? [], wanted = /could not prove `([^`]+)`, argument \d+ of `([^`]+)`/.exec(d.message);
  if (d.code === "E2035" && d.goal) {
    const wraps = notes.filter((n) => / does not fit into an? /.test(n)).map((n) => ticked(n.replace(/ then: it wraps around to (.*)$/, ": it becomes $1"))).join(". ");
    if (d.counterexample?.length) return { head: `<span class="goal">${plain(goal(d))}</span> is false when`, values: d.counterexample, more: wraps && `${wraps}.` };
    if (d.goal === "false") return { head: wanted ? `<span class="goal">${plain(wanted[1])}</span> is false here` : "This can never hold", more: wanted ? `${ticked(`\`${wanted[2]}\``)} demands it.` : "" };
    return { head: `<span class="goal">${plain(goal(d))}</span> is not proved`, more: wraps && `${wraps}.` };
  }
  const told = notes.map((n) => /^first consumed here: (\d+):/.exec(n)?.[1]).find(Boolean);
  const hint = notes.map((n) => /^(?:hint: )?((?:free|add|borrow|pass|write|test|return)\b.*)$/.exec(n)?.[1]).find(Boolean);
  return { head: first(ticked(d.message)), more: `${told ? `It is consumed in line ${plain(told)}. ` : ""}${hint ? `${first(ticked(hint))}.` : ""}` };
}

/** The same as one piece, to stand under the line. */
export function note(d) {
  const { head, values, more } = parts(d);
  return `<b>${head}</b>${values ? `<span class="values">${values.slice(0, 8).map((v) => `<span>${plain(v.name)} = ${plain(v.value)}</span>`).join("")}</span>` : ""}<span class="more">${more ? `${more} ` : ""}${code(d)}</span>`;
}

/** Where a diagnostic is shown. For an argument that was left out it has no width: then what is in the brackets of the call. */
export function place(text, d) {
  let { from, to } = d;
  if (to === from && text[from] === ")") {
    let at = from - 1;
    for (let deep = 0; at >= 0; at--) if (text[at] === ")") deep++; else if (text[at] === "(" && deep-- === 0) break;
    if (at >= 0 && at + 1 < from) from = at + 1;
  }
  const end = text.slice(from, to).indexOf("\n"); // of several lines the first
  return { from, to: end > 0 ? from + end : to };
}

/** Shows a result in an editor: marks and notes for what is wrong in `file`. */
export function tell(editor, r, file = "main.vow", most = 20) {
  const here = r.diagnostics.filter((d) => d.file === file).slice(0, most), at = here.map((d) => place(editor.text, d));
  editor.show(at.map((p) => ({ ...p, kind: "bad" })), here.map((d, i) => ({ at: at[i].from, html: note(d) })));
}

// The code of an error leads to where the documentation explains it, on whatever page that is.
addEventListener("click", async (e) => {
  const a = e.target.closest?.("a[data-code]");
  if (!a || e.ctrlKey || e.metaKey || e.shiftKey) return;
  e.preventDefault();
  const docs = new URL("../docs/", import.meta.url);
  const index = await fetch(new URL("index.json", docs)).then((r) => r.json()).catch(() => []);
  const found = index.find((x) => x.name === a.dataset.code) ?? index.find((x) => x.name.includes(a.dataset.code));
  location.href = found ? new URL(found.url, docs) : a.href;
});

// The colours that the compiler gives, in the kinds of css/vow.css.
const KIND = { comment: "c", string: "s", keyword: "k", type: "t", enumMember: "t", number: "n", function: "p" };
// It has none for what nothing declares, `i64` and such: they look as in site/press/paint.vow.
const BUILT_IN = /(?<![\w.])(?:((?:Unit|Bool)\.(?:unit|true|false)|i64|f64|Unit|Bool|Eq)(?![\w.])|(?:i64|f64)\.(\w+))/g;
export async function paint(vow, text) {
  const known = await vow.paint(text);
  const more = [];
  let i = 0;
  for (const m of text.matchAll(BUILT_IN)) {
    const to = m.index + m[0].length, from = to - (m[1] ?? m[2]).length;
    while (known[i]?.to <= from) i++;
    if (!(known[i]?.from < to)) more.push({ from, to, kind: m[1] ? "t" : "p" });
  }
  return [...known.filter((t) => KIND[t.kind]).map((t) => ({ ...t, kind: KIND[t.kind] })), ...more].sort((a, b) => a.from - b.from);
}

// ----- Threads -----

/**
 * Threads share memory, and the browser allows that only on pages that came with two headers, which this host may not send. A service
 * worker adds them (shared-memory.js), and then the page has to be loaded once more; `again` is kept until then. False when that is not possible.
 */
export async function shareMemory(again) {
  if (crossOriginIsolated || !navigator.serviceWorker || sessionStorage.shared) return false;
  try {
    const root = new URL("../", import.meta.url), r = await navigator.serviceWorker.register(new URL("shared-memory.js", root), { scope: root });
    // Another tab may have it already, or be installing it.
    if (!r.active) await Promise.race([navigator.serviceWorker.ready, new Promise((_, fail) => setTimeout(() => fail(new Error("the service worker does not start")), 10000))]);
  } catch (e) { console.warn(e); return false; }
  sessionStorage.shared = "yes";
  sessionStorage.again = again;
  location.reload();
  return true;
}
/** What was to be done after the page was loaded again, once. */
export function again() { const a = sessionStorage.again; sessionStorage.removeItem("again"); return a; }
