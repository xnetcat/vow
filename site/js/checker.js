// The compiler in the page: loaded when it is first needed. SPDX-License-Identifier: 0BSD

import { plain, ticked } from "./text.js";

let loading;
export const compiler = () => (loading ??= import("../compiler/play.js").then(async (m) => {
  const vow = m.startPlay();
  await vow.ready;
  return vow;
}));

const code = (s) => `<code>${plain(s)}</code>`;
const list = (all) => (all.length < 3 ? all.join(" and ") : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);

// What the checker found, as a sentence or two: `head` and `say` are HTML.
export function explain(result) {
  if (result.ok) {
    const n = result.proved?.length ?? 0;
    const time = `${Math.max(1, Math.round(result.ms))} ms`;
    const what = n ? `${n} ${n === 1 ? "fact" : "facts"} proved in ${time}` : `Checked twice, by two checkers, in ${time}`;
    return { head: "Every proof holds.", say: `${what}. Nothing is left to test when it runs.` };
  }
  const d = result.diagnostics[0];
  const more = result.diagnostics.length > 1 ? ` And ${result.diagnostics.length - 1} more.` : "";
  const wanted = /could not prove `([^`]+)`, argument \d+ of `([^`]+)`, which was left out/.exec(d.message);
  const who = wanted ? `${code(wanted[2])} demands it` : "it has to hold here";
  const message = ticked(d.message);
  if (d.code === "E2035" && d.goal) {
    const goal = /^Eq\(Bool, (.*), true\)$/.exec(d.goal)?.[1] ?? d.goal;
    if (d.counterexample?.length) {
      const when = list(d.counterexample.slice(0, 4).map((v) => `<span class="v">${plain(v.name)} = ${plain(v.value)}</span>`));
      return { head: `It breaks when ${when}.`, say: `${code(goal)}: ${who}, and what is known allows these numbers.${more}` };
    }
    if (goal === "false") return { head: "This can never hold.", say: `The numbers are fixed, and they do not fit ${wanted ? `what ${code(wanted[2])} demands: its ${code(wanted[1])}` : "what is demanded here"}.${more}` };
    return { head: "This is not proved.", say: `${code(goal)}: ${who}, and nothing that is known gives it.${more}` };
  }
  const hint = d.notes?.filter((n) => n.startsWith("hint: ")).map((n) => ticked(n.slice(6)))[0];
  return { head: `${message[0].toUpperCase()}${message.slice(1)}.`, say: `${hint ? `${hint[0].toUpperCase()}${hint.slice(1)}.` : ""} <a href="docs/errors.html#${plain(d.code)}">${plain(d.code)}</a>${more}` };
}

// Where a diagnostic is shown. One for an argument that was left out has no width: it stands at the `)` of the call,
// and the name of the function is the better place.
export function place(text, d) {
  if (d.to > d.from || text[d.from] !== ")") return d;
  let at = d.from - 1;
  for (let deep = 0; at >= 0; at--) {
    if (text[at] === ")") deep++;
    else if (text[at] === "(" && deep-- === 0) break;
  }
  const name = /[\w.]+$/.exec(text.slice(0, Math.max(at, 0)))?.[0];
  return name ? { from: at - name.length, to: at } : d;
}

// The places where something was proved.
export const held = (result) => (result.proved ?? []).filter((p) => p.file === "main.vow").map((p) => ({ from: p.from, to: p.to, kind: "held" }));

// What the seal is drawn from: the hash of the program, or 32 bytes of the text where it does not parse.
export function print(hash, text) {
  if (hash) return Uint8Array.from(hash.match(/../g), (h) => parseInt(h, 16));
  const s = text.replace(/\/\/.*/g, "").replace(/\s+/g, " ");
  return Uint8Array.from({ length: 32 }, (_, i) => {
    let h = 0x811c9dc5 ^ (i * 0x9e3779b1);
    for (let k = 0; k < s.length; k++) h = Math.imul(h ^ s.charCodeAt(k), 0x01000193);
    h ^= h >>> 15;
    h = Math.imul(h, 0x2c1b3c6d);
    return (h ^ (h >>> 12)) & 255;
  });
}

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
