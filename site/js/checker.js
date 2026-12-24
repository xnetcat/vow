// The compiler in the page: loaded when it is first needed, and asked for the newest text only. SPDX-License-Identifier: 0BSD

let loading;
export const compiler = () => (loading ??= import("../play/play.js").then(async (m) => { await m.ready?.(); return m; }));

const code = (s) => `<code>${String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;")}</code>`;
const list = (all) => (all.length < 3 ? all.join(" and ") : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);

// What the checker found, as a sentence or two: `head` and `say` are HTML.
export function explain(result) {
  if (result.ok) {
    const n = result.proved?.length ?? 0;
    return { head: "Every proof holds.", say: n ? `${n} ${n === 1 ? "fact" : "facts"} proved in ${Math.max(1, Math.round(result.ms))} ms, and nothing is left to test when it runs.` : "Nothing is left to test when it runs." };
  }
  const d = result.diagnostics[0];
  const more = result.diagnostics.length > 1 ? ` And ${result.diagnostics.length - 1} more.` : "";
  const message = d.message.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/`([^`]+)`/g, "<code>$1</code>");
  if (d.code === "E2035" && d.goal) {
    const goal = /^Eq\(Bool, (.*), true\)$/.exec(d.goal)?.[1] ?? d.goal;
    if (d.counterexample?.length) {
      const when = list(d.counterexample.slice(0, 4).map((v) => `<span class="v">${v.name} = ${v.value}</span>`));
      return { head: `It breaks when ${when}.`, say: `${code(goal)} has to hold here, and what is known allows these numbers.${more}` };
    }
    if (goal === "false") return { head: "This can never hold.", say: `The numbers are fixed, and they do not fit what is demanded here.${more}` };
    return { head: "This is not proved.", say: `${code(goal)} has to hold here, and nothing that is known gives it.${more}` };
  }
  const hint = d.notes?.find((n) => n.startsWith("hint: "))?.slice(6).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/`([^`]+)`/g, "<code>$1</code>");
  return { head: `${message[0].toUpperCase()}${message.slice(1)}.`, say: `${hint ? `${hint[0].toUpperCase()}${hint.slice(1)}.` : ""} <a href="docs/errors.html#${d.code}">${d.code}</a>${more}` };
}

export const bytes = (hex) => Uint8Array.from(hex.match(/../g) ?? [], (h) => parseInt(h, 16));
