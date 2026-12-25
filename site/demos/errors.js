// Mistakes with the numbers that show them, each with a repair and with what the same kind of mistake does in other languages. SPDX-License-Identifier: 0BSD
import { load, tell } from "../js/checker.js";
import { plain } from "../js/text.js";
import { $, check, choice, edit, soon, source } from "../js/demo.js";

const REPAIR = {
  window: ["from + len <= n", "len <= n - from"],
  divide: ["{ i64.div(sum, count) }", "{\n  if count == 0 { 0 } else { i64.div(sum, count) }\n}"],
  freed: ["  Str.drop(s);\n  print_line(s);", "  print_line(s);\n  Str.drop(s);"],
  leak: ["  a[0]\n", "  let x = a[0];\n  Array.drop(a);\n  x\n"],
  shared: ["  par let b = add(a, 1), c = add(a, 2);\n  Array.drop(b);\n", "  let b = add(a, 1);\n  let c = add(b, 2);\n"],
  shape: ["    square(a) => a * a,\n", "    square(a) => a * a,\n    triangle(a, h) => i64.div(a * h, 2),\n"],
};
const LANGUAGES = ["C", "Rust", "C#", "JavaScript"];
// What bench/safety saw, in a few words.
const words = ({ outcome, evidence }) => {
  const printed = /stdout: (.+)$/.exec(evidence)?.[1];
  if (outcome === "compile error") return "Does not compile";
  if (outcome === "stopped at run time") return "Stops while it runs";
  if (outcome === "silently wrong") return printed ? `Runs, and prints ${printed}` : "Runs, and is wrong";
  if (outcome === "undetected") return /peak memory (\d+ MiB)/.test(evidence) ? `Runs, and takes ${/peak memory (\d+ MiB)/.exec(evidence)[1]}` : "Nothing is noticed";
  return "Cannot be written";
};

export default async function (root) {
  const say = $(".verdict", root), others = $(".others", root), repair = $(".do", root);
  let name = "window", start = $("pre", root).textContent.trimEnd();
  const editor = edit($(".editor", root), () => look());
  const mistakes = await fetch(new URL("../data/mistakes.json", import.meta.url)).then((r) => r.json());
  const elsewhere = (id) => {
    const all = mistakes.find((m) => m.id === id).cells;
    others.innerHTML = LANGUAGES.map((l) => `<div><dt>${l}</dt><dd>${plain(words(all[l]))}</dd></div>`).join("");
  };
  const fixed = () => start.replace(...REPAIR[name]);
  let begun = false, coming = false;
  const look = soon(async () => {
    repair.disabled = coming || editor.text === fixed();
    const vow = await load((s) => { if (begun) say.textContent = s; });
    begun = true;
    const r = vow && (await check(editor, vow));
    if (!r) return;
    tell(editor, r);
    const n = r.proved?.length ?? 0, ms = Math.max(1, Math.round(r.ms));
    say.textContent = r.ok ? `Compiled${n ? `, with ${n} ${n === 1 ? "proof" : "proofs"} found` : ""}` : "Not compiled";
    say.className = r.ok ? "verdict" : "verdict wrong";
    say.title = `Checked in ${ms} ms`;
  }, 60);
  choice($(".tabs", root), async (b) => {
    name = b.dataset.file;
    // Until its text is there, a repair would be of the one before, and be written over.
    coming = repair.disabled = true;
    elsewhere(b.dataset.id);
    const text = (await source(name)).trimEnd();
    if (name !== b.dataset.file) return;
    editor.text = start = text;
    coming = false;
    look();
  });
  repair.onclick = () => { editor.text = fixed(); look(); };
  elsewhere("overflow_index");
  // What the compiler says about it, until it is there to say it itself
  const at = editor.text.indexOf("from + i]");
  tell(editor, { diagnostics: [{ code: "E2035", file: "main.vow", from: at, to: at + 8, message: "", goal: "0 <= from + i", counterexample: [["from", "3"], ["i", "9223372036854775805"], ["len", "9223372036854775807"], ["n", "4"]].map(([name, value]) => ({ name, value })), notes: ["`from + i` does not fit into an `i64` then: it wraps around to -9223372036854775808"] }] });
  look();
}
