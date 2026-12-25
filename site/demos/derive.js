// What `derive` writes for a type, from `vow expand`. SPDX-License-Identifier: 0BSD
import { load, paint } from "../js/checker.js";
import { painted } from "../js/editor.js";
import { $, $$, source } from "../js/demo.js";

const ALL = ["show", "eq", "json", "free", "clone"];

export default async function (root) {
  const tabs = $(".tabs", root), pre = $(".code pre", root), hint = $(".hint", root), on = new Set(["show", "free"]);
  tabs.innerHTML = ALL.map((n) => `<button type="button" class="code-like" aria-pressed="${on.has(n)}">${n}</button>`).join("");
  const say = (s) => { hint.textContent = s; }, note = await source("note");
  let latest = 0;
  async function look() {
    const mine = ++latest, vow = await load(say), names = ALL.filter((n) => on.has(n));
    if (!vow) return;
    const head = "type Note : Own { note(title: Str, stars: i64) }", text = note.replace(/type Note .*/, names.length ? `${head} derive (${names.join(", ")})` : head), r = await vow.expand(text);
    if (mine !== latest || !r.text) return;
    const long = `${text.slice(text.indexOf("type Note")).trimEnd()}\n\n${names.length ? r.text.trimEnd() : ""}`.trimEnd(), lines = painted(long, await paint(vow, long));
    if (mine !== latest) return;
    pre.innerHTML = lines.join("\n");
    pre.parentNode.scrollTop = 0;
    say(names.length ? `derive (${names.join(", ")}) stands for ${lines.length - 2} lines.` : "Nothing is derived.");
  }
  for (const b of $$("button", tabs)) b.onclick = () => { const n = b.textContent; on.has(n) ? on.delete(n) : on.add(n); b.setAttribute("aria-pressed", String(on.has(n))); look(); };
  look();
}
