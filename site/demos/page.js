// A page written in Vow, compiled again whenever its program is changed. SPDX-License-Identifier: 0BSD
import { load, paint, tell } from "../js/checker.js";
import { $, choice, edit, soon } from "../js/demo.js";

const CHECKED = /if taken < 12 \{ (.*?) \} else \{ .*? \}(?=\)\),\n)/;

export default function (root) {
  const hall = $(".shown", root), says = $(".says", root), tabs = $(".tabs", root), [has, not] = tabs.children;
  let latest = 0, again = false, shown, made = hall.appendChild(document.createElement("div"));
  const say = (s) => { says.textContent = s; };
  const editor = edit($(".editor", root), () => { press(editor.text === start ? has : editor.text === without ? not : null); later(); });
  const start = editor.text, without = start.replace(CHECKED, "$1");
  async function build() {
    const mine = ++latest, text = editor.text, vow = await load(say);
    if (!vow) return;
    const colours = await paint(vow, text);
    if (mine !== latest) return;
    editor.tokens(text, colours);
    // Each page gets an element of its own, so that the old one stays until the new one is there.
    const next = document.createElement("div"), page = await vow.runPage(text, next, { failed: (e) => say(`It stopped: ${e.message}`) });
    if (mine !== latest) return page.stop();
    tell(editor, page);
    hall.classList.toggle("old", !page.ok);
    if (!page.ok) {
      say("Not compiled. This is still the last page that was.");
      const note = $(".note", editor.host);
      if (note) editor.host.scrollTo({ top: note.offsetTop - 140, behavior: "instant" });
      return;
    }
    shown?.stop();
    shown = page;
    made.replaceWith(next);
    made = next;
    say(`${(page.size / 1024).toFixed(0)} kB of WebAssembly, ${again ? `compiled in ${Math.round(page.ms)} ms` : "compiled by your browser"}.`);
    again = true;
  }
  const later = soon(build, 250);
  const press = choice(tabs, (b) => { editor.text = b === has ? start : without; build(); });
  build();
}
