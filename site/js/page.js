// The page that runs in the start page: a program, and what it draws. SPDX-License-Identifier: 0BSD
import { compiler, explain, paint, place } from "./checker.js";
import { Editor } from "./editor.js";
import { plain } from "./text.js";

const CHECKED = /if taken < 12 \{ (.*?) \} else \{ .*? \}(?=,\n)/;

export async function page(host) {
  const $ = (s) => host.querySelector(s);
  const hall = $(".hall"), says = $(".says"), take = $(".pick button");
  const say = (head, text) => { says.innerHTML = `<h3>${head}</h3><p>${text}</p>`; };
  const start = await (await fetch(new URL("../programs/seats.vow", import.meta.url))).text();
  const without = start.replace(CHECKED, "$1");
  let latest = 0, shown, later;

  async function build() {
    const mine = ++latest, text = editor.text;
    take.setAttribute("aria-pressed", String(text === without));
    const vow = await compiler();
    const colours = await paint(vow, text);
    if (mine !== latest) return;
    editor.tokens(text, colours);
    // Each page gets an element of its own, so that the old one stays until the new one is there.
    const next = document.createElement("div");
    next.className = "shown";
    const made = await vow.runPage(text, next, { failed: (e) => say("It stopped.", plain(e.message)) });
    if (mine !== latest) return made.stop();
    editor.mark(made.diagnostics.filter((d) => d.file === "main.vow").map((d) => ({ ...place(text, d), kind: "bad" })));
    if (made.ok) {
      shown?.stop();
      shown = made;
      hall.replaceChildren(next);
      delete hall.dataset.old;
      say("Proved and running.", `${(made.size / 1024).toFixed(0)} kB of WebAssembly, compiled in ${Math.round(made.ms)} ms. Book until the hall is full, and once more.`);
    } else {
      hall.dataset.old = "";
      const { head, say: why } = explain(made);
      say(head, `${why} The page above is the last one that was proved.`);
    }
  }

  const editor = new Editor($(".editor"), { change: () => { clearTimeout(later); later = setTimeout(build, 250); } });
  editor.text = start;
  take.onclick = () => { editor.text = editor.text === without ? start : without; build(); };
  const near = new IntersectionObserver((all) => {
    if (!all.some((x) => x.isIntersecting)) return;
    near.disconnect();
    build().catch((e) => { console.warn(e); say("The compiler did not load.", "Your browser could not start it, so there is no page to show here."); });
  }, { rootMargin: "600px" });
  near.observe(host);
}
