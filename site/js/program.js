// A program in the documentation: changed, checked and run where it stands. SPDX-License-Identifier: 0BSD
import { compiler, explain, paint, place } from "./checker.js";
import { Editor } from "./editor.js";

const $ = (s, el) => el.querySelector(s);
const plain = (s) => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;");

// The colours that a painted `pre` has, as the editor takes them.
function colours(pre) {
  let at = 0;
  return [...pre.childNodes].flatMap((n) => {
    const from = at;
    at += n.textContent.length;
    const kind = n.className?.slice(2);
    return kind ? [{ from, to: at, kind }] : [];
  });
}

export function wake(p) {
  const pre = $("pre", p), acts = $(".acts", p), says = $(".acts p", p);
  const go = document.createElement("button");
  go.type = "button";
  go.className = "go";
  go.textContent = p.dataset.use === "run" || p.dataset.use === "page" ? "Run" : "Check";
  if (p.dataset.use === "native") says.innerHTML = "It needs more than a page may do: start it with <code>vow run</code>.";
  acts.append(go);
  let editor, page, latest = 0;

  // Under the text there is a text field from the moment on when somebody is about to use it.
  function edit() {
    if (editor) return editor;
    const text = pre.textContent.trimEnd(), known = colours(pre);
    const host = document.createElement("div");
    host.className = "editor";
    pre.before(host);
    host.innerHTML = '<textarea spellcheck="false" autocapitalize="off" autocomplete="off" aria-label="Program"></textarea>';
    host.prepend(pre);
    pre.removeAttribute("tabindex");
    editor = new Editor(host, { change: () => check() });
    editor.tokens(text, known);
    editor.text = text;
    return editor;
  }
  pre.tabIndex = 0;
  pre.addEventListener("pointerenter", edit, { once: true });
  pre.addEventListener("focus", () => edit().field.focus(), { once: true });

  function answer(head) {
    let box = $(".answer", p);
    if (!box) { box = document.createElement("div"); box.className = "answer"; p.append(box); }
    page?.stop();
    page = undefined;
    box.innerHTML = `${head ? `<p>${head}</p>` : ""}<pre></pre>`;
    return $("pre", box);
  }
  // What the checker said: the mark in the text, the edge of the program, a sentence below it, and the whole message.
  function show(r) {
    p.dataset.state = r.ok ? "kept" : "broken";
    editor.mark(r.diagnostics.filter((d) => d.file === "main.vow").map((d) => ({ ...place(editor.text, d), kind: "bad" })));
    const { head, say } = explain(r);
    says.innerHTML = `<b>${head}</b> ${say.replaceAll('href="docs/', 'href="')}`;
    if (!r.ok) answer("").textContent = r.diagnostics.map((d) => d.text.trimEnd()).join("\n");
    else if (p.dataset.use === "check") $(".answer", p)?.remove();
  }
  async function check() {
    const mine = ++latest, text = edit().text;
    const vow = await load();
    if (!vow || mine !== latest) return;
    const [r, painted] = await Promise.all([vow.check(text, { proved: true }), paint(vow, text)]);
    if (mine !== latest || !r) return;
    editor.tokens(text, painted);
    show(r);
    return r;
  }
  async function load() {
    try {
      const slow = setTimeout(() => (says.textContent = "The compiler is loading."), 300);
      const vow = await compiler();
      clearTimeout(slow);
      return vow;
    } catch (e) {
      console.warn(e);
      says.textContent = "The compiler did not load. Load the page again, or run the program with vow run.";
    }
  }

  go.onclick = async () => {
    go.disabled = true;
    try {
      const r = await check();
      if (r?.ok && p.dataset.use === "run") await run(await compiler());
      if (r?.ok && p.dataset.use === "page") await draw(await compiler());
    } finally { go.disabled = false; }
  };
  async function run(vow) {
    const out = answer("Printed");
    const r = await vow.run(editor.text, {
      onOutput(text, stream) {
        const part = stream === 1 ? document.createTextNode(text) : document.createElement("span");
        if (stream !== 1) { part.className = "errors"; part.textContent = text; }
        out.append(part);
      },
    });
    const why = { time: "Stopped after 10 seconds.", output: "Stopped: that is a lot of output.", stopped: "Stopped." }[r.stopped];
    says.innerHTML = why ?? (r.code ? `Ended with status <b>${plain(r.code)}</b>.` : `Every proof holds. It ran for ${Math.max(1, Math.round(r.ran))} ms.`);
    if (!out.textContent) answer("Printed nothing").remove();
  }
  async function draw(vow) {
    const view = document.createElement("div");
    view.className = "view";
    answer("The page").replaceWith(view);
    page = await vow.runPage(editor.text, view, { failed: (e) => (says.textContent = `It stopped: ${e.message}`) });
  }
}
