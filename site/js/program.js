// A program in the documentation: changed, checked and run where it stands. SPDX-License-Identifier: 0BSD
import { inTurn, load, note, paint, tell } from "./checker.js";
import { Editor, colours } from "./editor.js";
import { plain } from "./text.js";

const $ = (s, el) => el.querySelector(s);

export function wake(p) {
  const pre = $("pre", p), acts = $(".acts", p), says = $("p", acts), use = p.dataset.use;
  const go = document.createElement("button");
  go.type = "button";
  go.className = "go";
  go.textContent = use === "run" || use === "page" ? "Run" : "Check";
  if (use === "native") says.innerHTML = "<code>vow run</code> starts it: it needs more than a page may do.";
  acts.append(go);
  let editor, page, latest = 0;
  const say = (html) => { says.innerHTML = html; };

  // Over the text there is a text field from the moment on when somebody is about to use it.
  function edit() {
    if (editor) return editor;
    const text = pre.textContent.trimEnd(), tokens = colours(pre), host = document.createElement("div");
    pre.replaceWith(host);
    editor = new Editor(host, { text, tokens, change: () => check() });
    return editor;
  }
  pre.tabIndex = 0;
  pre.addEventListener("pointerenter", edit, { once: true });
  pre.addEventListener("focus", () => edit().field.focus(), { once: true });

  function answer(head) {
    let box = $(".answer", p);
    if (!box) { box = document.createElement("div"); box.className = "answer"; acts.before(box); }
    page?.stop();
    page = undefined;
    box.innerHTML = `${head ? `<p>${head}</p>` : ""}<pre></pre>`;
    return $("pre", box);
  }
  async function check() {
    const mine = ++latest, text = edit().text, vow = await load(say);
    if (!vow || mine !== latest) return;
    const [r, painted] = await Promise.all([inTurn(vow, text, () => mine === latest), paint(vow, text)]);
    if (mine !== latest || !r) return;
    editor.tokens(text, painted);
    tell(editor, r);
    p.dataset.state = r.ok ? "kept" : "broken";
    const n = r.proved?.length ?? 0, elsewhere = r.diagnostics.filter((d) => d.file !== "main.vow");
    say(r.ok ? `Compiles${n ? `, ${n} ${n === 1 ? "proof" : "proofs"} found` : ""}` : `${r.diagnostics.length} ${r.diagnostics.length === 1 ? "error" : "errors"}`);
    if (elsewhere.length) answer("").innerHTML = elsewhere.map(note).join("\n"); else if (!r.ok || use === "check") $(".answer", p)?.remove();
    return r;
  }

  go.onclick = async () => {
    go.disabled = true;
    try {
      const r = await check();
      if (r?.ok && use === "run") await run(await load(say));
      if (r?.ok && use === "page") await draw(await load(say));
    } finally { go.disabled = false; }
  };
  async function run(vow) {
    const out = answer("Prints");
    const r = await vow.run(editor.text, {
      onOutput(text, stream) {
        const part = stream === 1 ? document.createTextNode(text) : document.createElement("span");
        if (stream !== 1) { part.className = "errors"; part.textContent = text; }
        out.append(part);
      },
    });
    const why = { time: "Stopped after 10 seconds.", output: "Stopped: that is a lot of output.", stopped: "Stopped." }[r.stopped];
    say(why ?? (/share memory/.test(r.errors) ? "It has threads: open it in the playground." : r.code ? `Ended with status ${plain(r.code)}` : `Ran for ${Math.max(1, Math.round(r.ran))} ms`));
    if (!out.textContent) answer("Prints nothing").remove();
  }
  async function draw(vow) {
    const view = document.createElement("div");
    view.className = "view";
    answer("The page").replaceWith(view);
    page = await vow.runPage(editor.text, view, { failed: (e) => say(`It stopped: ${plain(e.message)}`) });
  }
}
