// A loop over an array as a rope through hoops: one hoop for each place, and the rope goes where the index goes. SPDX-License-Identifier: 0BSD
import { Chain, calm, colour, even, play, rope, smooth, tape } from "../js/rope.js";
import { compiler, load, tell } from "../js/checker.js";
import { plain, ticked } from "../js/text.js";
import { $, check, choice, css, edit, mono, soon, stage } from "../js/demo.js";

export default function (root) {
  const side = $(".side", root), pull = $(".do", root), [less, more] = root.querySelectorAll(".count button"), out = $("output", root), slot = {};
  let op = "<=", n = 8, hoops, chain, gone = false;

  // ----- The picture -----
  function lay(w, h) {
    const small = w < 700, left = Math.max(small ? 20 : Math.min(72, w * 0.05), (w - 1376) / 2), W = small ? 13 : 30, dx = Math.min(small ? 38 : 122, (w - 2 * left - (small ? 40 : 170)) / Math.max(n, 1));
    const ry = small ? 28 : 58, bar = h - (small ? 40 : 52), y = bar - ry - (small ? 42 : 44);
    return { W, dx, ry, rx: small ? 9 : 22, y, bar, x: (i) => left + (small ? 14 : 44) + i * dx, small, w };
  }
  function thread() {
    const { W, dx, ry, x, y, bar, small } = hoops, over = op === "<=", gap = W * 0.55, end = over ? x(n) + dx * 0.35 : x(n - 1) + dx * 0.8;
    // Lying in waves through the hoops, and what is too long for them hanging down to the ground and along it.
    const wave = Array.from({ length: Math.ceil((end + W * 3) / 4) + 1 }, (_, i) => { const at = Math.min(end, -W * 3 + i * 4); return [at, y + Math.sin((at / dx) * Math.PI) * Math.min(ry * 0.4, dx * 0.12)]; });
    const floor = bar - W / 2, line = even(over ? [...wave, [end + W, y + W * 0.6], [end + W * 1.4, y + W * 2], [end + W * 1.4, floor - W], [end + W * 2.2, floor], [end + W * (small ? 5 : 6), floor]] : wave, gap);
    chain = new Chain(line, { fall: W / 60, slow: 0.97, stiff: W * 1.1 });
    chain.gap.fill(gap);
    chain.ground = floor;
    chain.fixed.set(0, [-W * 3, y + ry * 0.4]);
    if (!over) chain.fixed.set(line.length - 1, [end, y]);
    // A hoop keeps the rope inside of it, as long as the rope goes through.
    const room = ry - W * 0.72;
    chain.rings = Array.from({ length: n }, (_, i) => ({ x: x(i), top: y - room, low: y + room }));
    const step = chain.step.bind(chain);
    chain.step = () => {
      const moved = step(), p = chain.p;
      for (const r of chain.rings) for (let i = 0; i + 1 < p.length; i++) if ((p[i][0] - r.x) * (p[i + 1][0] - r.x) <= 0) {
        const f = (r.x - p[i][0]) / (p[i + 1][0] - p[i][0] || 1), at = p[i][1] + (p[i + 1][1] - p[i][1]) * f, by = at > r.low ? r.low - at : at < r.top ? r.top - at : 0;
        // It rubs where it lies on the hoop.
        if (by) for (const k of [i, i + 1]) { p[k][1] += by; chain.old[k][0] += (p[k][0] - chain.old[k][0]) * 0.5; }
      }
      return moved;
    };
    gone = false;
    pull.textContent = "Pull the rope";
  }
  const settle = (most = 900) => { for (let i = 0, still = 0; i < most && still < 10; i++) still = chain.step() < 0.03 ? still + 1 : 0; };

  function draw({ g, w, h }) {
    const next = lay(w, h);
    if (!chain || !hoops || next.w !== hoops.w) { hoops = next; thread(); settle(); }
    const { W, dx, rx, ry, x, y, bar, small } = hoops, ink = css("--metal"), bad = css("--red"), thick = small ? 4.5 : 10, over = op === "<=";
    const hoop = (at, front, c = ink, dash) => { g.save(); g.strokeStyle = c; g.lineWidth = dash ? (small ? 2 : 3) : thick; if (dash) g.setLineDash(dash); g.beginPath(); g.ellipse(at, y, rx, ry, 0, front ? Math.PI / 2 : -Math.PI / 2, front ? Math.PI * 1.5 : Math.PI / 2); g.stroke(); g.restore(); };
    g.fillStyle = ink;
    if (n) g.fillRect(x(0) - dx * 0.4, bar, dx * (n - 0.2), small ? 5 : 9);
    for (let i = 0; i < n; i++) { g.fillRect(x(i) - thick / 2, y + ry, thick, bar - y - ry); hoop(x(i), false); }
    if (!over) { const at = x(n - 1) + dx * 0.8; g.fillRect(at - thick / 2, y - (small ? 10 : 20), thick, h - y); }
    const path = smooth(chain.p, 3);
    rope(g, path, { width: W, ink: colour("blue"), from: gone ? 0 : 0 });
    tape(g, path, W, css("--orange"));
    for (let i = 0; i < n; i++) hoop(x(i), true);
    if (!over) { g.beginPath(); g.arc(x(n - 1) + dx * 0.8, y, small ? 6 : 13, 0, 7); g.fillStyle = ink; g.fill(); }
    g.fillStyle = css("--ink"); g.textAlign = "center"; g.font = mono(small ? 13 : 18, 700);
    for (let i = 0; i < n; i++) g.fillText(dx < 64 ? i : `a[${i}]`, x(i), bar + (small ? 24 : 36));
    if (over) {
      for (const front of [0, 1]) hoop(x(n), front, bad, small ? [4, 4] : [7, 6]);
      g.fillStyle = bad; g.font = mono(small ? 13 : 17, 700);
      const s = `a[${n}] is not there`, half = g.measureText(s).width / 2;
      g.fillText(s, Math.min(x(n), w - half - 8), y - ry - (small ? 12 : 18));
    }
  }
  const redraw = stage($("canvas", root), draw);
  const rest = () => { hoops = null; cancelAnimationFrame(slot.running); redraw(); };

  pull.onclick = () => {
    if (gone) return rest();
    const from = chain.fixed.get(0)[0], over = op === "<=", long = chain.gap.length * chain.gap[0];
    // Tied behind the last hoop it can only be pulled tight. Without the last hoop nothing holds it.
    const last = chain.p.length - 1, slack = over ? long + hoops.x(n) : long - Math.hypot(chain.p[last][0] - from, 0) - 2, time = over ? 1.5 : 0.45;
    pull.disabled = true;
    const frame = (t) => { const f = Math.min(1, t / time); chain.fixed.set(0, [from - slack * f * f * (3 - 2 * f), hoops.y + hoops.ry * 0.4 * (1 - f)]); };
    const done = () => { gone = true; pull.disabled = false; pull.textContent = "Thread it again"; };
    if (calm()) { for (let i = 0; i < time * 60; i++) { frame(i / 60); chain.step(); } frame(9); settle(300); done(); return redraw(); }
    let quiet = 0;
    play(slot, (t) => {
      frame(t);
      quiet = chain.step() < 0.04 ? quiet + 1 : 0;
      redraw();
      if (t < time || (quiet < 6 && t < time + 2)) return true;
      done();
      return false;
    });
  };

  // ----- The program -----
  const editor = edit($(".editor", root), () => { const o = /\bif i (<=|<) n\b/.exec(editor.text), k = /Array\.new\((\d{1,2}),/.exec(editor.text); if (o) op = o[1]; if (k && +k[1] >= 1 && +k[1] <= 12) n = +k[1]; seen(); look(); });
  const press = choice($(".tabs", root), (b) => write(b.dataset.op, n));
  function seen() { out.textContent = n; less.disabled = n <= 1; more.disabled = n >= 12; press($(`[data-op="${op}"]`, root)); rest(); }
  function write(o, k) {
    op = o; n = k;
    editor.text = editor.text.replace(/\bif i (<=|<) n\b/, `if i ${op} n`).replace(/Array\.new\(\d+,/, `Array.new(${n},`);
    seen(); look();
  }
  less.onclick = () => write(op, n - 1);
  more.onclick = () => write(op, n + 1);
  const say = (head, text, known = [], bad) => {
    side.innerHTML = `<h3${bad ? ' class="wrong"' : ""}>${ticked(head)}</h3><p>${ticked(text)}</p>${known.length ? `<ul class="known">${known.map((k) => `<li class="${k.bad ? "wrong" : ""}"><code>${plain(k.text)}</code> ${k.why}</li>`).join("")}</ul>` : ""}`;
  };
  const look = soon(async () => {
    const vow = await load((s) => say("One moment", s));
    if (!vow) return;
    const r = await check(editor, vow);
    if (!r) return;
    tell(editor, r);
    const d = r.diagnostics[0];
    if (!r.ok) return say(d.goal ? "The index has no proof" : "Not compiled", op === "<=" ? `With \`n = ${n}\` the loop asks for \`a[${n}]\`, and the last one is \`a[${n - 1}]\`.` : "", d.goal ? [...d.facts.map((f) => ({ text: f.text, why: "is known" })), { text: d.goal, why: "does not follow", bad: true }] : [], true);
    const text = editor.text, ran = await vow.run(text, { seconds: 4 });
    if (text !== editor.text) return;
    const proofs = [...new Set((r.proved ?? []).filter((p) => p.kind !== "value" && /[a-z]/i.test(p.goal)).map((p) => p.goal))].slice(0, 4);
    say(ran.code === 0 ? `Prints ${ran.output.trim().slice(0, 60)}` : "Compiled", `Checked in ${Math.max(1, Math.round(r.ms))} ms, ${ran.size?.toLocaleString("en")} bytes as WebAssembly.`, proofs.map((text) => ({ text, why: "is proved" })));
  }, 60);
  // What the compiler says about it, until it is there to say it itself
  const at = editor.text.indexOf("a[i]") + 2;
  tell(editor, { diagnostics: [{ code: "E2035", file: "main.vow", from: at, to: at + 1, message: "", goal: "i < n", counterexample: [{ name: "i", value: "0" }, { name: "n", value: "0" }] }] });
  say("The index has no proof", "With `n = 8` the loop asks for `a[8]`, and the last one is `a[7]`.", [{ text: "0 <= i", why: "is known" }, { text: "i <= n", why: "is known" }, { text: "0 <= n", why: "is known" }, { text: "i < n", why: "does not follow", bad: true }], true);
  compiler().then(look, look);
}
