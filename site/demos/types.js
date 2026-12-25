// A type with a condition as a rope between two posts: the ring stays on it only from 1 to 12. SPDX-License-Identifier: 0BSD
import { calm, colour, bend, play, rope } from "../js/rope.js";
import { load, tell } from "../js/checker.js";
import { plain } from "../js/text.js";
import { $, check, css, edit, mono, soon, stage } from "../js/demo.js";

export default function (root) {
  const range = $("input", root), out = $(".out > div", root), slot = {};
  let month = 7, shown = 7, fall = 0; // where the ring is drawn, and how far it has fallen
  const editor = edit($(".editor", root), () => { const m = /Month\.month\((-?\d{1,3})\)/.exec(editor.text); if (m) { month = Math.max(0, Math.min(14, +m[1])); range.value = month; go(); } look(); });

  const redraw = stage($("canvas", root), ({ g, w, h }) => {
    const small = w < 420, W = small ? 13 : 17, left = 20, dx = (w - 2 * left) / 14, x = (i) => left + i * dx, top = 52, base = h - 44, ink = css("--metal"), on = shown > 0.55 && shown < 12.45;
    // The rope is a little longer than the way. Where the ring hangs it is the longest, as on an ellipse.
    const a = x(1), b = x(12), long = (b - a) * 1.09, half = long / 2, mid = (a + b) / 2, at = Math.max(a + 8, Math.min(b - 8, x(shown)));
    const deep = Math.sqrt(half * half - (b - a) ** 2 / 4) * Math.sqrt(Math.max(0, 1 - ((at - mid) / half) ** 2));
    const y = on ? top + deep : top + 24 + (base - top - 50) * fall, ring = small ? 17 : 21;
    g.fillStyle = ink;
    for (const p of [1, 12]) { g.fillRect(x(p) - 4, top - 8, 8, base - top + 8); }
    g.fillRect(x(0) - 10, base, x(14) - x(0) + 20, 5);
    const line = on ? [[a, top], [at, top + deep, 34], [b, top]] : [[a, top], [mid, top + Math.sqrt(half * half - (b - a) ** 2 / 4) * 0.8, 400], [b, top]];
    const hoop = (front) => { g.beginPath(); g.ellipse(x(shown), y + (on ? 7 : 0), ring * 0.62, ring, 0, front ? Math.PI / 2 : -Math.PI / 2, front ? Math.PI * 1.5 : Math.PI / 2); g.lineWidth = small ? 5 : 6; g.strokeStyle = on ? css("--ink") : css("--red"); g.stroke(); };
    hoop(false);
    rope(g, bend(line, 2), { width: W, ink: colour("blue") });
    // The knots at both ends
    for (const p of [1, 12]) rope(g, bend([[x(p), top - W * 0.95], [x(p), top + W * 0.95]], 2), { width: W * 1.15, ink: colour("orange") });
    hoop(true);
    g.textAlign = "center"; g.font = mono(small ? 12 : 15, 600);
    for (let i = 0; i <= 14; i++) { g.fillStyle = i === month ? css(i < 1 || i > 12 ? "--red" : "--ink") : css("--soft"); g.font = mono(small ? 12 : 15, i === month ? 700 : 500); g.fillText(i, x(i), base + 26); }
  });
  function go() {
    const from = shown, off = month < 1 || month > 12;
    if (calm()) { shown = month; fall = off ? 1 : 0; return redraw(); }
    if (!off) fall = 0;
    play(slot, (t) => { const f = Math.min(1, t / 0.18); shown = from + (month - from) * f; if (off && f === 1) fall = Math.min(1, ((t - 0.18) / 0.32) ** 2); redraw(); return f < 1 || (off && fall < 1); });
  }
  const look = soon(async () => {
    const vow = await load((s) => (out.innerHTML = `<p>${plain(s)}</p>`));
    const r = vow && (await check(editor, vow));
    if (!r) return;
    const text = editor.text;
    tell(editor, r);
    if (!r.ok) return (out.innerHTML = '<p class="wrong">Not compiled, so there is nothing to run.</p>');
    const ran = await vow.run(text, { seconds: 4 });
    if (text === editor.text) out.innerHTML = `<p>Prints <b>${plain(ran.output.trim().slice(0, 40))}</b></p>`;
  }, 60);
  range.oninput = () => { month = +range.value; editor.text = editor.text.replace(/Month\.month\(-?\d+\)/, `Month.month(${month})`); go(); look(); };
}
