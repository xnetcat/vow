// A function that needs a clock, plugged into the one of the system or into one that stands still. SPDX-License-Identifier: 0BSD
import { Chain, calm, colour, play, rope, smooth, tape } from "../js/rope.js";
import { load } from "../js/checker.js";
import { plain } from "../js/text.js";
import { $, choice, css, mono, soon, source, stage } from "../js/demo.js";

export default function (root) {
  const range = $("input", root), out = $(".out > div", root), slot = {};
  let fake = true, hour = 9, chain, size, box;

  const plug = () => (fake ? box.right : box.left);
  const hang = () => {
    const [x, y] = plug(), from = [box.x, box.y], gap = 6, long = Math.hypot(x - from[0], y - from[1]) * 1.2, n = Math.round(long / gap);
    chain = new Chain(Array.from({ length: n + 1 }, (_, i) => [from[0] + ((x - from[0]) * i) / n, from[1] + ((y - from[1]) * i) / n + Math.sin((i / n) * Math.PI) * 40]), { fall: 0.35, slow: 0.95, stiff: 16 });
    chain.gap.fill(gap);
    chain.fixed.set(0, from).set(n, [x, y]);
    for (let i = 0; i < 400; i++) chain.step();
  };
  const redraw = stage($("canvas", root), ({ g, w, h }) => {
    const small = w < 420, r = small ? 42 : 48, ink = css("--metal"), cy = small ? 86 : 84;
    box = { x: w / 2, y: 46, left: [w * 0.17 + r + 6, cy], right: [w * 0.83 - r - 6, cy], small };
    if (size !== `${w} ${h}`) { size = `${w} ${h}`; hang(); }
    const clock = (x, at, minutes, on) => {
      g.beginPath(); g.arc(x, cy, r, 0, 7); g.lineWidth = 6; g.strokeStyle = ink; g.fillStyle = css("--paper"); g.fill(); g.stroke();
      g.strokeStyle = css("--ink"); g.lineCap = "round";
      for (let i = 0; i < 12; i++) { const a = (i * Math.PI) / 6; g.lineWidth = i % 3 ? 1.5 : 3; g.beginPath(); g.moveTo(x + Math.cos(a) * r * 0.78, cy + Math.sin(a) * r * 0.78); g.lineTo(x + Math.cos(a) * r * 0.86, cy + Math.sin(a) * r * 0.86); g.stroke(); }
      for (const [turn, far, wide] of [[(at + minutes / 60) / 12, 0.46, 5], [minutes / 60, 0.68, 3.5]]) { const a = turn * 2 * Math.PI - Math.PI / 2; g.lineWidth = wide; g.strokeStyle = on ? css("--red") : css("--ink"); g.beginPath(); g.moveTo(x, cy); g.lineTo(x + Math.cos(a) * r * far, cy + Math.sin(a) * r * far); g.stroke(); }
      g.fillStyle = css("--ink"); g.textAlign = "center"; g.font = mono(14, 600); g.fillText(`${String(at).padStart(2, "0")}:${String(minutes).padStart(2, "0")}`, x, cy + r + 24);
    };
    const now = new Date();
    clock(w * 0.17, now.getUTCHours(), now.getUTCMinutes(), !fake);
    clock(w * 0.83, hour, 0, fake);
    const path = smooth(chain.p, 2), W = small ? 9 : 11;
    rope(g, path, { width: W, ink: colour("orange") });
    tape(g, path, W * 1.3, css("--ink"));
    g.font = mono(small ? 14 : 16, 700);
    const s = "greeting()", half = g.measureText(s).width / 2 + 14;
    g.fillStyle = css("--code"); g.beginPath(); g.roundRect(box.x - half, 14, half * 2, 36, 8); g.fill();
    g.fillStyle = "#fff"; g.textAlign = "center"; g.fillText(s, box.x, 38);
  });
  // Each piece of the cord goes to where it will hang from the other clock.
  function move() {
    const before = chain.p;
    hang();
    if (calm()) return redraw();
    const rest = chain.p, last = rest.length - 1;
    chain.home = rest.map((p) => [...p]);
    Object.assign(chain, { pull: 0.035, slow: 0.88, fall: 0 });
    chain.p = rest.map((_, i) => [...before[Math.round((i * (before.length - 1)) / last)]]);
    chain.old = chain.p.map((p) => [...p]);
    const from = chain.p[last], to = plug(), start = [...from];
    let quiet = 0;
    play(slot, (t) => {
      const f = Math.min(1, t / 0.45), s = f * f * (3 - 2 * f);
      chain.fixed.set(last, [start[0] + (to[0] - start[0]) * s, start[1] + (to[1] - start[1]) * s + Math.sin(s * Math.PI) * 26]);
      quiet = chain.step() < 0.05 ? quiet + 1 : 0;
      redraw();
      return f < 1 || (quiet < 6 && t < 3);
    });
  }
  const look = soon(async () => {
    const mine = [fake, hour].join(), vow = await load((s) => (out.innerHTML = `<p>${plain(s)}</p>`));
    if (!vow) return;
    const r = await vow.run(await source("greeting"), { args: fake ? [String(hour)] : [], seconds: 4 });
    if (mine === [fake, hour].join()) out.innerHTML = r.code === 0 ? `<p>Prints <b>${plain(r.output.trim())}</b></p>` : `<p class="wrong">${plain(r.errors || "It did not run.")}</p>`;
  }, 40);
  const press = choice($(".sockets", root), (b) => { fake = b.dataset.clock === "fake"; range.disabled = !fake; move(); look(); });
  range.oninput = () => { hour = +range.value; if (!fake) { fake = true; press($('[data-clock="fake"]', root)); move(); } redraw(); look(); };
}
