// A rope whose end is tied to nothing: for the page of addresses that do not exist, and for a program that does nothing yet. SPDX-License-Identifier: 0BSD
import { Chain, calm, colour, play, rope, sheet, smooth, tape } from "./rope.js";

export function loose(canvas) {
  const slot = {}, near = { x: 0, y: 0, held: -1 };
  let chain, W;
  function lay() {
    const w = canvas.clientWidth, gap = (W = w < 700 ? 20 : 34) * 0.5;
    // It hangs through a little to the nail, and behind it down to where it can be seen whole.
    const nail = Math.round((w * 0.3 + W * 2) * 1.05 / gap), n = nail + Math.round((canvas.clientHeight - 54 - W * 1.6) / gap);
    chain = new Chain(Array.from({ length: n }, (_, i) => [-W * 2 + i * gap, 60 + Math.max(0, i * gap - w * 0.4) * 0.4]), { fall: 0.45, slow: 0.985, stiff: W * 1.2 });
    chain.fixed.set(0, [-W * 2, 40]).set(nail, [w * 0.3, 54]);
    for (let i = 0, still = 0; i < 1500 && still < 12; i++) still = chain.step() < 0.03 ? still + 1 : 0;
  }
  function draw() {
    const { g, w } = sheet(canvas), path = smooth(chain.p);
    rope(g, path, { width: W, ink: colour("orange"), over: 1 });
    tape(g, path, W, getComputedStyle(canvas).color);
    g.fillStyle = getComputedStyle(canvas).color;
    g.beginPath(); g.arc(w * 0.3, 54, W * 0.36, 0, 7); g.fill();
  }
  const at = (e) => { const b = canvas.getBoundingClientRect(); near.x = e.clientX - b.left; near.y = e.clientY - b.top; };
  function moving() {
    if (slot.running) return;
    let quiet = 0;
    const first = [...chain.fixed];
    play(slot, () => {
      chain.fixed = new Map(first);
      if (near.held >= 0) chain.fixed.set(near.held, [near.x, near.y]);
      quiet = chain.step() < 0.04 ? quiet + 1 : 0;
      draw();
      if (quiet > 10 && near.held < 0) { chain.fixed = new Map(first); return false; }
    });
  }
  canvas.style.touchAction = "pan-y";
  canvas.addEventListener("pointerdown", (e) => {
    if (calm()) return;
    at(e);
    const [d, i] = chain.p.reduce((best, p, i) => { const d = Math.hypot(p[0] - near.x, p[1] - near.y); return d < best[0] ? [d, i] : best; }, [Infinity, -1]);
    if (d > W) return;
    near.held = i;
    canvas.setPointerCapture(e.pointerId);
    moving();
  });
  canvas.addEventListener("pointermove", at);
  for (const e of ["pointerup", "pointercancel"]) canvas.addEventListener(e, () => { near.held = -1; });
  let size = 0;
  new ResizeObserver(() => { if (canvas.clientWidth !== size) { size = canvas.clientWidth; lay(); draw(); } }).observe(canvas);
  // The theme can change before the canvas has had a size, and then there is no rope yet.
  addEventListener("vow-theme", () => { if (chain) draw(); });
}
