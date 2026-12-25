// The start page: the word, the line to install, and each demonstration when it comes near. SPDX-License-Identifier: 0BSD
import "./theme.js";
import { copy } from "./text.js";
import { Chain, bend, calm, colour, play, rope, sheet, smooth } from "./rope.js";
import { TALL, WIDE, word } from "./word.js";

const $ = (s, el = document) => el.querySelector(s);

// ----- The word -----

function hero(canvas) {
  let W, chain, still;
  const slot = {}, near = { x: 0, y: 0, on: false, held: -1 };
  const lay = () => {
    const w = canvas.clientWidth, h = canvas.clientHeight;
    W = Math.min(w / (w < 700 ? 34 : 37.4), h / (TALL + 4.4));
    still = word(W, (w - WIDE * W) / 2, W * 1.9, -W * 2, w + W * 2);
    const gap = Math.max(1, Math.round((W * 0.36) / 3));
    chain = new Chain(still.filter((_, i) => i % gap === 0), { pull: 0.022, slow: 0.86, stiff: W * 0.9 });
  };
  const draw = (path) => rope(sheet(canvas).g, path, { width: W, ink: colour("orange"), over: 1 });
  const moving = () => {
    if (slot.running) return;
    let quiet = 0;
    play(slot, () => {
      const r = W * 1.5;
      if (near.on && near.held < 0) for (const p of chain.p) {
        const dx = p[0] - near.x, dy = p[1] - near.y, d = Math.hypot(dx, dy) || 1;
        if (d < r) { p[0] += (dx / d) * (r - d) * 0.35; p[1] += (dy / d) * (r - d) * 0.35; }
      }
      chain.fixed.clear();
      if (near.held >= 0) chain.fixed.set(near.held, [near.x, near.y]);
      quiet = chain.step() < 0.05 ? quiet + 1 : 0;
      if (quiet > 8) { draw(near.on ? smooth(chain.p) : still); return false; }
      draw(smooth(chain.p));
    });
  };
  const at = (e) => { const b = canvas.getBoundingClientRect(); near.x = e.clientX - b.left; near.y = e.clientY - b.top; };
  const reach = () => chain.p.reduce((best, p, i) => { const d = Math.hypot(p[0] - near.x, p[1] - near.y); return d < best[0] ? [d, i] : best; }, [Infinity, -1]);
  canvas.addEventListener("pointermove", (e) => {
    if (calm()) return;
    at(e);
    const [d] = reach();
    near.on = d < W * 1.5;
    canvas.style.cursor = near.held >= 0 ? "grabbing" : d < W * 0.7 ? "grab" : "";
    if (near.on || near.held >= 0) moving();
  });
  canvas.addEventListener("pointerdown", (e) => {
    if (calm() || e.button) return;
    at(e);
    const [d, i] = reach();
    if (d > W * 0.8) return;
    near.held = i;
    canvas.setPointerCapture(e.pointerId);
    canvas.style.cursor = "grabbing";
    moving();
  });
  const leave = () => { near.on = false; near.held = -1; canvas.style.cursor = ""; };
  for (const e of ["pointerup", "pointercancel", "pointerleave"]) canvas.addEventListener(e, leave);
  let size;
  new ResizeObserver(() => { const now = `${canvas.clientWidth} ${canvas.clientHeight}`; if (now !== size) { size = now; lay(); draw(still); } }).observe(canvas);
  // The theme can change before the canvas has had a size, and then there is no rope yet.
  addEventListener("vow-theme", () => { if (size) draw(slot.running ? smooth(chain.p) : still); });
}
hero($("#word"));

function end(canvas) {
  const draw = () => {
    const { g, w } = sheet(canvas), W = w < 700 ? 15 : 24, n = w < 700 ? 1 : 2, d = W * 1.6;
    const path = [[-W, 34]];
    for (let i = 0; i < n; i++) { const x = (w * (i + 1)) / (n + 1); path.push([x + d * 1.5, 34, d], [x + d * 1.5, 34 + d * 2, d], [x - d * 0.6, 34 + d * 2, d], [x - d * 0.6, 34, d], [x + d * 1.4, 34 - 0.1, 0]); }
    path.push([w + W, 34]);
    rope(g, bend(path), { width: W, ink: colour("blue"), over: 1 });
  };
  new ResizeObserver(draw).observe(canvas);
  addEventListener("vow-theme", draw);
}
end($(".end canvas"));

// ----- The line to install -----
{
  const who = document.querySelectorAll(".who button"), line = $(".cmd code"), button = $(".cmd .do"), agent = line.textContent;
  const text = [agent, "curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh"];
  const choose = (i) => { who.forEach((b, k) => { b.setAttribute("aria-selected", String(k === i)); b.tabIndex = k === i ? 0 : -1; }); line.textContent = text[i]; $(".cmd").setAttribute("aria-labelledby", who[i].id); };
  who.forEach((b, i) => {
    b.onclick = () => choose(i);
    b.onkeydown = (e) => { if (e.key === "ArrowRight" || e.key === "ArrowLeft") { choose(1 - i); who[1 - i].focus(); } };
  });
  button.onclick = () => copy(button, line.textContent);
}

// The programs are among the examples of the playground. One that was changed here goes there as it is.
addEventListener("click", async (e) => {
  const a = e.target.closest?.(".open"), text = a?.closest("section").querySelector(".editor textarea")?.value;
  if (!text || e.ctrlKey || e.metaKey || e.shiftKey) return;
  e.preventDefault();
  const { hash } = await import("./link.js");
  location.href = `play/${await hash(`${text.trimEnd()}\n`)}`;
});

// ----- The demonstrations -----

const watch = (margin) => {
  const near = new IntersectionObserver((all) => {
    for (const e of all) if (e.isIntersecting) {
      near.unobserve(e.target);
      import(`../demos/${e.target.id}.js`).then((m) => m.default(e.target)).catch((why) => console.error(`${e.target.id}: ${why?.stack ?? why}`));
    }
  }, { rootMargin: `${margin}px 0px` });
  return near;
};
// What compiles much waits until it is close, so that the others do not have to wait for it.
const soon = watch(700), late = watch(150);
// After the first view is there, so that nothing competes with it.
const begin = () => {
  // The page may have been loaded again for a demonstration with threads, and not every browser goes back to where it was.
  const { again } = sessionStorage;
  if (/^(race|threads)$/.test(again)) $(`#${again}`).scrollIntoView({ block: "center" });
  for (const s of document.querySelectorAll("main section")) if (s.id !== "trust") (["page", "size", "derive"].includes(s.id) ? late : soon).observe(s);
};
if (document.readyState === "complete") begin(); else addEventListener("load", begin);
