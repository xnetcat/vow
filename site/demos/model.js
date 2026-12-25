// Wolf, goat and cabbage: the steps that the model checker found, replayed on a ferry that hangs on a rope. SPDX-License-Identifier: 0BSD
import { calm, colour, play, rope, smooth } from "../js/rope.js";
import { load } from "../js/checker.js";
import { plain } from "../js/text.js";
import { $, choice, css, run, sans, source, stage } from "../js/demo.js";

const WHO = ["man", "wolf", "goat", "cabbage"];
// What the program prints, until it has run here.
const FIRST = `does not hold after 1 step:
  start: river(false, false, false, false)
  1. cabbage: river(true, false, false, true)
reached after 7 steps:
  start: river(false, false, false, false)
  1. goat: river(true, false, true, false)
  2. alone: river(false, false, true, false)
  3. cabbage: river(true, false, true, true)
  4. goat: river(false, false, false, true)
  5. wolf: river(true, true, false, true)
  6. alone: river(false, true, false, true)
  7. goat: river(true, true, true, true)
`;
function read(output) {
  const part = (head) => { const i = output.indexOf(head), rest = output.slice(i).split("\n").slice(1), end = rest.findIndex((l) => !l.startsWith("  ")); return rest.slice(0, end < 0 ? undefined : end).map((l) => ({ name: /^\s+(?:\d+\. )?(\w+):/.exec(l)[1], over: /\((.*)\)/.exec(l)[1].split(", ").map((x) => x === "true") })); };
  return { safe: part("does not hold after"), over: part("reached after") };
}
const eaten = (s) => (s.over[0] === s.over[2] ? [] : s.over[1] === s.over[2] ? [1, 2] : s.over[2] === s.over[3] ? [2, 3] : []);

/** Man, wolf, goat and cabbage, each `s` high, standing on `y`. */
function figure(g, who, x, y, s) {
  g.save(); g.translate(x, y); g.scale(s / 100, s / 100); g.lineJoin = "round"; g.lineCap = "round";
  const shape = (c, ...p) => { g.fillStyle = c; g.beginPath(); p.forEach(([a, b], i) => g[i ? "lineTo" : "moveTo"](a, b)); g.closePath(); g.fill(); };
  const dot = (c, a, b, r, q = r) => { g.fillStyle = c; g.beginPath(); g.ellipse(a, b, r, q, 0, 0, 7); g.fill(); };
  if (who === 0) { shape("#ffd338", [-26, 0], [-20, -58], [20, -58], [26, 0]); dot("#f3c7a4", 0, -76, 17); shape("#14183d", [-26, -84], [26, -84], [15, -90], [11, -104], [-11, -104], [-15, -90]); dot("#14183d", -6, -73, 2.4); dot("#14183d", 7, -73, 2.4); }
  if (who === 1) { shape("#6b76b8", [-30, 0], [-32, -44], [-34, -88], [-14, -66], [14, -66], [34, -88], [32, -44], [30, 0]); shape("#e9ecff", [-20, -34], [20, -34], [9, -10], [-9, -10]); dot("#14183d", 0, -13, 7, 5); dot("#ffd338", -14, -46, 5); dot("#ffd338", 14, -46, 5); dot("#14183d", -13, -46, 2.2); dot("#14183d", 13, -46, 2.2); }
  if (who === 2) { g.strokeStyle = "#8a6a4a"; g.lineWidth = 8; for (const q of [-1, 1]) { g.beginPath(); g.moveTo(q * 10, -66); g.quadraticCurveTo(q * 14, -96, q * 32, -92); g.stroke(); } shape("#fff8e8", [-20, -66], [20, -66], [24, -40], [12, -8], [-12, -8], [-24, -40]); shape("#d9cfb8", [-24, -56], [-44, -46], [-24, -42]); shape("#d9cfb8", [24, -56], [44, -46], [24, -42]); shape("#d9cfb8", [-7, -10], [7, -10], [0, 4]); dot("#14183d", -10, -44, 3); dot("#14183d", 10, -44, 3); dot("#c9a58a", 0, -17, 6, 4); }
  if (who === 3) { dot("#2f8f5b", 0, -28, 38, 28); dot("#57b97a", -10, -32, 24, 24); dot("#8ddb95", 6, -36, 20, 18); g.strokeStyle = "#e8ffe0"; g.lineWidth = 3; for (const q of [-0.9, 0, 0.9]) { g.beginPath(); g.moveTo(6, -20); g.quadraticCurveTo(6 + q * 10, -34, 6 + q * 19, -46); g.stroke(); } }
  g.restore();
}

export default function (root) {
  const steps = $(".steps", root), head = $(".side h3", root), replay = $(".do", root), slot = {};
  let found = read(FIRST), ask = "over", at = found.over.length - 1, from = null, way = 1; // the state that is shown, the one before, and how far between them
  const now = () => found[ask];

  const redraw = stage($("canvas", root), ({ g, w, h }) => {
    const small = w < 700, side = Math.max(small ? 20 : Math.min(72, w * 0.05), (w - 1376) / 2), bank = small ? 122 : Math.min(420, w * 0.28), left = side + bank * (small ? 0.92 : 1), right = w - left, ground = h - 58, s = small ? 44 : 78, ink = css("--metal");
    // Water between two banks
    g.fillStyle = css("--water"); g.fillRect(left, ground + 14, right - left, h - ground - 14);
    g.fillStyle = css("--bank"); g.beginPath(); g.roundRect(-20, ground, left + 20, h, 12); g.roundRect(right, ground, w, h, 12); g.fill();
    const state = now()[at], before = from ?? state, x0 = left + s * (small ? 0.9 : 1.35), x1 = right - s * (small ? 0.9 : 1.35), where = (p) => p.over[0] ? x1 : x0;
    const boat = where(before) + (where(state) - where(before)) * way, moving = way < 1, tall = small ? 48 : 58;
    // The rope from post to post, pulled down where the boat hangs on it
    const top = small ? 30 : 34, pull = boat, sag = small ? 9 : 15;
    g.fillStyle = ink; g.fillRect(left - 26, top - 12, 9, ground - top + 12); g.fillRect(right + 17, top - 12, 9, ground - top + 12);
    const line = smooth([[left - 22, top], [(left + pull) / 2 - 10, top + sag * 0.45], [pull, top + sag], [(right + pull) / 2 + 10, top + sag * 0.45], [right + 22, top]], 3);
    rope(g, line, { width: small ? 9 : 13, ink: colour("orange") });
    g.strokeStyle = ink; g.lineWidth = 3; g.beginPath(); g.moveTo(boat, top + sag); g.lineTo(boat - tall, ground + 4); g.moveTo(boat, top + sag); g.lineTo(boat + tall, ground + 4); g.stroke();
    g.beginPath(); g.arc(boat, top + sag, small ? 7 : 9, 0, 7); g.fillStyle = ink; g.fill();
    g.fillStyle = css("--red"); g.beginPath(); g.moveTo(boat - tall - 14, ground + 2); g.lineTo(boat + tall + 14, ground + 2); g.lineTo(boat + tall - 4, ground + 30); g.lineTo(boat - tall + 4, ground + 30); g.closePath(); g.fill();
    const places = (i, right_) => { const d = small ? 34 : 88, k = i - 1; return right_ ? right + (small ? 24 : 72) + k * d : left - (small ? 24 : 72) - (2 - k) * d; };
    const bad = moving ? [] : eaten(state);
    WHO.forEach((name, i) => {
      if (i === 0) return figure(g, 0, boat - (small ? 18 : 24), ground + 4, s);
      const rides = moving && before.over[i] !== state.over[i], x = rides ? boat + (small ? 18 : 26) : places(i, state.over[i]), y = rides ? ground + 4 : ground;
      figure(g, i, x, y, s * (i === 3 ? 0.9 : 0.96));
      if (bad.includes(i)) { g.strokeStyle = css("--red"); g.lineWidth = 4; g.beginPath(); g.ellipse(x, y - s * 0.44, s * 0.56, s * 0.62, 0, 0, 7); g.stroke(); }
    });
    if (bad.length && !small) { g.fillStyle = css("--red"); g.font = sans(18, 700); g.textAlign = "center"; g.fillText(`The ${WHO[bad[0]]} eats the ${WHO[bad[1]]}`, (places(bad[0], state.over[bad[0]]) + places(bad[1], state.over[bad[1]])) / 2, ground - s * 1.25); }
  });

  const word = (s, i) => (i === 0 ? "All on one side" : s.name === "alone" ? `The man crosses alone` : `The man takes the ${s.name}`);
  function list() {
    const bad = eaten(now().at(-1));
    head.textContent = ask === "over" ? `Reached after ${now().length - 1} steps` : `Broken after ${now().length - 1} ${now().length === 2 ? "step" : "steps"}`;
    head.className = ask === "over" ? "" : "wrong";
    steps.innerHTML = now().map((s, i) => `<li${i === at ? ' aria-current="step"' : ""}><button type="button">${plain(word(s, i))}</button></li>`).join("") + (bad.length ? `<li><b>The ${WHO[bad[0]]} eats the ${WHO[bad[1]]}.</b></li>` : "");
    steps.querySelectorAll("button").forEach((b, i) => { b.onclick = () => { cancelAnimationFrame(slot.running); from = null; way = 1; at = i; list(); redraw(); }; });
  }
  function show() {
    if (calm()) { at = now().length - 1; from = null; way = 1; list(); return redraw(); }
    at = 0; from = null; way = 1; list(); redraw();
    const each = 0.85, still = 0.3;
    play(slot, (t) => {
      const i = Math.floor(t / (each + still)), f = Math.max(0, (t - i * (each + still) - still) / each);
      if (i >= now().length - 1) { at = now().length - 1; from = null; way = 1; list(); redraw(); return false; }
      if (at !== i + 1) { at = i + 1; from = now()[i]; list(); }
      way = f * f * (3 - 2 * f);
      redraw();
    });
  }
  let checked;
  /** Has the program run in the page, once, and takes the steps from what it prints. */
  const really = () => (checked ??= (async () => {
    const say = (s) => { head.textContent = s; }, vow = await load(say);
    const r = vow && (await run(await source("ferry"), { seconds: 8 }, say));
    if (r) found = read(r.output);
  })());
  choice($(".tabs", root), async (b) => { ask = b.dataset.ask; at = 0; await really(); show(); });
  replay.onclick = async () => { await really(); show(); };
  list();
}
