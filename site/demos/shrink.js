// The search of `vow test` for a smaller list, as a rope that is wound around pegs: one for each number, in the order of the list, so
// that it comes back to a peg when a number is there twice. SPDX-License-Identifier: 0BSD
import { calm, colour, even, play, rope } from "../js/rope.js";
import { load } from "../js/checker.js";
import { plain } from "../js/text.js";
import { $, choice, css, run, source, stage } from "../js/demo.js";

const MISTAKE = "let seen = 0 < i && v[i] == v[i - 1];", REPAIRED = "let seen = 0 < times(out, v[i]);";
// What seed 1 gives, until the program has run here.
const FIRST = { seed: 1, at: 48, tried: 57, lists: [["0", "0", "9", "-2147483649", "-2147483649", "0", "2047040422035616054"], ["0", "9", "-2147483649", "-2147483649", "0", "2047040422035616054"], ["0", "-2147483649", "-2147483649", "0", "2047040422035616054"], ["0", "-2147483649", "0", "2047040422035616054"], ["0", "-2147483649", "0"], ["0", "1", "0"]] };

/** A rope around the pegs of `visits`, always the same way round: along the tangents, and around each peg from one to the next. */
function wound(visits, from, to) {
  const out = [from];
  const tangent = (a, b, ra, rb) => { // from the circle at `a` to the one at `b`, both to the left of the way
    const dx = b[0] - a[0], dy = b[1] - a[1], d = Math.hypot(dx, dy) || 1, turn = Math.atan2(dy, dx) - Math.PI / 2 + Math.asin(Math.max(-1, Math.min(1, (rb - ra) / d))) * -1;
    return [[a[0] + Math.cos(turn) * ra, a[1] + Math.sin(turn) * ra], [b[0] + Math.cos(turn) * rb, b[1] + Math.sin(turn) * rb]];
  };
  const stops = [{ at: from, r: 0.01 }, ...visits, { at: to, r: 0.01 }];
  let last = null;
  for (let i = 0; i + 1 < stops.length; i++) {
    const a = stops[i], b = stops[i + 1];
    if (a.at === b.at) { // the same peg again: once around it
      const start = Math.atan2(last[1] - a.at[1], last[0] - a.at[0]);
      for (let k = 1; k <= 40; k++) { const t = k / 40, r = a.r + (b.r - a.r) * t, q = start + t * Math.PI * 2; out.push([a.at[0] + Math.cos(q) * r, a.at[1] + Math.sin(q) * r]); }
      last = out.at(-1);
      continue;
    }
    const [p, q] = tangent(a.at, b.at, a.r, b.r);
    if (last) {
      const start = Math.atan2(last[1] - a.at[1], last[0] - a.at[0]);
      let turn = Math.atan2(p[1] - a.at[1], p[0] - a.at[0]) - start;
      while (turn < 0) turn += Math.PI * 2;
      for (let k = 1; k <= 24; k++) { const s = start + (turn * k) / 24; out.push([a.at[0] + Math.cos(s) * a.r, a.at[1] + Math.sin(s) * a.r]); }
    } else out.push(p);
    out.push(q);
    last = q;
  }
  return out;
}

const short = (n) => (n.length > 9 ? `${n.slice(0, n[0] === "-" ? 4 : 3)}…${n.slice(-2)}` : n);

export default function (root) {
  const side = $(".side", root), list = $(".lists", root), pre = $(".code pre", root), slot = {};
  let kind = "bad", seed = 1, found = FIRST, part = 1;
  const last = () => found.lists.at(-1);
  const twice = (l) => l.find((x, i) => l.indexOf(x) !== i);

  const redraw = stage($("canvas", root), ({ g, w, h }) => {
    const small = w < 700, left = Math.max(small ? 20 : Math.min(72, w * 0.05), (w - 1376) / 2), W = small ? 9 : 14, all = found.lists, n = all.length, ink = css("--metal"), red = css("--red");
    const words = list.children.length === n ? [...list.children] : (list.replaceChildren(...all.map((l) => Object.assign(document.createElement("li"), { innerHTML: `[${l.map((x) => `<span>${plain(short(x))}</span>`).join(", ")}]`, title: `[${l.join(", ")}]` }))), [...list.children]);
    if (!n) { rope(g, even([[-30, h * 0.46], [w + 30, h * 0.46]], 4), { width: W * 1.4, ink: colour("orange") }); g.fillStyle = css("--ink"); return; }
    // Each list has room as it has numbers, and the smallest, which is what one gets, has more.
    const weight = all.map((l, i) => 1.4 + l.length * 0.55 + (i === n - 1 ? 0.7 : 0)), sum = weight.reduce((a, b) => a + b), room = small ? h - 24 : w - 2 * left;
    const visits = [], groups = [];
    let at = small ? 24 : left;
    all.forEach((l, i) => {
      const own = (weight[i] / sum) * room, middle = at + own / 2, names = [...new Set(l)], big = i === n - 1;
      at += own;
      const cx = small ? w * 0.27 : middle, cy = small ? middle : h * 0.42, R = Math.min(small ? 62 : 104, (small ? own * 0.4 : own * 0.36)) * (names.length < 3 ? 0.62 : 1) * (big ? 1.12 : 1);
      const pegs = new Map(names.map((x, k) => { const a = -Math.PI * 0.72 + (k / names.length) * Math.PI * 2; return [x, [cx + Math.cos(a) * R * (small ? 1.05 : 1), cy + Math.sin(a) * R * 0.86]]; }));
      const often = new Map();
      for (const x of l) { const k = often.get(x) ?? 0; often.set(x, k + 1); visits.push({ at: pegs.get(x), r: W * (1.15 + k * 0.95) }); }
      groups.push({ pegs, l });
      Object.assign(words[i].style, small ? { left: `${w * 0.27 + 84}px`, top: `${cy}px` } : { left: `${cx}px`, top: `${h * 0.42 + 122}px`, maxWidth: `${own - 10}px` });
      words[i].style.visibility = part * n > i + 0.6 ? "" : "hidden";
    });
    const whole = even(wound(visits, small ? [w * 0.1, -20] : [-30, h * 0.44], small ? [w * 0.27, h + 20] : [w + 30, h * 0.46]), 3), some = whole.slice(0, Math.max(4, Math.ceil(whole.length * part)));
    for (const { pegs, l } of groups) for (const [x, [px, py]] of pegs) { g.beginPath(); g.arc(px, py, W * 0.62, 0, 7); g.fillStyle = l.indexOf(x) !== l.lastIndexOf(x) ? red : ink; g.fill(); }
    rope(g, some, { width: W, ink: colour("orange") });
    g.textAlign = "center"; g.textBaseline = "middle";
  });
  const grow = () => { if (calm()) { part = 1; return redraw(); } part = 0; play(slot, (t) => { part = Math.min(1, t / (0.35 * found.lists.length + 0.3)); redraw(); return part < 1; }); };

  function tell() {
    const l = last();
    side.innerHTML = l ? `<h3 class="wrong">test.each_only_once fails</h3><p class="big">[${plain(l.map(short).join(", "))}]</p><p><b>${plain(short(twice(l) ?? ""))}</b> is there twice, and the program keeps both. It is case ${plain(found.at)} of 200 with seed ${plain(found.seed)}, made smaller in ${found.lists.length - 1} ${found.lists.length === 2 ? "step" : "steps"}; ${plain(found.tried)} lists were tried.</p><p class="small">The search here is a small one <a href="programs/search.vow">written in Vow</a>. <code>vow test</code> knows more ways to make a value smaller.</p>`
      : `<h3>test.each_only_once passes</h3><p>All 200 lists of seed ${plain(found.seed)} pass.</p>`;
  }
  async function search() {
    const say = (s) => { side.innerHTML = `<h3>${plain(s)}</h3>`; }, vow = await load(say);
    if (!vow) return;
    const unique = await source("unique"), r = await run({ "main.vow": await source("search"), "unique.vow": kind === "bad" ? unique : unique.replace(MISTAKE, REPAIRED) }, { args: [String(seed)], seconds: 8 }, say);
    if (!r) return;
    found = { seed, at: /^case (\d+)/m.exec(r.output)?.[1], tried: /^tried (\d+)/m.exec(r.output)?.[1], lists: [...r.output.matchAll(/^fails \[(.*)\]$/gm)].map((m) => m[1].split(", ")) };
    list.replaceChildren();
    tell();
    grow();
  }
  choice($(".tabs", root), (b) => {
    const from = kind;
    kind = b.dataset.kind;
    if (kind !== from) for (const l of pre.querySelectorAll(".swap")) l.textContent = kind === "bad" ? MISTAKE : REPAIRED;
    search();
  });
  $(".do", root).onclick = () => { seed++; search(); };
  // The line with the mistake gets a place of its own, so that it can be exchanged.
  const html = pre.innerHTML.split("\n"), at = html.findIndex((l) => /let<\/span> seen/.test(l));
  if (at >= 0) { html[at] = `      <span class="swap bad">${plain(MISTAKE)}</span>`; pre.innerHTML = html.join("\n"); }
  const mark = () => pre.querySelector(".swap")?.classList.toggle("bad", kind === "bad");
  new MutationObserver(mark).observe(pre, { childList: true, subtree: true, characterData: true });
  tell();
}
