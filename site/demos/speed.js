// Ropes as long as the processor cycles that each program took, from the recorded runs in bench/. SPDX-License-Identifier: 0BSD
import { calm, colour, isDark, play, straight, tape } from "../js/rope.js";
import { plain } from "../js/text.js";
import { $, choice, css, mono, sans, stage } from "../js/demo.js";

const TUNED = [["hand", "Vow, tuned by hand"], ["tuned", "C, tuned by hand"]];
const RUNS = {
  x86: { all: [["vow", "Vow"], ["c", "C"], ["rust", "Rust"], ...TUNED], note: "On an AMD EPYC, against clang -O3." },
  arm: { all: [["vow", "Vow"], ["c", "C"], ["rust", "Rust"], ...TUNED], note: "On an Apple M4, against Apple's clang -O3." },
  wasm: { all: [["vow", "Vow"], ["c", "C"], ["js", "JavaScript"], ...TUNED], note: "Run by Node, without the time that Node needs to start, against clang -O3 for WebAssembly." },
};
const LOOK = { vow: ["orange"], c: ["white"], rust: ["blue"], js: ["blue"], hand: ["orange", ["#ff5a2b", "#ffd338"]], tuned: ["white", ["#fff8e8", "#8f9ad6"]] };

export default async function (root) {
  const data = await fetch(new URL("../data/speed.json", import.meta.url)).then((r) => r.json()), pick = $("select", root), slot = {};
  let on = "x86", shown = {}, program = "";
  const mean = (key) => { const rows = Object.values(data[on]); return key === "c" ? 1 : Math.exp(rows.reduce((n, r) => n + Math.log(r[key]), 0) / rows.length); };
  const value = (key) => (!program ? mean(key) : key === "c" ? 1 : data[on][program][key]);
  const redraw = stage($("canvas", root), ({ g, w, h }) => {
    const small = w < 700, side = Math.max(small ? 20 : Math.min(72, w * 0.05), (w - 1376) / 2), left = small ? side : side + 210, right = w - side - 74, all = RUNS[on].all, row = h / all.length, most = Math.max(1.15, ...all.map(([k]) => shown[k] ?? 0)), x = (v) => left + (v / most) * (right - left), W = small ? 17 : 27;
    g.textBaseline = "middle";
    // Where C is
    g.strokeStyle = css("--soft"); g.lineWidth = 2; g.setLineDash([3, 6]); g.beginPath(); g.moveTo(x(1), 4); g.lineTo(x(1), h - 4); g.stroke(); g.setLineDash([]);
    all.forEach(([key, name], i) => {
      const y = row * (i + (small ? 0.68 : 0.5)), v = shown[key] ?? 0, [c, two] = LOOK[key], ink = colour(c);
      g.textAlign = "left"; g.fillStyle = css("--ink"); g.font = sans(small ? 15 : 18, key === "vow" ? 800 : 500);
      if (small) g.fillText(name, side, y - 25); else g.fillText(name, side, y);
      const end = Math.max(left + W, x(v));
      straight(g, left, end, y, { width: W, ink, strands: two && (isDark() && key === "tuned" ? ["#e9ecff", "#6a70a0"] : two) });
      tape(g, [[end - W, y], [end - W / 2, y]], W, css("--metal"));
      g.font = mono(small ? 15 : 18, 700);
      g.fillStyle = css("--sky"); g.fillRect(end + W * 0.3, y - 12, g.measureText("0.00").width + 10, 24);
      g.fillStyle = css("--ink"); g.fillText(v.toFixed(2), end + W * 0.5, y);
    });
  });
  function show() {
    const want = Object.fromEntries(RUNS[on].all.map(([k]) => [k, value(k)])), from = { ...shown };
    $("figcaption", root).textContent = `${program ? `The program ${program}.` : `The geometric mean of ${Object.keys(data[on]).length} programs.`} Shorter is faster. ${RUNS[on].note} Tuned by hand means another algorithm or vector instructions; in Vow every proof is still checked.`;
    if (calm() || !Object.keys(from).length) { shown = want; return redraw(); }
    play(slot, (t) => { const f = 1 - (1 - Math.min(1, t / 0.45)) ** 3; shown = Object.fromEntries(Object.entries(want).map(([k, v]) => [k, (from[k] ?? 0) + (v - (from[k] ?? 0)) * f])); redraw(); return t < 0.45; });
  }
  function table() {
    const all = RUNS[on].all, rows = Object.entries(data[on]);
    $(".scroll", root).innerHTML = `<table><thead><tr><th scope="col">Program</th>${all.map(([, n]) => `<th scope="col">${n}</th>`).join("")}</tr></thead><tbody><tr><th scope="row">Geometric mean</th>${all.map(([k]) => `<td>${mean(k).toFixed(2)}</td>`).join("")}</tr>${rows.map(([name, r]) => `<tr><th scope="row">${plain(name)}</th>${all.map(([k]) => `<td>${k === "c" ? "1.00" : r[k]?.toFixed(2) ?? ""}</td>`).join("")}</tr>`).join("")}</tbody></table>`;
  }
  pick.innerHTML = `<option value="">Mean of all ${Object.keys(data.x86).length}</option>${Object.keys(data.x86).map((n) => `<option>${plain(n)}</option>`).join("")}`;
  pick.onchange = () => { program = pick.value; show(); };
  choice($(".tabs", root), (b) => { on = b.dataset.on; show(); table(); });
  show();
  table();
}
