// What is below the first screen of the start page. SPDX-License-Identifier: 0BSD
import { plain } from "./text.js";

const $ = (s, el = document) => el.querySelector(s);
const TAU = Math.PI * 2;

function choose(group, run) {
  const all = [...group.querySelectorAll("button")];
  const set = (b) => {
    for (const o of all) { o.setAttribute("aria-checked", String(o === b)); o.tabIndex = o === b ? 0 : -1; }
    run(b);
  };
  for (const b of all) b.onclick = () => set(b);
  group.addEventListener("keydown", (e) => {
    const step = { ArrowRight: 1, ArrowDown: 1, ArrowLeft: -1, ArrowUp: -1 }[e.key];
    if (!step) return;
    e.preventDefault();
    const next = all[(all.indexOf(document.activeElement) + step + all.length) % all.length];
    next.focus();
    set(next);
  });
  set(all.find((b) => b.getAttribute("aria-checked") === "true"));
}

// ---- Mistakes ------------------------------------------------------------------------------

function rosette(lines, lobes, from, to, gap = 0) {
  let d = "";
  for (let k = 0; k < lines; k++) {
    let pen = "M";
    for (let i = 0; i <= 150; i++) {
      const a = (i / 150) * TAU;
      const r = (from + to) / 2 + ((to - from) / 2) * Math.cos(lobes * a + (k / lines) * TAU);
      const [x, y] = [Math.cos(a) * r, Math.sin(a) * r];
      // Torn: two halves that no longer meet.
      const side = x * 0.85 + y * 0.5 + Math.sin(y * 1.1) * 1.2;
      if (gap && Math.abs(side) < gap * 0.55) { pen = "M"; continue; }
      const s = gap ? Math.sign(side) * gap * 0.5 : 0;
      d += `${pen}${(x + s * 0.85).toFixed(1)} ${(y + s * 0.5 + s * 0.6).toFixed(1)}`;
      pen = "L";
    }
  }
  return d;
}
const SEALS = {
  kept: `<path d="${rosette(5, 10, 8, 16)}M3 0A3 3 0 1 1-3 0 3 3 0 1 1 3 0"/>`,
  stop: `<path d="${rosette(2, 10, 12.6, 15.4)}"/>`,
  bad: `<path d="${rosette(4, 10, 8, 16, 4.6)}"/>`,
  none: `<path d="M-5 0H5"/>`,
};
const seal = (kind) => `<svg viewBox="-19 -19 38 38" class="o-${kind}" fill="none" stroke-width="${kind === "none" ? 2 : 0.8}" aria-hidden="true">${SEALS[kind]}</svg>`;
const KIND = { "compile error": "kept", "stopped at run time": "stop", "reported, continued": "stop", "silently wrong": "bad", undetected: "bad", "not expressible": "none" };
const SAY = {
  "compile error": "refused before it runs",
  "stopped at run time": "stops while it runs",
  "reported, continued": "warns, and runs on",
  "silently wrong": "runs, and is wrong",
  undetected: "runs, and nobody notices",
  "not expressible": "cannot be written",
};
const LANGS = { Vow: "Vow", C: "C", "C+san": "C, checked", Rust: "Rust", "C#": "C#", JavaScript: "JS" };
const LONG = { "C+san": "C with sanitizers", JavaScript: "JavaScript" };

export async function mistakes(root) {
  const rows = await (await fetch(new URL("../data/mistakes.json", import.meta.url))).json();
  const langs = Object.keys(LANGS);
  $("thead", root).innerHTML = `<tr><th scope="col">The mistake</th>${langs.map((l) => `<th scope="col">${LANGS[l]}</th>`).join("")}</tr>`;
  $("tbody", root).innerHTML = rows.map((r, i) => `<tr><th scope="row">${plain(r.title.replace(" (null)", ""))}</th>${langs.map((l) => {
    const o = r.cells[l].outcome;
    return `<td><button type="button" data-row="${i}" data-lang="${l}" aria-pressed="false" aria-label="${LONG[l] || l}: ${SAY[o]}" title="${SAY[o]}">${seal(KIND[o])}</button></td>`;
  }).join("")}</tr>`).join("");
  const early = langs.map((l) => rows.filter((r) => ["kept", "none"].includes(KIND[r.cells[l].outcome])).length);
  $("tfoot", root).innerHTML = `<tr><th scope="row">Never got to run</th>${early.map((n) => `<td>${n}</td>`).join("")}</tr>`;
  const aside = $(".case", root);
  const pick = (b) => {
    for (const o of root.querySelectorAll("td button")) o.setAttribute("aria-pressed", String(o === b));
    const r = rows[b.dataset.row];
    const c = r.cells[b.dataset.lang];
    const evidence = c.evidence.replace(/^\S+?:(\d+):(\d+): /, "line $1: ").replace(/thread 'main' \(\d+\) /, "").replace(/^exit (\d+) \| (stdout: )?/, (_, n, out) => (out ? "It prints: " : n === "0" ? "" : `Exit status ${n}. `));
    aside.innerHTML = `<h3>${seal(KIND[c.outcome])}<span>${LONG[b.dataset.lang] || b.dataset.lang} ${SAY[c.outcome]}</span></h3>${c.source ? `<pre>${plain(c.source.trimEnd())}</pre>` : ""}<p class="ev">${plain(evidence)}</p>`;
  };
  root.addEventListener("click", (e) => { const b = e.target.closest("td button"); if (b) pick(b); });
  pick($('td button[data-row="7"][data-lang="C"]', root));
}

// ---- The ring ------------------------------------------------------------------------------

// Shown with 8 bits: 256 places instead of 2^64, or nothing could be seen.
export function ring(root) {
  const svg = $("svg", root);
  const says = $(".says", root);
  const at = { from: 60, len: 90 };
  let check = "sum";
  const angle = (v) => (v / 256) * TAU - Math.PI / 2;
  const xy = (v, r) => [Math.cos(angle(v)) * r, Math.sin(angle(v)) * r];
  const wrap = (v) => ((v + 128) & 255) - 128;
  const pt = (p) => p.map((n) => n.toFixed(2)).join(" ");
  const arc = (a, b, r) => (b - a <= 0 ? "" : `M${pt(xy(a, r))}A${r} ${r} 0 ${b - a > 128 ? 1 : 0} 1 ${pt(xy(b, r))}`);

  // 256 ticks, each a line whose length follows a wave, as a turned band.
  let ticks = "", seats = "";
  for (let v = 0; v < 256; v++) {
    const deep = 12 * (0.5 + 0.5 * Math.cos((v / 256) * TAU * 16));
    const d = `M${pt(xy(v, 214 + deep * 0.5))}L${pt(xy(v, 262 - deep))}`;
    if (v < 100) seats += d; else ticks += d;
  }
  svg.innerHTML = `
    <path d="${ticks}" stroke="var(--line)" stroke-width="2.2"/>
    <path d="${seats}" stroke="var(--kept)" stroke-width="2.6"/>
    <path class="in" fill="none" stroke="var(--kept)" stroke-width="15" opacity=".85"/>
    <path class="out" fill="none" stroke="var(--broken)" stroke-width="15"/>
    <path d="M${pt(xy(127.5, 204))}L${pt(xy(127.5, 312))}" stroke="var(--ink)" stroke-width="2" stroke-dasharray="3 5"/>
    <g text-anchor="middle">
      <text x="0" y="-303">0</text>
      <text x="58" y="318">127</text><text x="-64" y="318">-128</text>
      <text class="big" x="0" y="4"></text><text class="small" x="0" y="38"></text>
    </g>
    ${["from", "len"].map((n) => `<g class="grip" data-n="${n}" tabindex="0" role="slider" aria-label="${n}" aria-valuemin="${n === "from" ? 0 : 0}" aria-valuemax="${n === "from" ? 99 : 127}"><circle r="27" fill="var(--ink)"/><text text-anchor="middle" y="5">${n}</text></g>`).join("")}`;

  const show = () => {
    const { from, len } = at;
    const sum = wrap(from + len);
    const pass = check === "sum" ? sum <= 100 : len <= 100 - from;
    const over = Math.max(0, from + len - 100);
    $(".in", svg).setAttribute("d", arc(from, Math.min(100, from + len), 284));
    $(".out", svg).setAttribute("d", from + len > 100 ? arc(100, Math.min(from + len, 100 + 255), 284) : "");
    for (const n of ["from", "len"]) {
      const g = $(`[data-n=${n}]`, svg);
      const v = n === "from" ? from : from + len;
      g.setAttribute("transform", `translate(${pt(xy(v, n === "from" ? 184 : 284))})`);
      g.setAttribute("aria-valuenow", at[n]);
    }
    $(".big", svg).textContent = String(sum).replace("-", "\u2212");
    $(".small", svg).textContent = `${from} + ${len}${sum !== from + len ? " in 8 bits" : ""}`;
    const line = check === "sum" ? `${from} + ${len} &lt;= 100 is <b>${sum} &lt;= 100</b>` : `${len} &lt;= 100 - ${from} is <b>${len} &lt;= ${100 - from}</b>`;
    const [cls, head, text] = check === "sum"
      ? pass && over ? ["no", `The check says yes. ${over} of them do not exist.`, "The sum went around the ring and came out below zero. C reads on into other memory. Vow does not compile this check, whatever your tests say, and prints numbers like these as the reason."]
        : pass ? ["yes", "The check says yes, and it is right.", "Make <code>len</code> larger and watch the sum cross the dashed line."]
        : ["yes", "The check says no, and it is right.", "Go on. The dashed line is where the largest number is followed by the smallest."]
      : pass ? ["yes", "The check says yes, and it is right.", "This subtraction cannot go around, so Vow proves every read behind it, and the test in the loop is gone."]
        : ["yes", "The check says no, and it is right.", "Move the handles as far as you like: there are no numbers that get past this one."];
    says.innerHTML = `<p class="sum" style="color:inherit">${line}</p><h3 class="${cls}">${head}</h3><p>${text}</p>`;
  };
  const move = (n, v) => { at[n] = Math.max(0, Math.min(n === "from" ? 99 : 127, Math.round(v))); show(); };
  svg.addEventListener("pointerdown", (e) => {
    const g = e.target.closest(".grip");
    if (!g) return;
    e.preventDefault();
    g.focus({ focusVisible: false });
    g.setPointerCapture(e.pointerId);
    const n = g.dataset.n;
    const drag = (ev) => {
      const m = new DOMPoint(ev.clientX, ev.clientY).matrixTransform(svg.getScreenCTM().inverse());
      let v = ((Math.atan2(m.y, m.x) + Math.PI / 2) / TAU) * 256;
      const base = n === "from" ? at.from : at.from + at.len;
      while (v < base - 128) v += 256;
      while (v > base + 128) v -= 256;
      move(n, n === "from" ? v : v - at.from);
    };
    g.addEventListener("pointermove", drag);
    g.addEventListener("pointerup", () => g.removeEventListener("pointermove", drag), { once: true });
  });
  svg.addEventListener("keydown", (e) => {
    const n = e.target.dataset?.n;
    const step = { ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1, PageUp: 10, PageDown: -10 }[e.key];
    if (!n || !step) return;
    e.preventDefault();
    move(n, at[n] + step);
  });
  choose($(".pick", root), (b) => { check = b.dataset.check; show(); });
}

// ---- Speed ---------------------------------------------------------------------------------

const HAND = ["hand", "Vow tuned by hand", "var(--kept)"], TUNED = ["tuned", "C tuned by hand", "var(--broken)"], RUST = ["rust", "Rust", "var(--deep)"];
const RUNS = {
  x86: { base: "clang -O3", also: [HAND, TUNED, RUST], note: "On an AMD EPYC. Tuned by hand means another algorithm or vector instructions; in Vow every proof is still checked." },
  arm: { base: "clang -O3", also: [HAND, TUNED, RUST], note: "On an Apple M4, against Apple&rsquo;s clang." },
  wasm: { base: "clang -O3 for WebAssembly", also: [HAND, TUNED, ["js", "the same in JavaScript", "var(--deep)"]], note: "All run by Node, without the time that Node needs to start." },
};

export async function speed(root) {
  const data = await (await fetch(new URL("../data/speed.json", import.meta.url))).json();
  const svg = $("figure svg", root);
  choose($(".pick", root), (b) => {
    const run = RUNS[b.dataset.on];
    const rows = Object.entries(data[b.dataset.on]).sort((p, q) => p[1].vow - q[1].vow);
    const mean = (key) => `${Math.exp(rows.reduce((n, [, r]) => n + Math.log(r[key]), 0) / rows.length).toFixed(2)}&times;`;
    const faster = rows.filter(([, r]) => r.vow < 0.95).length;
    const slower = rows.filter(([, r]) => r.vow > 1.05).length;
    $(".base", root).innerHTML = run.base;
    $(".mean", root).innerHTML = `<b>${mean("vow")}</b> the processor cycles of ${run.base}, as the geometric mean of ${rows.length} programs. ${faster} need fewer, ${slower} more, ${rows.length - faster - slower} about the same. Tuned by hand, Vow needs ${mean("hand")} and C ${mean("tuned")}.`;
    const W = Math.max(330, Math.round($("figure", root).clientWidth || 700));
    const small = W < 520;
    const [left, right, gap] = [small ? 94 : 104, small ? 22 : 34, 30];
    const H = rows.length * gap + 44;
    const [least, most] = [1 / 32, 4], [lo, hi] = [Math.log(least), Math.log(most)];
    const x = (v) => left + ((Math.log(Math.max(least, Math.min(most, v))) - lo) / (hi - lo)) * (W - left - right);
    const marks = [1 / 32, 1 / 16, 1 / 8, 1 / 4, 1 / 2, 1, 2, 4];
    const name = (v) => (v < 1 ? `${1 / v}&times; fewer` : v > 1 ? `${v}&times; more` : "the same");
    let out = marks.map((v, i) => `<path d="M${x(v)} 26V${H}" stroke="${v === 1 ? "var(--ink)" : "var(--line)"}" stroke-width="${v === 1 ? 2 : 1}"/><text class="${v === 1 ? "" : "dim"}" x="${x(v)}" y="14" text-anchor="middle">${i % 2 === 0 ? "" : small && v !== 1 ? `${v < 1 ? `1/${1 / v}` : v}&times;` : name(v)}</text>`).join("");
    rows.forEach(([app, r], i) => {
      const y = 44 + i * gap;
      const [a, z] = [x(r.vow), x(1)];
      // The way from C to Vow, as a wave that is wound tighter the shorter it is.
      let wave = "";
      const n = Math.max(2, Math.round(Math.abs(z - a) / 2));
      for (const flip of [1, -1]) for (let k = 0; k <= n; k++) wave += `${k ? "L" : "M"}${(z + ((a - z) * k) / n).toFixed(1)} ${(y + flip * 4.5 * Math.sin((k / n) * Math.PI * Math.max(1, Math.round(Math.abs(z - a) / 9)))).toFixed(1)}`;
      out += `<g><title>${app}: Vow ${r.vow.toFixed(2)}${run.also.map(([key, label]) => (r[key] ? `, ${label} ${r[key].toFixed(2)}` : "")).join("")}</title><rect x="0" y="${y - 14}" width="${W}" height="28" fill="transparent"/><text x="${left - 14}" y="${y + 5}" text-anchor="end">${app}</text><path d="${wave}" fill="none" stroke="var(--kept)" stroke-width="1"/>`;
      for (const [key, , ink] of run.also) if (r[key]) out += `<circle cx="${x(r[key]).toFixed(1)}" cy="${y}" r="4.5" fill="var(--paper)" stroke="${ink}" stroke-width="2"/>`;
      out += `<circle cx="${a.toFixed(1)}" cy="${y}" r="7" fill="var(--kept)" stroke="var(--paper)" stroke-width="2"/></g>`;
    });
    svg.setAttribute("viewBox", `0 0 ${W} ${H}`);
    svg.setAttribute("aria-label", rows.map(([app, r]) => `${app} ${r.vow.toFixed(2)}`).join(", "));
    svg.innerHTML = out;
    $("figcaption", root).innerHTML = [["", "Vow", "var(--kept)"], ...run.also].map(([, label, ink]) => `<span><i style="background:${label === "Vow" ? ink : "transparent"};box-shadow:inset 0 0 0 2px ${ink}"></i>${label}</span>`).join("") + `<span>${run.note}</span>`;
  });
}

// ---- What is in it -------------------------------------------------------------------------

const BOX = [
  ["Proof", "Types that depend on values, a solver for arithmetic, invariants on loops and data, lemmas, laws of the library. Two checkers, and a counterexample when one says no."],
  ["Memory", "One owner for each value, checked. No garbage collector, no lifetimes to write, no unsafe blocks."],
  ["Threads", "Parallel <code>let</code>, channels, shared cells, groups of tasks with deadlines. A data race does not compile, and <code>vow test --schedules</code> finds deadlocks."],
  ["Effects", "<code>vow effects</code> lists what a program can touch: files, the network, the clock. One line, <code>allow</code>, limits it, for each dependency too."],
  ["Tests", "A test with parameters gets random values, and a failure is made small. Fakes for the clock, files and HTTP. A model checker that tries every order of steps."],
  ["Network and pages", "TCP, UDP, HTTP/1.1, and TLS 1.3 written in Vow and tested against OpenSSL. Pages run as WebAssembly; the server can fill in the first one."],
  ["Data", "JSON, CSV, TOML, regular expressions in linear time, gzip, big and decimal numbers, dates, maps, heaps. One word derives printing, comparing or JSON for a type."],
  ["Tools", "Checker, compiler, formatter, tests, packages and a language server for VS Code, Neovim, Helix and Zed, in one file of 16 MB."],
  ["Targets", "Linux on x86-64 and ARM64, macOS on ARM64, WebAssembly and web pages. Each machine builds for all, without a linker. Vectors with names give the same results on each."],
];
export function box(root) {
  $(".cols", root).innerHTML = BOX.map(([h, p]) => `<section><h3>${h}</h3><p>${p}</p></section>`).join("");
}
