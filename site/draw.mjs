// Draws the pictures of the site with the rope of the page: `mark.svg` for the head, `icon.svg` for the tab and `card.png` for links in
// other places. `node site/draw.mjs` writes them; with `--check` it only says whether the two drawings are what this file makes.
// The card needs a browser (the one of crates/cli/tests/browser/cdp.mjs). SPDX-License-Identifier: 0BSD
import { createServer } from "node:http";
import { readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { extname, join } from "node:path";
import { bend } from "./js/rope.js";
import { TALL, WIDE, word } from "./js/word.js";

const here = new URL("./", import.meta.url).pathname, n = (x) => String(Math.round(x * 10) / 10);
const line = (p) => `M${p.map((q) => `${n(q[0])} ${n(q[1])}`).join("L")}`;
const ORANGE = "#ff5a2b", CREAM = "#fff4dd", DARK = "#b83812", NAVY = "#14183d";

/** Where a path crosses itself, as places in it. */
function crossings(p) {
  const out = [], side = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
  for (let i = 0; i + 1 < p.length; i++) for (let j = i + 4; j + 1 < p.length; j++)
    if (side(p[i], p[i + 1], p[j]) * side(p[i], p[i + 1], p[j + 1]) < 0 && side(p[j], p[j + 1], p[i]) * side(p[j], p[j + 1], p[i + 1]) < 0) out.push([i, j]);
  return out;
}

/** A rope for small sizes: one colour, slanted yarns, every fourth of them light, and a dark edge where a strand lies over another. */
function rope(p, W, id) {
  const all = crossings(p), order = all.flatMap(([i, j], c) => [[i, c], [j, c]]).sort((a, b) => a[0] - b[0]);
  const step = Math.hypot(p[1][0] - p[0][0], p[1][1] - p[0][1]), long = Math.ceil((W * 1.5) / step), done = new Set(), tops = [];
  order.forEach(([i, c], k) => { if (k % 2 && !done.has(c)) { done.add(c); tops.push([i, all[c][0] === i ? all[c][1] : all[c][0]]); } });
  const every = Math.round((W * 0.52) / step);
  const yarns = (from, to, light) => {
    let out = "";
    for (let i = Math.ceil(Math.max(from, W / step) / every) * every; i < Math.min(to, p.length - W / step); i += every) {
      if (((i / every) % 4 === 0) !== light) continue;
      const [a, b] = [p[i - 1], p[i + 1]], d = Math.hypot(b[0] - a[0], b[1] - a[1]), t = [(b[0] - a[0]) / d, (b[1] - a[1]) / d], s = W * 0.42, l = W * 0.24;
      out += `M${n(p[i][0] - t[1] * s - t[0] * l)} ${n(p[i][1] + t[0] * s - t[1] * l)}L${n(p[i][0] + t[1] * s + t[0] * l)} ${n(p[i][1] - t[0] * s + t[1] * l)}`;
    }
    return out;
  };
  const drawn = (from, to, cap) => `<path d="${line(p.slice(from, to))}" stroke="${ORANGE}" stroke-width="${n(W)}"${cap ? ' stroke-linecap="round"' : ""}/><path d="${yarns(from, to, false)}" stroke="${DARK}" stroke-width="${n(W * 0.09)}"/><path d="${yarns(from, to, true)}" stroke="${CREAM}" stroke-width="${n(W * 0.24)}"/>`;
  const over = tops.map(([top, low], k) => {
    const piece = (i) => [Math.max(0, i - long), Math.min(p.length, i + long + 1)];
    return `<mask id="${id}${k}" maskUnits="userSpaceOnUse" x="0" y="0" width="999" height="999"><path d="${line(p.slice(...piece(low)))}" fill="none" stroke="#fff" stroke-width="${n(W)}"/></mask><g mask="url(#${id}${k})"><path d="${line(p.slice(...piece(top)))}" stroke="${NAVY}" stroke-width="${n(W * 1.28)}"/>${drawn(...piece(top))}</g>`;
  });
  return `<g fill="none" stroke-linejoin="round">${drawn(0, p.length, true)}${over.join("")}</g>`;
}

function mark() {
  const W = 10, thick = 14.5, x = 16, y = 11, wide = Math.ceil(WIDE * W + 2 * x), tall = Math.ceil(TALL * W + 2 * y);
  return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${wide} ${tall}" width="${wide}" height="${tall}">${rope(word(W, x, y, x - 6, wide - 10, 4), thick, "vow")}</svg>\n`;
}
function icon() {
  const p = bend([[9, 13], [19, 13, 8], [32, 54, 7], [45, 13, 8], [55, 13]], 1.5);
  return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64"><rect width="64" height="64" rx="14" fill="${NAVY}"/>${rope(p, 11, "v")}</svg>\n`;
}

const drawings = { "mark.svg": mark(), "icon.svg": icon() };
if (process.argv.includes("--check")) {
  const old = Object.keys(drawings).filter((f) => readFileSync(join(here, f), "utf8") !== drawings[f]);
  if (old.length) { console.error(`${old.join(" and ")}: not what site/draw.mjs makes. Run node site/draw.mjs`); process.exit(1); }
  process.exit(0);
}
for (const f in drawings) writeFileSync(join(here, f), drawings[f]);

const { Browser } = await import("../crates/cli/tests/browser/cdp.mjs");
const TYPES = { ".js": "text/javascript", ".css": "text/css", ".woff2": "font/woff2", ".html": "text/html; charset=utf-8" };
const page = `<!doctype html><html lang="en" data-theme="light"><meta charset="utf-8"><link rel="stylesheet" href="css/vow.css">
<style>body{margin:0;width:1200px;height:630px;overflow:hidden;background:var(--sky);position:relative}canvas{position:absolute;inset:0;width:1200px;height:630px}
p{position:absolute;left:72px;margin:0;color:var(--ink)}.a{top:410px;font:700 39px/1.2 var(--sans);letter-spacing:-.022em;width:1060px}.b{top:538px;font:500 25px/1 var(--sans)}</style>
<canvas></canvas><p class="a">A programming language for AI agents. Its compiler proves that every index is in range and all memory is freed once.</p><p class="b">xnetcat.github.io/vow</p>
<script type="module">import { word } from "./js/word.js"; import { colour, rope, sheet } from "./js/rope.js";
const { g } = sheet(document.querySelector("canvas")); rope(g, word(32, 82, 78, -60, 1260), { width: 32, ink: colour("orange"), over: 1 }); await document.fonts.ready; window.drawn = true;</script></html>`;
const server = createServer((q, a) => {
  const path = q.url.split("?")[0];
  try { a.writeHead(200, { "content-type": TYPES[extname(path)] ?? TYPES[".html"] }).end(path === "/" ? page : readFileSync(join(here, path))); } catch { a.writeHead(404).end(); }
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const browser = await Browser.start(join(tmpdir(), `vow-card-${process.pid}`)), tab = await browser.page();
await tab.send("Emulation.setDeviceMetricsOverride", { width: 1200, height: 630, deviceScaleFactor: 1, mobile: false });
await tab.goto(`http://127.0.0.1:${server.address().port}/`);
while (!(await tab.eval("window.drawn === true"))) await new Promise((r) => setTimeout(r, 50));
await tab.frame();
writeFileSync(join(here, "card.png"), Buffer.from((await tab.send("Page.captureScreenshot", { format: "png" })).data, "base64"));
await browser.close();
server.close();
console.log("site/mark.svg, site/icon.svg, site/card.png");
process.exit(0);
