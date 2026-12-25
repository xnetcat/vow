// Ropes on a canvas: a path with a braided mantle, over and under where it crosses itself, and a rope that moves.
// Everything is drawn from formulas; there are no pictures. SPDX-License-Identifier: 0BSD

const TAU = Math.PI * 2;
export const calm = () => matchMedia("(prefers-reduced-motion: reduce)").matches;
export const isDark = () => document.documentElement.dataset.theme === "dark";

/** The colours of the ropes, in both themes. */
export const COLOURS = {
  orange: { base: "#ff5a2b", fleck: "#fff4dd", dark: "#a83312" },
  blue: { base: "#2338b8", fleck: "#ffd338", dark: "#111a66", night: { base: "#4a68ff", fleck: "#ffd338", dark: "#1b2a94" } },
  white: { base: "#fff8e8", fleck: "#2338b8", dark: "#8f8a7c", night: { base: "#e9ecff", fleck: "#4a68ff", dark: "#6a70a0" } },
  yellow: { base: "#ffd338", fleck: "#14183d", dark: "#a67c00" },
};
export const colour = (name) => { const c = COLOURS[name]; return (isDark() && c.night) || c; };

// ----- Paths -----

/** Points `step` apart on lines through `corners`, [x, y, radius] each: every corner is an arc of its radius. */
export function bend(corners, step = 3) {
  const out = [];
  const put = (x, y) => { const l = out.at(-1); if (!l || Math.hypot(x - l[0], y - l[1]) > 1e-6) out.push([x, y]); };
  corners.forEach(([x, y, r = 0], i) => {
    const a = corners[i - 1], b = corners[i + 1];
    if (!a || !b || !r) return put(x, y);
    const la = Math.hypot(a[0] - x, a[1] - y), lb = Math.hypot(b[0] - x, b[1] - y);
    const u = [(a[0] - x) / la, (a[1] - y) / la], v = [(b[0] - x) / lb, (b[1] - y) / lb];
    const half = Math.acos(Math.max(-1, Math.min(1, u[0] * v[0] + u[1] * v[1]))) / 2;
    if (half > 1.56) return put(x, y);
    const t = Math.min(r / Math.tan(half), la * (a[2] ? 0.5 : 1), lb * (b[2] ? 0.5 : 1)), q = t * Math.tan(half);
    const m = [u[0] + v[0], u[1] + v[1]], lm = Math.hypot(...m), d = q / Math.sin(half);
    const c = [x + (m[0] / lm) * d, y + (m[1] / lm) * d];
    const from = Math.atan2(y + u[1] * t - c[1], x + u[0] * t - c[0]);
    let turn = Math.atan2(y + v[1] * t - c[1], x + v[0] * t - c[0]) - from;
    turn = ((turn + Math.PI * 3) % TAU) - Math.PI;
    const n = Math.max(2, Math.ceil((Math.abs(turn) * q) / 2));
    for (let k = 0; k <= n; k++) put(c[0] + Math.cos(from + (turn * k) / n) * q, c[1] + Math.sin(from + (turn * k) / n) * q);
  });
  return even(out, step);
}

/** The points of an arc, for `bend`: angles as on a screen, clockwise when `to` is larger. */
export function arc(x, y, r, from, to) {
  const n = Math.ceil((Math.abs(to - from) * r) / 4);
  return Array.from({ length: n + 1 }, (_, i) => { const a = from + ((to - from) * i) / n; return [x + Math.cos(a) * r, y + Math.sin(a) * r]; });
}

/** The same line with its points `step` apart. */
export function even(line, step) {
  const out = [line[0]];
  let left = step;
  for (let i = 1; i < line.length; i++) {
    let [x, y] = line[i - 1];
    const [X, Y] = line[i];
    let d = Math.hypot(X - x, Y - y);
    while (d >= left) { x += ((X - x) * left) / d; y += ((Y - y) * left) / d; out.push([x, y]); d = Math.hypot(X - x, Y - y); left = step; }
    left -= d;
  }
  return out;
}

/** A smooth line through points that are about evenly apart. */
export function smooth(p, step = 3) {
  const out = [], at = (i) => p[Math.max(0, Math.min(p.length - 1, i))];
  for (let i = 0; i < p.length - 1; i++) {
    const [a, b, c, d] = [at(i - 1), p[i], p[i + 1], at(i + 2)];
    const n = Math.max(1, Math.round(Math.hypot(c[0] - b[0], c[1] - b[1]) / step));
    for (let k = 0; k < n; k++) {
      const t = k / n, t2 = t * t, t3 = t2 * t;
      out.push([0, 1].map((q) => 0.5 * (2 * b[q] + (c[q] - a[q]) * t + (2 * a[q] - 5 * b[q] + 4 * c[q] - d[q]) * t2 + (3 * b[q] - a[q] - 3 * c[q] + d[q]) * t3)));
    }
  }
  out.push(p.at(-1));
  return out;
}

// ----- Drawing -----

/** A canvas as large as its element, in units of CSS pixels. */
export function sheet(canvas) {
  const w = canvas.clientWidth, h = canvas.clientHeight, dpr = Math.min(2, devicePixelRatio || 1);
  if (canvas.width !== Math.round(w * dpr) || canvas.height !== Math.round(h * dpr)) { canvas.width = Math.round(w * dpr); canvas.height = Math.round(h * dpr); }
  const g = canvas.getContext("2d");
  g.setTransform(dpr, 0, 0, dpr, 0, 0);
  g.clearRect(0, 0, w, h);
  return { g, w, h };
}

/** Where a path crosses itself: pairs of places in it. */
function crossings(p) {
  const K = 4, cell = 24, grid = new Map(), found = [];
  const box = (v) => Math.floor(v / cell);
  for (let i = 0; i + K < p.length; i += K) { const k = `${box(p[i][0])},${box(p[i][1])}`; grid.has(k) ? grid.get(k).push(i) : grid.set(k, [i]); }
  const cut = (i, j) => {
    const [a, b, c, d] = [p[i], p[i + K], p[j], p[j + K]];
    const D = (b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0]);
    if (!D) return false;
    const t = ((c[0] - a[0]) * (d[1] - c[1]) - (c[1] - a[1]) * (d[0] - c[0])) / D, u = ((c[0] - a[0]) * (b[1] - a[1]) - (c[1] - a[1]) * (b[0] - a[0])) / D;
    return t >= 0 && t < 1 && u >= 0 && u < 1;
  };
  for (let i = 0; i + K < p.length; i += K) {
    for (let x = box(p[i][0]) - 1; x <= box(p[i][0]) + 1; x++) for (let y = box(p[i][1]) - 1; y <= box(p[i][1]) + 1; y++) {
      for (const j of grid.get(`${x},${y}`) ?? []) if (j > i + 3 * K && cut(i, j)) found.push([i, j]);
    }
  }
  return found;
}

/**
 * Draws a rope along `path`, whose points are a few pixels apart. `width`; `ink`, one of `colour(..)`; `over`, 0 or 1: which strand is
 * on top at the first crossing, after which they take turns; `strands`: a twisted rope with these colours instead of a braid; `from`:
 * where in the pattern it begins, so that a rope that is pulled takes its pattern along.
 */
export function rope(g, path, { width: W, ink, over = 0, strands, from = 0, shadow = isDark() ? "rgba(0,0,0,.5)" : "rgba(20,24,61,.36)" }) {
  const n = path.length;
  if (n < 3) return;
  const far = new Float64Array(n);
  for (let i = 1; i < n; i++) far[i] = far[i - 1] + Math.hypot(path[i][0] - path[i - 1][0], path[i][1] - path[i - 1][1]);
  const across = path.map((_, i) => {
    const a = path[Math.max(0, i - 2)], b = path[Math.min(n - 1, i + 2)], d = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1;
    return [-(b[1] - a[1]) / d, (b[0] - a[0]) / d];
  });
  const at = (i, off) => [path[i][0] + across[i][0] * off, path[i][1] + across[i][1] * off];
  const scale = g.getTransform().a;
  const trace = (a, b, off) => { g.beginPath(); for (let i = a; i <= b; i++) g[i === a ? "moveTo" : "lineTo"](...at(i, typeof off === "function" ? off(i) : off)); };
  const outline = (a, b, r) => { g.beginPath(); for (let i = a; i <= b; i++) g[i === a ? "moveTo" : "lineTo"](...at(i, r)); for (let i = b; i >= a; i--) g.lineTo(...at(i, -r)); g.closePath(); };
  let near = 0;
  const place = (s, t) => { // `s` along the rope, `t` from one side (-1) to the other (1)
    while (near > 0 && far[near] > s) near--;
    while (near < n - 2 && far[near + 1] <= s) near++;
    const f = (s - far[near]) / (far[near + 1] - far[near] || 1), [x, y] = at(near, Math.sin((t * Math.PI) / 2) * (W / 2)), [X, Y] = at(near + 1, Math.sin((t * Math.PI) / 2) * (W / 2));
    return [x + (X - x) * f, y + (Y - y) * f];
  };
  // The yarns of the mantle between two places of the path.
  const mantle = (a, b) => {
    const s0 = far[a], s1 = far[b], held = (s) => Math.max(s0, Math.min(s1, s));
    const lots = new Map();
    const yarn = (c, corners) => { if (!lots.has(c)) lots.set(c, []); lots.get(c).push(corners); };
    if (strands) {
      const lay = (W * 0.62), slant = W * 0.95, slices = 5;
      for (let r = Math.floor((from + s0 - slant) / lay); r <= Math.ceil((from + s1) / lay); r++) {
        const c = strands[((r % strands.length) + strands.length) % strands.length], s = r * lay - from, one = [], two = [];
        if (s + slant + lay < s0 || s > s1) continue;
        for (let k = 0; k <= slices; k++) { const t = -1 + (2 * k) / slices, bow = slant * (0.5 + Math.sin((t * Math.PI) / 2) / 2); one.push(place(held(s + bow), t)); two.unshift(place(held(s + bow + lay - W * 0.055), t)); }
        yarn(c, [...one, ...two]);
      }
    } else {
      const row = W * 0.3, cols = 6;
      for (let r = Math.floor((from + s0) / row) - 2; r <= Math.ceil((from + s1) / row) + 1; r++) for (let c = 0; c < cols; c++) {
        const up = c % 2 === 0, t0 = -1 + (2 * c) / cols, t1 = t0 + 2 / cols, s = r * row - from, A = up ? s : s + row * 0.95, B = up ? s + row * 0.95 : s, thick = row * 0.86;
        if (Math.max(A, B) + thick < s0 || Math.min(A, B) > s1) continue;
        yarn((((r + (up ? c : -c) * 2) % 6) + 6) % 6 ? ink.base : ink.fleck, [place(held(A), t0), place(held(B), t1), place(held(B + thick), t1), place(held(A + thick), t0)]);
      }
    }
    for (const [c, all] of lots) { g.fillStyle = c; g.beginPath(); for (const p of all) { p.forEach((q, i) => g[i ? "lineTo" : "moveTo"](...q)); g.closePath(); } g.fill(); }
  };
  const draw = (a, b, high) => {
    g.lineJoin = "round"; g.lineCap = "round"; g.lineWidth = W; g.strokeStyle = ink.dark;
    g.save();
    if (shadow) { g.shadowColor = shadow; g.shadowBlur = W * (high ? 0.36 : 0.45) * scale; g.shadowOffsetY = W * (high ? 0.1 : 0.26) * scale; }
    trace(a, b, 0); g.stroke();
    g.restore();
    mantle(a, b);
    // Round: dark at both edges, and light from above, whichever way the rope runs.
    const lit = (i) => across[i][1] * 0.8 + across[i][0] * 0.6;
    g.lineCap = "butt";
    for (const [off, w, c, turns] of [[0.455, 0.09, "rgba(20,10,50,.32)"], [-0.455, 0.09, "rgba(20,10,50,.32)"], [0.34, 0.3, "rgba(20,10,50,.2)", 1], [-0.2, 0.26, "rgba(255,255,255,.15)", 1], [-0.23, 0.08, "rgba(255,255,255,.24)", 1]]) {
      trace(a, b, turns ? (i) => off * W * lit(i) : off * W); g.strokeStyle = c; g.lineWidth = w * W; g.stroke();
    }
  };
  g.save();
  draw(0, n - 1, false);
  const all = crossings(path), step = far[n - 1] / (n - 1), seen = all.flatMap(([i, j], c) => [[i, c], [j, c]]).sort((p, q) => p[0] - q[0]);
  const done = new Set();
  seen.forEach(([i, c], k) => {
    if (k % 2 !== over || done.has(c)) return;
    done.add(c);
    const j = all[c][0] === i ? all[c][1] : all[c][0], r = Math.ceil((W * 1.7) / step), one = (k) => Math.max(0, Math.min(n - 1, k));
    // Only on the strand below, so that nothing of the piece on top is drawn twice beside it.
    g.save(); outline(one(j - r), one(j + r), W / 2 + 0.6); g.clip(); draw(one(i - r * 2), one(i + r * 2), true); g.restore();
  });
  g.restore();
}

/** A straight rope that reaches from `x` to `X`, cut off at its beginning. */
export function straight(g, x, X, y, o) {
  g.save(); g.beginPath(); g.rect(x, y - o.width * 2, 1e4, o.width * 4); g.clip();
  rope(g, even([[x - o.width, y], [X - o.width / 2, y]], 3), o); g.restore();
}

/** The end of a rope: tape around it. */
export function tape(g, path, W, c, last = true) {
  const e = last ? path.at(-1) : path[0], b = last ? path[Math.max(0, path.length - 8)] : path[Math.min(path.length - 1, 7)];
  g.save(); g.translate(...e); g.rotate(Math.atan2(e[1] - b[1], e[0] - b[0])); g.fillStyle = c;
  g.beginPath(); g.roundRect(-W * 0.55, -W * 0.54, W * 1.1, W * 1.08, W * 0.2); g.fill();
  g.fillStyle = "rgba(255,255,255,.2)"; g.fillRect(-W * 0.55, -W * 0.34, W * 1.05, W * 0.16); g.restore();
}

// ----- Moving -----

/** A chain of points that keep their distance. `home`: where each wants to be, or null. */
export class Chain {
  constructor(points, { pull = 0, fall = 0, slow = 0.86, stiff = 0 } = {}) {
    Object.assign(this, { pull, fall, slow, stiff });
    this.p = points.map((p) => [...p]); this.old = points.map((p) => [...p]); this.home = pull ? points.map((p) => [...p]) : null;
    this.fixed = new Map(); // a point that something holds, and where
    this.gap = points.slice(1).map((p, i) => Math.hypot(p[0] - points[i][0], p[1] - points[i][1]));
    this.ground = Infinity;
  }

  /** One sixtieth of a second. Gives how much it moved. */
  step() {
    const { p, old, home, gap, stiff } = this, n = p.length;
    let most = 0;
    for (let i = 0; i < n; i++) {
      const vx = (p[i][0] - old[i][0]) * this.slow, vy = (p[i][1] - old[i][1]) * this.slow;
      old[i][0] = p[i][0]; old[i][1] = p[i][1];
      p[i][0] += vx + (home ? (home[i][0] - p[i][0]) * this.pull : 0);
      p[i][1] += vy + this.fall + (home ? (home[i][1] - p[i][1]) * this.pull : 0);
    }
    for (let round = 0; round < 12; round++) {
      for (const [i, to] of this.fixed) { p[i][0] = to[0]; p[i][1] = to[1]; }
      const link = (i, j, rest, k) => {
        const dx = p[j][0] - p[i][0], dy = p[j][1] - p[i][1], d = Math.hypot(dx, dy) || 1e-6, f = ((d - rest) / d) * k, a = this.fixed.has(i) ? 0 : this.fixed.has(j) ? 1 : 0.5, b = this.fixed.has(j) ? 0 : 1 - a;
        p[i][0] += dx * f * a; p[i][1] += dy * f * a; p[j][0] -= dx * f * b; p[j][1] -= dy * f * b;
      };
      for (let i = 0; i < n - 1; i++) link(i, i + 1, gap[i], 1);
      // No bend sharper than the rope allows: points further along may not come closer than this.
      if (stiff) for (let k = 2; k <= 4; k++) for (let i = 0; i + k < n; i++) { const least = Math.min(gap[i] * k * 0.97, stiff * 2 * Math.sin(Math.min(1.5, (gap[i] * k) / (2 * stiff)))); if (Math.hypot(p[i + k][0] - p[i][0], p[i + k][1] - p[i][1]) < least) link(i, i + k, least, 0.5); }
      for (let i = 0; i < n; i++) if (p[i][1] > this.ground) { p[i][1] = this.ground; old[i][0] += (p[i][0] - old[i][0]) * 0.4; }
    }
    for (let i = 0; i < n; i++) most = Math.max(most, Math.abs(p[i][0] - old[i][0]), Math.abs(p[i][1] - old[i][1]));
    return most;
  }
}

/** Calls `frame(t)` for each picture, with the seconds since the start, until it gives false. Ends what ran in `slot` before. */
export function play(slot, frame) {
  cancelAnimationFrame(slot.running);
  let start;
  const next = (now) => { start ??= now; slot.running = frame((now - start) / 1000) === false ? 0 : requestAnimationFrame(next); };
  slot.running = requestAnimationFrame(next);
}
