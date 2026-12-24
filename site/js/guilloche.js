// Line work as on banknotes: a seal computed from 32 bytes, a braided frame and an underprint.
// Everything here is drawn from formulas; there are no pictures.
// SPDX-License-Identifier: 0BSD

const TAU = Math.PI * 2;
const lerp = (a, b, t) => a + (b - a) * t;
const ease = (t) => (t < 0.5 ? 4 * t * t * t : 1 - (-2 * t + 2) ** 3 / 2);

export const calm = () => matchMedia("(prefers-reduced-motion: reduce)").matches;

function hex(text) {
  const m = /^#(..)(..)(..)$/.exec(text.trim());
  return m ? [1, 2, 3].map((i) => parseInt(m[i], 16)) : [0, 0, 0];
}
const mix = (a, b, t) => a.map((v, i) => Math.round(lerp(v, b[i], t)));
const rgb = (c, alpha = 1) => `rgb(${c[0]} ${c[1]} ${c[2]} / ${alpha})`;

export function inks(el = document.documentElement) {
  const s = getComputedStyle(el);
  const get = (n) => hex(s.getPropertyValue(n));
  return { ink: get("--ink"), kept: get("--kept"), deep: get("--deep"), broken: get("--broken"), uv: s.getPropertyValue("--blend").trim() };
}

function fit(canvas) {
  const dpr = Math.min(devicePixelRatio || 1, 2.5);
  const { clientWidth: w, clientHeight: h } = canvas;
  if (canvas.width !== Math.round(w * dpr) || canvas.height !== Math.round(h * dpr)) {
    canvas.width = Math.round(w * dpr);
    canvas.height = Math.round(h * dpr);
  }
  const g = canvas.getContext("2d");
  g.setTransform(dpr, 0, 0, dpr, 0, 0);
  g.clearRect(0, 0, w, h);
  return { g, w, h };
}

// ---- The seal ------------------------------------------------------------------------------

const STEPS = 720;
// Rings from the middle outwards: the edges of each, as shares of the radius, and how many lines it may have.
const RINGS = [
  { from: 0.3, to: 0.47, lines: [7, 11], lobes: [10, 22] },
  { from: 0.41, to: 0.66, lines: [10, 16], lobes: [6, 14] },
  { from: 0.62, to: 0.8, lines: [6, 10], lobes: [24, 44] },
  { from: 0.74, to: 0.97, lines: [9, 14], lobes: [12, 30] },
];

// What 32 bytes say about each ring. Whole numbers of lobes, so that every line closes.
function plan(bytes) {
  const at = (i) => bytes[i % bytes.length];
  const pick = (b, [lo, hi]) => lo + (b % (hi - lo + 1));
  return RINGS.map((ring, j) => {
    const b = j * 8;
    const petals = pick(at(b), [3, 9]) * 2;
    return {
      ...ring,
      lines: pick(at(b + 1), ring.lines),
      lobes: pick(at(b + 2), ring.lobes),
      petals,
      swell: 0.12 + (at(b + 3) / 255) * 0.36,
      second: 1 + (at(b + 4) % 3),
      share: 0.1 + (at(b + 5) / 255) * 0.32,
      turn: (at(b + 6) / 255) * TAU,
      lean: ((at(b + 7) / 255) * 2 - 1) * 0.6,
    };
  });
}

// The distance from the middle of line `k` of `n` at angle `a`.
function radius(p, k, n, a) {
  const phase = (k / n) * TAU;
  const mid = (p.from + p.to) / 2;
  const half = (p.to - p.from) / 2;
  const envelope = 1 - p.swell * (0.5 + 0.5 * Math.cos(p.petals * a + p.turn));
  const wave = (1 - p.share) * Math.cos(p.lobes * a + phase) + p.share * Math.cos(p.lobes * p.second * a - phase * 2 + p.turn);
  return mid + half * envelope * wave;
}

export class Seal {
  constructor(canvas) {
    this.canvas = canvas;
    this.now = plan(new Uint8Array(32));
    this.old = this.now;
    this.morph = 1;
    this.engraved = 0;
    this.torn = 0;
    this.speed = 0;
    this.goal = 0;
    this.tilt = [0, 0];
    this.lean = [0, 0];
    this.running = false;
    this.last = 0;
    new ResizeObserver(() => this.wake()).observe(canvas);
    addEventListener("vow-lamp", () => this.wake());
    canvas.parentElement.addEventListener("pointermove", (e) => {
      if (calm()) return;
      const r = canvas.getBoundingClientRect();
      this.tilt = [((e.clientX - r.left) / r.width - 0.5) * 2, ((e.clientY - r.top) / r.height - 0.5) * 2];
      this.wake();
    });
    canvas.parentElement.addEventListener("pointerleave", () => {
      this.tilt = [0, 0];
      this.wake();
    });
  }

  // `bytes` is the hash of the program; `kept` whether its proofs hold.
  set(bytes, kept) {
    const same = this.bytes && bytes.every((b, i) => b === this.bytes[i]);
    if (!same) {
      this.old = this.now;
      this.now = plan(bytes);
      this.morph = this.bytes ? 0 : 1;
      this.bytes = bytes;
    }
    this.goal = kept ? 0 : 1;
    if (calm()) {
      this.morph = this.engraved = 1;
      this.torn = this.goal;
    }
    this.wake();
  }

  wake() {
    if (this.running) return;
    this.running = true;
    this.last = performance.now();
    requestAnimationFrame((t) => this.frame(t));
  }

  frame(t) {
    const dt = Math.min(0.05, Math.max(0, (t - this.last) / 1000));
    this.last = t;
    this.engraved = Math.min(1, this.engraved + dt / 2.1);
    this.morph = Math.min(1, this.morph + dt / 0.9);
    // A spring, a little loose on the way out.
    this.speed += ((this.goal - this.torn) * 130 - this.speed * (this.goal ? 13 : 20)) * dt;
    this.torn += this.speed * dt;
    const still = Math.abs(this.speed) < 0.002 && Math.abs(this.goal - this.torn) < 0.002;
    if (still) this.torn = this.goal;
    this.lean = this.lean.map((v, i) => lerp(v, this.tilt[i], 1 - Math.exp(-dt * 7)));
    const level = this.lean.every((v, i) => Math.abs(v - this.tilt[i]) < 0.003);
    this.draw();
    this.running = !(still && level && this.engraved === 1 && this.morph === 1);
    if (this.running) requestAnimationFrame((n) => this.frame(n));
  }

  draw() {
    const { g, w, h } = fit(this.canvas);
    const R = Math.min(w, h) / 2 - 26;
    if (R < 20) return;
    const c = inks(this.canvas);
    g.globalCompositeOperation = c.uv || "multiply";
    const torn = Math.max(-0.06, this.torn);
    if (torn > 0.004) {
      for (const side of [-1, 1]) {
        g.save();
        g.translate(w / 2, h / 2);
        // The halves part along a line that leans, and one of them sinks.
        g.rotate(-0.5);
        g.translate(side * torn * R * 0.045, side * torn * R * 0.03);
        g.rotate(side * torn * 0.035);
        g.beginPath();
        this.edge(g, R, side);
        g.clip();
        g.rotate(0.5);
        this.rings(g, R, c, torn);
        g.restore();
      }
    } else {
      g.save();
      g.translate(w / 2, h / 2);
      this.rings(g, R, c, Math.max(0, torn));
      g.restore();
    }
  }

  // One half of the plane, with a torn edge that both halves share.
  edge(g, R, side) {
    const out = R * 1.6;
    g.moveTo(side * out, -out);
    for (let i = 0; i <= 44; i++) {
      const y = lerp(-out, out, i / 44);
      const b = this.bytes ? this.bytes[i % 32] : 0;
      const x = Math.sin(i * 0.33) * R * 0.05 + ((b / 255) * 2 - 1) * R * 0.045;
      g.lineTo(x, y);
    }
    g.lineTo(side * out, out);
    g.closePath();
  }

  rings(g, R, c, torn) {
    const t = Math.min(1, Math.max(0, torn));
    const m = ease(this.morph);
    const [lx, ly] = this.lean;
    const a0 = -0.7 + lx * 0.9;
    const dx = Math.cos(a0) * R;
    const dy = Math.sin(a0) * R + ly * R * 0.4;
    const inkA = mix(c.kept, c.broken, t);
    const inkB = mix(c.deep, mix(c.broken, c.ink, 0.55), t);
    this.now.forEach((p, j) => {
      const q = this.old[j];
      // A small seal has room for fewer lines.
      const share = Math.min(1, 0.36 + R / 300);
      const n = Math.max(3, Math.round((m < 1 ? Math.max(p.lines, q.lines) : p.lines) * share));
      const grad = g.createLinearGradient(-dx, -dy, dx, dy);
      const [first, second] = j % 2 ? [inkB, inkA] : [inkA, inkB];
      grad.addColorStop(0.1, rgb(first));
      grad.addColorStop(0.9, rgb(second));
      // Each plate engraves after the one inside of it.
      const part = Math.min(1, Math.max(0, this.engraved * 1.75 - j * 0.25));
      if (part <= 0) return;
      const steps = Math.ceil(STEPS * ease(part));
      g.save();
      // The plates no longer lie on top of each other when it is broken; a little when it is tilted.
      const off = [0.6, -1, 0.8, -0.5][j];
      g.translate(off * (t * R * 0.022 + lx * R * 0.006), off * (t * R * -0.016 + ly * R * 0.006));
      g.rotate(p.turn / 9 + off * t * 0.05 + lx * 0.012 * (j - 1.5));
      g.strokeStyle = grad;
      g.lineWidth = Math.max(0.55, R / 420);
      g.beginPath();
      for (let k = 0; k < n; k++) {
        const start = (k / n) * TAU;
        for (let i = 0; i <= steps; i++) {
          const a = start + (i / STEPS) * TAU;
          let r = m >= 1 ? radius(p, k, n, a) : lerp(radius(q, k, n, a), radius(p, k, n, a), m);
          if (t > 0) r += t * 0.012 * Math.sin(a * 37 + k * 5) * Math.sin(a * 3 + j);
          const x = Math.cos(a) * r * R;
          const y = Math.sin(a) * r * R;
          i ? g.lineTo(x, y) : g.moveTo(x, y);
        }
      }
      g.stroke();
      g.restore();
    });
  }
}

// ---- The frame -----------------------------------------------------------------------------

// The outline of a sheet: a rounded rectangle and, if `disc` stands on its upper edge, the disc too, joined by
// two small curves. Clockwise from the upper left corner. An arc's `out` is -1 where the sheet is hollow.
function outline(W, H, r, disc, f) {
  const line = (x0, y0, x1, y1) => ({ x0, y0, x1, y1, length: Math.hypot(x1 - x0, y1 - y0) });
  const arc = (cx, cy, r, a0, a1, out = 1) => ({ cx, cy, r, a0, a1, out, length: Math.abs(a1 - a0) * r });
  const top = [];
  if (disc) {
    const { x, y, R } = disc;
    const dx = Math.sqrt((R + f) ** 2 - (y + f) ** 2);
    const b = Math.atan2(y + f, dx);
    top.push(line(r, 0, x - dx, 0), arc(x - dx, -f, f, Math.PI / 2, b, -1), arc(x, y, R, b + Math.PI, TAU - b));
    top.push(arc(x + dx, -f, f, Math.PI - b, Math.PI / 2, -1), line(x + dx, 0, W - r, 0));
  } else top.push(line(r, 0, W - r, 0));
  const q = Math.PI / 2;
  return [
    ...top, arc(W - r, r, r, -q, 0), line(W, r, W, H - r), arc(W - r, H - r, r, 0, q), line(W - r, H, r, H),
    arc(r, H - r, r, q, 2 * q), line(0, H - r, 0, r), arc(r, r, r, 2 * q, 3 * q),
  ];
}

// The sheet under a certificate with a braid of `lines` lines along its edge. `seal`, if given, is an element that
// stands on the upper edge: the sheet and the braid go around it.
export function frame(canvas, { seal, width = 15, wave = 46, lines = 7, corner = 30 } = {}) {
  const sheet = canvas.parentElement;
  const draw = () => {
    const box = sheet.getBoundingClientRect();
    const pad = width / 2 + 3;
    let disc = null;
    if (seal) {
      const s = seal.getBoundingClientRect();
      disc = { x: s.left + s.width / 2 - box.left, y: s.top + s.height / 2 - box.top, R: s.width / 2 + 10 };
    }
    const rise = disc ? Math.max(0, disc.R - disc.y) : 0;
    Object.assign(canvas.style, { left: `${-pad}px`, top: `${-pad - rise}px`, width: `${box.width + 2 * pad}px`, height: `${box.height + rise + 2 * pad}px` });
    const { g, w, h } = fit(canvas);
    const c = inks(canvas);
    if (box.width < 80 || box.height < 80) return;
    const bend = Math.min(corner, box.width / 16);
    // The small curves between disc and edge: as wide as fits in front of the corner.
    let join = 26;
    const room = disc && box.width - bend - disc.x;
    while (disc && join > 4 && Math.sqrt((disc.R + join) ** 2 - (disc.y + join) ** 2) > room - 2) join -= 1;
    const parts = outline(box.width, box.height, bend, disc, join);
    g.translate(pad, pad + rise);
    g.beginPath();
    for (const p of parts) p.r ? g.arc(p.cx, p.cy, p.r, p.a0, p.a1, p.a1 < p.a0) : g.lineTo(p.x1, p.y1);
    g.closePath();
    g.fillStyle = rgb(hex(getComputedStyle(canvas).getPropertyValue("--sheet")));
    g.fill();

    const length = parts.reduce((n, p) => n + p.length, 0);
    const count = Math.round(length / wave);
    // Points along the edge with the direction outwards, once; every line of the braid uses them.
    const points = [];
    let done = 0;
    for (const p of parts) {
      const n = Math.max(1, Math.ceil(p.length / 2.5));
      for (let i = 0; i < n; i++) {
        const t = i / n;
        const s = done + t * p.length;
        if (p.r) {
          const a = lerp(p.a0, p.a1, t);
          const [x, y] = [Math.cos(a), Math.sin(a)];
          points.push([p.cx + x * p.r, p.cy + y * p.r, x * p.out, y * p.out, s]);
        } else {
          const [x, y] = [(p.x1 - p.x0) / p.length, (p.y1 - p.y0) / p.length];
          points.push([lerp(p.x0, p.x1, t), lerp(p.y0, p.y1, t), y, -x, s]);
        }
      }
      done += p.length;
    }
    const broken = canvas.dataset.state === "broken";
    const grad = g.createLinearGradient(0, -rise, w, h - rise);
    const [one, two] = broken ? [c.broken, mix(c.broken, c.ink, 0.5)] : [c.kept, c.deep];
    [one, two, one].forEach((v, i) => grad.addColorStop(i / 2, rgb(v)));
    g.strokeStyle = grad;
    g.lineWidth = 0.75;
    g.beginPath();
    for (let k = 0; k < lines; k++) {
      const phase = (k / lines) * TAU;
      points.forEach(([x, y, nx, ny, s], i) => {
        const a = (s / length) * count * TAU;
        const d = (width / 2) * (0.72 * Math.cos(a + phase) + 0.28 * Math.cos(3 * a - phase));
        i ? g.lineTo(x + nx * d, y + ny * d) : g.moveTo(x + nx * d, y + ny * d);
      });
      g.closePath();
    }
    g.stroke();
  };
  new ResizeObserver(draw).observe(sheet);
  if (seal) new ResizeObserver(draw).observe(seal);
  addEventListener("vow-lamp", draw);
  draw();
  return draw;
}

// ---- The underprint ------------------------------------------------------------------------

// Waves of two families that cross, pale, behind the first screen.
export function underprint(canvas) {
  const draw = () => {
    const { g, w, h } = fit(canvas);
    const c = inks(canvas);
    const grad = g.createLinearGradient(0, 0, w, h * 0.3);
    grad.addColorStop(0, rgb(c.kept));
    grad.addColorStop(0.55, rgb(c.deep));
    grad.addColorStop(1, rgb(c.kept));
    g.strokeStyle = grad;
    g.lineWidth = 0.7;
    const lines = Math.round(h / 9);
    for (const [dir, share] of [[1, 1], [-1, 0.8]]) {
      g.beginPath();
      for (let k = -12; k < lines + 12; k++) {
        const y0 = k * 9;
        for (let x = 0; x <= w; x += 6) {
          const u = x / 1440;
          const swell = 26 + 22 * Math.sin(u * 4.1 + dir);
          const y = y0 + share * dir * swell * Math.sin(u * 13 + k * 0.045 * dir) + 9 * Math.sin(u * 41 + k * 0.12);
          x ? g.lineTo(x, y) : g.moveTo(x, y);
        }
      }
      g.stroke();
    }
    if (c.uv !== "screen") return;
    // Paper for banknotes has short fibres in it that only show under the lamp.
    let seed = 7;
    const next = () => ((seed = (seed * 48271) % 2147483647) / 2147483647);
    g.lineWidth = 1.6;
    g.lineCap = "round";
    for (let i = 0; i < (w * h) / 26000; i++) {
      const [x, y, a, bend] = [next() * w, next() * h, next() * TAU, (next() - 0.5) * 26];
      const [dx, dy] = [Math.cos(a) * 13, Math.sin(a) * 13];
      g.strokeStyle = rgb([c.kept, c.deep, c.broken][i % 3]);
      g.beginPath();
      g.moveTo(x - dx, y - dy);
      g.quadraticCurveTo(x - dy * (bend / 13), y + dx * (bend / 13), x + dx, y + dy);
      g.stroke();
    }
  };
  new ResizeObserver(draw).observe(canvas);
  addEventListener("vow-lamp", draw);
  draw();
}

// ---- A braid from side to side -------------------------------------------------------------

export function braid(canvas, { wave = 46, lines = 7 } = {}) {
  const draw = () => {
    const { g, w, h } = fit(canvas);
    const c = inks(canvas);
    const grad = g.createLinearGradient(0, 0, w, 0);
    [c.kept, c.deep, c.kept].forEach((v, i) => grad.addColorStop(i / 2, rgb(v)));
    g.strokeStyle = grad;
    g.lineWidth = 0.75;
    g.beginPath();
    for (let k = 0; k < lines; k++) {
      const phase = (k / lines) * TAU;
      for (let x = 0; x <= w + 2; x += 2) {
        const a = (x / wave) * TAU;
        const y = h / 2 + (h / 2 - 1) * (0.72 * Math.cos(a + phase) + 0.28 * Math.cos(3 * a - phase));
        x ? g.lineTo(x, y) : g.moveTo(x, y);
      }
    }
    g.stroke();
  };
  new ResizeObserver(draw).observe(canvas);
  addEventListener("vow-lamp", draw);
}
