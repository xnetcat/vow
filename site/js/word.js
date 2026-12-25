// The word "vow", written with one rope. SPDX-License-Identifier: 0BSD
import { arc, bend } from "./rope.js";

const UP = -Math.PI / 2;
/** Its size in widths of the rope, without the ends that lead away from it: the height of the letters and the whole width. */
export const TALL = 6.4, WIDE = 32.4;

/** The path in a rope of the width `W`, with the top left of the `v` at `x`, `y`. The ends go on to `left` and `right`. */
export function word(W, x, y, left, right, step = 3) {
  const R = 1.3; // no bend is sharper than this many widths
  const lean = 0.36, o = 14.1, r = 2.75;
  const at = (...all) => all.map(([a, b, q = 0]) => [x + a * W, y + b * W, q * W]);
  const low = TALL + 2.35, side = (h) => h * Math.tan(lean);
  const v = side(low) , w0 = 19.7;
  return bend([
    [left, y + 0.25 * W],
    ...at([0.1, 0.1, 1.5], [v + 0.1, low, R], [2 * v + 0.1, -0.1, 1.45]),
    ...at([o - 1.3, 0.95]).map(([a, b]) => [a, b, 2 * W]),
    ...arc(x + o * W, y + (TALL - r) * W, r * W, UP + 0.42, UP + TAU_ - 0.42),
    ...at([o + 1.3, 0.95, 2], [w0, -0.1, 1.45], [w0 + v, low, R], [w0 + v + side(low - 1.1), 1.1, R], [w0 + v + 2 * side(low - 1.1), low, R], [w0 + 2 * v + 2 * side(low - 1.1) + 0.4, -0.2, 1.5]),
    [right, y + 0.6 * W],
  ], step);
}
const TAU_ = Math.PI * 2;
