// The Mandelbrot set on 1600x1000 points, with at most 200 iterations.
// Prints how many points are in the set, the sum of all iteration counts, and a checksum
// of them.
// The optional argument is the number of rows (the harness uses it to check the reduced
// Python run).
"use strict";
const WIDTH = 1600, LIMIT = 200;

// How many steps of z = z^2 + c stay within a distance of 2, at most LIMIT.
function iterations(cx, cy) {
  let x = 0, y = 0, xx = 0, yy = 0, n = 0;
  for (; n < LIMIT; n++) {
    y = 2 * x * y + cy;
    x = xx - yy + cx;
    xx = x * x;
    yy = y * y;
    if (xx + yy > 4) break;
  }
  return n;
}

function main() {
  let inside = 0, sum = 0, hash = 7;
  for (let row = 0, rows = Number(process.argv[2] ?? 1000); row < rows; row++) {
    const cy = row / 400 - 1.25;
    for (let col = 0; col < WIDTH; col++) {
      const n = iterations(col / 500 - 2.2, cy);
      if (n === LIMIT) inside++;
      sum += n;
      hash = (hash * 31 + n) % 1000003;
    }
  }
  console.log(`${inside}\n${sum}\n${hash}`);
}
main();
