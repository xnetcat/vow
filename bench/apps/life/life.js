// Game of Life on a 512x512 grid that wraps around, for 200 generations.
// Prints the population every 40 generations and a checksum of the last grid.
// The optional argument is the number of generations (the harness uses it to check the
// reduced Python run).
"use strict";
const N = 512, CELLS = N * N;

// The new value of the cell in column x of row m (rows u above, d below), whose
// neighbours are in columns l and r.
function cell(g, u, m, d, l, x, r) {
  const n = g[u + l] + g[u + x] + g[u + r] + g[m + l] + g[m + r] + g[d + l] + g[d + x] + g[d + r];
  return n === 3 ? 1 : n === 2 ? g[m + x] : 0;
}

function step(g, h) {
  for (let y = 0; y < N; y++) {
    const u = (y === 0 ? N - 1 : y - 1) * N;
    const m = y * N;
    const d = (y === N - 1 ? 0 : y + 1) * N;
    h[m] = cell(g, u, m, d, N - 1, 0, 1);
    h[m + N - 1] = cell(g, u, m, d, N - 2, N - 1, 0);
    for (let x = 1; x < N - 1; x++) h[m + x] = cell(g, u, m, d, x - 1, x, x + 1);
  }
}

function main() {
  let g = new Uint8Array(CELLS), h = new Uint8Array(CELLS);
  let x = 42;
  for (let i = 0; i < CELLS; i++) {
    x = (x * 1366 + 150889) % 714025;
    g[i] = x < 200000 ? 1 : 0;
  }
  for (let t = 1, last = Number(process.argv[2] ?? 200); t <= last; t++) {
    step(g, h);
    [g, h] = [h, g];
    if (t % 40 === 0) {
      let n = 0;
      for (let i = 0; i < CELLS; i++) n += g[i];
      console.log(String(n));
    }
  }
  let sum = 7;
  for (let i = 0; i < CELLS; i++) sum = (sum * 31 + g[i]) % 1000003;
  console.log(String(sum));
}
main();
