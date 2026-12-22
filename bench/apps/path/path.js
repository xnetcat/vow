// Shortest paths on a 1500x1500 grid from its first cell (Dijkstra, binary heap).
// Entering a cell costs 1 to 9. A cell can be in the heap several times; stale entries
// are skipped when they come out.
// Prints four distances, the largest distance and a checksum of all of them.
"use strict";
const W = 1500, CELLS = W * W, HEAP = 4 * CELLS + 1;

// An entry is a distance and a cell number, kept in two parallel arrays.
const heapD = new Int32Array(HEAP), heapV = new Int32Array(HEAP);

function push(n, d, v) {
  let i = n;
  while (i > 0) {
    const up = (i - 1) >> 1;
    if (d >= heapD[up]) break;
    heapD[i] = heapD[up];
    heapV[i] = heapV[up];
    i = up;
  }
  heapD[i] = d;
  heapV[i] = v;
}

// Removes the first entry; n is the number of entries left, so the last one is at n.
function pop(n) {
  const d = heapD[n], v = heapV[n];
  let i = 0;
  for (;;) {
    let l = i + i + 1;
    if (l >= n) break;
    if (l + 1 < n && heapD[l + 1] < heapD[l]) l++;
    if (heapD[l] >= d) break;
    heapD[i] = heapD[l];
    heapV[i] = heapV[l];
    i = l;
  }
  heapD[i] = d;
  heapV[i] = v;
}

function main() {
  const cost = new Uint8Array(CELLS);
  const dist = new Int32Array(CELLS);
  let x = 3;
  for (let i = 0; i < CELLS; i++) {
    x = (x * 1366 + 150889) % 714025;
    cost[i] = 1 + (Math.trunc(x / 11) % 9);
    dist[i] = 1000000000;
  }
  dist[0] = 0;
  let n = 1; // the zeroed first entry: distance 0, cell 0
  let settled = 0;

  const relax = (d, u) => {
    const nd = d + cost[u];
    if (nd < dist[u]) {
      dist[u] = nd;
      push(n++, nd, u);
    }
  };

  while (settled < CELLS && n > 0) {
    const d = heapD[0], v = heapV[0];
    pop(--n);
    if (dist[v] < d) continue;
    const col = v % W;
    if (col > 0) relax(d, v - 1);
    if (col < W - 1) relax(d, v + 1);
    if (v >= W) relax(d, v - W);
    if (v < CELLS - W) relax(d, v + W);
    settled++;
  }

  console.log(`${dist[1499]}\n${dist[1125750]}\n${dist[2248500]}\n${dist[2249999]}`);
  let max = 0, h = 7;
  for (let i = 0; i < CELLS; i++) {
    const d = dist[i];
    if (max < d) max = d;
    h = (h * 31 + d) % 1000003;
  }
  console.log(`${max}\n${h}`);
}
main();
