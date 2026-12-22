// Shortest paths on a 1500x1500 grid from its first cell (Dijkstra, binary heap; tuned port).
// Entering a cell costs 1 to 9. A cell can be in the heap several times; stale entries
// are skipped when they come out.
// Prints four distances, the largest distance and a checksum of all of them.
//
// Tuned: a heap entry is one 64-bit number, the distance above the cell, half the size of
// the plain port's; the smaller child is chosen without a branch (the plain port's branch is
// mispredicted about four times per entry removed); distances have 32 bits.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { W = 1500, CELLS = W * W, HEAP = 4 * CELLS + 1 };

typedef uint64_t Entry;

static inline void push(Entry *h, uint32_t n, Entry e) {
  uint32_t i = n;
  while (i > 0) {
    uint32_t up = (i - 1) / 2;
    if (e >= h[up]) break;
    h[i] = h[up];
    i = up;
  }
  h[i] = e;
}

// Removes the first entry; n is the number of entries left, so the last one is at n.
static inline void pop(Entry *h, uint32_t n) {
  Entry e = h[n];
  uint32_t i = 0, l;
  while ((l = 2 * i + 1) + 1 < n) {
    l += h[l + 1] < h[l];
    if (h[l] >= e) {
      h[i] = e;
      return;
    }
    h[i] = h[l];
    i = l;
  }
  // The last entry can be an only child.
  if (l < n && h[l] < e) {
    h[i] = h[l];
    i = l;
  }
  h[i] = e;
}

int main(void) {
  uint8_t *cost = malloc(CELLS);
  uint32_t *dist = malloc(CELLS * sizeof *dist);
  Entry *heap = malloc(HEAP * sizeof *heap);
  if (!cost || !dist || !heap) return 1;
  uint32_t x = 3;
  for (int i = 0; i < CELLS; i++) {
    x = (x * 1366 + 150889) % 714025;
    cost[i] = (uint8_t)(1 + x / 11 % 9);
    dist[i] = 1000000000;
  }
  dist[0] = 0;
  heap[0] = 0;
  uint32_t n = 1, settled = 0;

#define RELAX(to)                           \
  do {                                      \
    uint32_t u = (to);                      \
    uint32_t nd = d + cost[u];              \
    if (nd < dist[u]) {                     \
      dist[u] = nd;                         \
      push(heap, n++, (Entry)nd << 32 | u); \
    }                                       \
  } while (0)

  while (settled < CELLS && n > 0) {
    uint32_t d = (uint32_t)(heap[0] >> 32), v = (uint32_t)heap[0];
    pop(heap, --n);
    if (dist[v] < d) continue;
    uint32_t col = v % W;
    if (col > 0) RELAX(v - 1);
    if (col < W - 1) RELAX(v + 1);
    if (v >= W) RELAX(v - W);
    if (v < CELLS - W) RELAX(v + W);
    settled++;
  }

  printf("%u\n%u\n%u\n%u\n", dist[1499], dist[1125750], dist[2248500], dist[2249999]);
  uint32_t max = 0, h = 7;
  for (int i = 0; i < CELLS; i++) {
    uint32_t d = dist[i];
    if (max < d) max = d;
    h = (h * 31 + d) % 1000003;
  }
  printf("%u\n%u\n", max, h);
  free(cost);
  free(dist);
  free(heap);
  return 0;
}
