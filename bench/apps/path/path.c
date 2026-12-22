// Shortest paths on a 1500x1500 grid from its first cell (Dijkstra, binary heap).
// Entering a cell costs 1 to 9. A cell can be in the heap several times; stale entries
// are skipped when they come out.
// Prints four distances, the largest distance and a checksum of all of them.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { W = 1500, CELLS = W * W, HEAP = 4 * CELLS + 1 };

typedef struct {
  int64_t d;
  int64_t v;
} Entry;

static void push(Entry *h, size_t n, Entry e) {
  size_t i = n;
  while (i > 0) {
    size_t up = (i - 1) / 2;
    if (e.d >= h[up].d) break;
    h[i] = h[up];
    i = up;
  }
  h[i] = e;
}

// Removes the first entry; n is the number of entries left, so the last one is at n.
static void pop(Entry *h, size_t n) {
  Entry e = h[n];
  size_t i = 0;
  for (;;) {
    size_t l = i + i + 1;
    if (l >= n) break;
    if (l + 1 < n && h[l + 1].d < h[l].d) l++;
    if (h[l].d >= e.d) break;
    h[i] = h[l];
    i = l;
  }
  h[i] = e;
}

int main(void) {
  uint8_t *cost = malloc(CELLS);
  int64_t *dist = malloc(CELLS * sizeof *dist);
  Entry *heap = malloc(HEAP * sizeof *heap);
  if (!cost || !dist || !heap) return 1;
  int64_t x = 3;
  for (int i = 0; i < CELLS; i++) {
    x = (x * 1366 + 150889) % 714025;
    cost[i] = (uint8_t)(1 + x / 11 % 9);
    dist[i] = 1000000000;
  }
  dist[0] = 0;
  heap[0] = (Entry){0, 0};
  size_t n = 1;
  int64_t settled = 0;

#define RELAX(to)                        \
  do {                                   \
    int64_t u = (to);                    \
    int64_t nd = top.d + cost[u];        \
    if (nd < dist[u]) {                  \
      dist[u] = nd;                      \
      push(heap, n++, (Entry){nd, u});   \
    }                                    \
  } while (0)

  while (settled < CELLS && n > 0) {
    Entry top = heap[0];
    pop(heap, --n);
    int64_t v = top.v;
    if (dist[v] < top.d) continue;
    int64_t col = v % W;
    if (col > 0) RELAX(v - 1);
    if (col < W - 1) RELAX(v + 1);
    if (v >= W) RELAX(v - W);
    if (v < CELLS - W) RELAX(v + W);
    settled++;
  }

  printf("%lld\n%lld\n%lld\n%lld\n", (long long)dist[1499], (long long)dist[1125750],
         (long long)dist[2248500], (long long)dist[2249999]);
  int64_t max = 0, h = 7;
  for (int i = 0; i < CELLS; i++) {
    int64_t d = dist[i];
    if (max < d) max = d;
    h = (h * 31 + d) % 1000003;
  }
  printf("%lld\n%lld\n", (long long)max, (long long)h);
  free(cost);
  free(dist);
  free(heap);
  return 0;
}
