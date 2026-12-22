// Game of Life on a 512x512 grid that wraps around, for 200 generations.
// Prints the population every 40 generations and a checksum of the last grid.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { N = 512, CELLS = N * N };

// The new value of the cell in column x of row m (rows u above, d below), whose
// neighbours are in columns l and r.
static inline uint8_t cell(const uint8_t *g, int u, int m, int d, int l, int x, int r) {
  int n = g[u + l] + g[u + x] + g[u + r] + g[m + l] + g[m + r] + g[d + l] + g[d + x] + g[d + r];
  return n == 3 ? 1 : n == 2 ? g[m + x] : 0;
}

static void step(const uint8_t *g, uint8_t *h) {
  for (int y = 0; y < N; y++) {
    int u = (y == 0 ? N - 1 : y - 1) * N;
    int m = y * N;
    int d = (y == N - 1 ? 0 : y + 1) * N;
    h[m] = cell(g, u, m, d, N - 1, 0, 1);
    h[m + N - 1] = cell(g, u, m, d, N - 2, N - 1, 0);
    for (int x = 1; x < N - 1; x++) h[m + x] = cell(g, u, m, d, x - 1, x, x + 1);
  }
}

int main(void) {
  uint8_t *g = malloc(CELLS), *h = calloc(CELLS, 1);
  if (!g || !h) return 1;
  int64_t x = 42;
  for (int i = 0; i < CELLS; i++) {
    x = (x * 1366 + 150889) % 714025;
    g[i] = x < 200000;
  }
  for (int t = 1; t <= 200; t++) {
    step(g, h);
    uint8_t *swap = g;
    g = h;
    h = swap;
    if (t % 40 == 0) {
      int64_t n = 0;
      for (int i = 0; i < CELLS; i++) n += g[i];
      printf("%lld\n", (long long)n);
    }
  }
  int64_t sum = 7;
  for (int i = 0; i < CELLS; i++) sum = (sum * 31 + g[i]) % 1000003;
  printf("%lld\n", (long long)sum);
  free(g);
  free(h);
  return 0;
}
