// Game of Life on a 512x512 grid that wraps around, for 200 generations (tuned port).
// Prints the population every 40 generations and a checksum of the last grid.
//
// Tuned: a row is one loop over bytes without a branch and without aliasing, so that it
// vectorises. The cell is alive when the 3x3 block has 3, or has 4 and the cell is one of
// them; the sums of the columns are shared between neighbouring cells.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { N = 512, CELLS = N * N };

static void row(const uint8_t *restrict up, const uint8_t *restrict mid,
                const uint8_t *restrict down, uint8_t *restrict out) {
  uint8_t sums[N + 2]; // of the columns -1..N
  for (int x = 0; x < N; x++) sums[x + 1] = (uint8_t)(up[x] + mid[x] + down[x]);
  sums[0] = sums[N];
  sums[N + 1] = sums[1];
  for (int x = 0; x < N; x++) {
    uint8_t n = (uint8_t)(sums[x] + sums[x + 1] + sums[x + 2]);
    out[x] = (uint8_t)((n == 3) | ((n == 4) & mid[x]));
  }
}

static void step(const uint8_t *g, uint8_t *h) {
  for (int y = 0; y < N; y++) {
    const uint8_t *up = g + (y == 0 ? N - 1 : y - 1) * N;
    const uint8_t *down = g + (y == N - 1 ? 0 : y + 1) * N;
    row(up, g + y * N, down, h + y * N);
  }
}

int main(void) {
  uint8_t *g = malloc(CELLS), *h = malloc(CELLS);
  if (!g || !h) return 1;
  uint32_t x = 42;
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
      uint32_t n = 0;
      for (int i = 0; i < CELLS; i++) n += g[i];
      printf("%u\n", n);
    }
  }
  uint32_t sum = 7;
  for (int i = 0; i < CELLS; i++) sum = (sum * 31 + g[i]) % 1000003;
  printf("%u\n", sum);
  free(g);
  free(h);
  return 0;
}
