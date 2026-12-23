// A gray picture of 640x480 bytes, squares with noise, blurred 400 times: each point becomes the
// mean of the nine around it, weighted 1 2 1, 2 4 2, 1 2 1. The points at the edges stay as they are
// (tuned port).
// Prints the sum of all points every 100 rounds, and a checksum of the last picture.
//
// Tuned: the sums fit 16 bits, which the compiler does not find out by itself; those of the
// columns are shared between neighbouring points; and no two rows overlap.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { W = 640, H = 480, SIZE = W * H, ROUNDS = 400 };

static void row(const uint8_t *restrict up, const uint8_t *restrict mid, const uint8_t *restrict down,
                uint8_t *restrict to) {
  uint16_t sums[W]; // of the columns
  for (int x = 0; x < W; x++) sums[x] = (uint16_t)(up[x] + 2 * mid[x] + down[x]);
  for (int x = 1; x < W - 1; x++) to[x] = (uint8_t)((uint16_t)(sums[x - 1] + 2 * sums[x] + sums[x + 1] + 8) >> 4);
}

static void blur(const uint8_t *in, uint8_t *out) {
  for (int y = 1; y < H - 1; y++) row(in + (y - 1) * W, in + y * W, in + (y + 1) * W, out + y * W);
}

int main(void) {
  uint8_t *a = malloc(SIZE), *b = malloc(SIZE);
  if (!a || !b) return 1;
  int64_t x = 42;
  for (int i = 0; i < SIZE; i++) {
    x = (x * 1366 + 150889) % 714025;
    a[i] = (uint8_t)((i % W / 80 + i / W / 80) % 2 * 160 + x % 64);
  }
  memcpy(b, a, SIZE);
  for (int round = 1; round <= ROUNDS; round++) {
    blur(a, b);
    uint8_t *t = a;
    a = b;
    b = t;
    if (round % 100 == 0) {
      int64_t sum = 0;
      for (int i = 0; i < SIZE; i++) sum += a[i];
      printf("%lld\n", (long long)sum);
    }
  }
  int64_t h = 7;
  for (int i = 0; i < SIZE; i++) h = (h * 31 + a[i]) % 1000003;
  printf("%lld\n", (long long)h);
  free(a);
  free(b);
  return 0;
}
