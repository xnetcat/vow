// 400x400 integer matrices in flat arrays: a = (a * b) mod 1009, eight times (tuned port).
// Prints the trace after every multiplication and a checksum of the final matrix.
//
// Tuned: elements are below 1009, so they have 16 bits and a sum of 400 products has 32. The
// innermost loop is a dot product with a column of b (b is transposed once), which compiles
// to the instruction that multiplies and adds eight pairs of 16-bit numbers. SSE2 has no
// product of 64-bit numbers, which the plain port needs.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { N = 400, CELLS = N * N };

static int16_t *matrix(void) {
  int16_t *a = malloc(CELLS * sizeof *a);
  if (!a) exit(1);
  return a;
}

static int16_t *random_matrix(uint32_t x) {
  int16_t *a = matrix();
  for (int i = 0; i < CELLS; i++) {
    x = (x * 1366 + 150889) % 714025;
    a[i] = (int16_t)(x % 1009);
  }
  return a;
}

// c = a * b mod 1009, where t is b transposed. Four columns of b at a time.
static void multiply(int16_t *restrict c, const int16_t *restrict a, const int16_t *restrict t) {
  for (int i = 0; i < N; i++) {
    const int16_t *restrict x = a + i * N;
    uint32_t row[N];
    for (int j = 0; j < N; j += 4) {
      const int16_t *restrict y = t + j * N;
      int32_t s0 = 0, s1 = 0, s2 = 0, s3 = 0;
      // Without the pragma clang vectorises by four and uses half of a register.
#ifdef __clang__
#pragma clang loop vectorize_width(8) interleave_count(1)
#endif
      for (int k = 0; k < N; k++) {
        s0 += x[k] * y[k];
        s1 += x[k] * y[N + k];
        s2 += x[k] * y[2 * N + k];
        s3 += x[k] * y[3 * N + k];
      }
      row[j] = (uint32_t)s0;
      row[j + 1] = (uint32_t)s1;
      row[j + 2] = (uint32_t)s2;
      row[j + 3] = (uint32_t)s3;
    }
    for (int j = 0; j < N; j++) c[i * N + j] = (int16_t)(row[j] % 1009);
  }
}

int main(void) {
  int16_t *b = random_matrix(2), *a = random_matrix(1), *t = matrix(), *c = matrix();
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++) t[j * N + i] = b[i * N + j];
  for (int round = 0; round < 8; round++) {
    multiply(c, a, t);
    int16_t *swap = a;
    a = c;
    c = swap;
    int trace = 0;
    for (int i = 0; i < N; i++) trace += a[i * (N + 1)];
    printf("%d\n", trace);
  }
  uint32_t h = 7;
  for (int i = 0; i < CELLS; i++) h = (h * 31 + (uint32_t)a[i]) % 1000003;
  printf("%u\n", h);
  free(a);
  free(b);
  free(c);
  free(t);
  return 0;
}
