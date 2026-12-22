// 400x400 integer matrices in flat arrays: a = (a * b) mod 1009, eight times.
// Prints the trace after every multiplication and a checksum of the final matrix.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { N = 400, CELLS = N * N };

static int64_t *random_matrix(int64_t x) {
  int64_t *a = malloc(CELLS * sizeof *a);
  if (!a) exit(1);
  for (int i = 0; i < CELLS; i++) {
    x = (x * 1366 + 150889) % 714025;
    a[i] = x % 1009;
  }
  return a;
}

static int64_t *multiply(const int64_t *a, const int64_t *b) {
  int64_t *c = calloc(CELLS, sizeof *c);
  if (!c) exit(1);
  for (int i = 0; i < N; i++) {
    int64_t *row = c + i * N;
    for (int k = 0; k < N; k++) {
      int64_t f = a[i * N + k];
      const int64_t *brow = b + k * N;
      for (int j = 0; j < N; j++) row[j] += f * brow[j];
    }
  }
  return c;
}

int main(void) {
  int64_t *b = random_matrix(2);
  int64_t *a = random_matrix(1);
  for (int round = 0; round < 8; round++) {
    int64_t *c = multiply(a, b);
    for (int i = 0; i < CELLS; i++) c[i] %= 1009;
    free(a);
    a = c;
    int64_t trace = 0;
    for (int i = 0; i < N; i++) trace += a[i * (N + 1)];
    printf("%lld\n", (long long)trace);
  }
  int64_t h = 7;
  for (int i = 0; i < CELLS; i++) h = (h * 31 + a[i]) % 1000003;
  printf("%lld\n", (long long)h);
  free(a);
  free(b);
  return 0;
}
