// The same with `qsort`.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { N = 5000000 };

static int order(const void *a, const void *b) {
  int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
  return (x > y) - (x < y);
}

int main(void) {
  int64_t *v = malloc(N * sizeof *v);
  if (!v) return 1;
  for (int k = 1; k <= 3; k++) {
    uint64_t x = k, h = 0;
    for (int i = 0; i < N; i++) {
      x = x * 6364136223846793005u + 1442695040888963407u;
      v[i] = (int64_t)(x >> 20);
    }
    qsort(v, N, sizeof *v, order);
    for (int i = 0; i < N; i++) h = h * 31 + (uint64_t)v[i];
    printf("%lld\n", (long long)h);
  }
  free(v);
  return 0;
}
