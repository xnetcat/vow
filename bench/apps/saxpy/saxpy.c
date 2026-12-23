// y = a x + y on vectors of 4,000 binary32 numbers, 200,000 times, with a small `a` that changes.
// Prints a checksum of y after every 50,000 rounds.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#pragma STDC FP_CONTRACT OFF

enum { N = 4000, ROUNDS = 200000 };

static float *random_vector(int64_t x) {
  float *v = malloc(N * sizeof *v);
  if (!v) exit(1);
  for (int i = 0; i < N; i++) {
    x = (x * 1366 + 150889) % 714025;
    v[i] = (float)(x % 2001 - 1000) / 8;
  }
  return v;
}

static void saxpy(float *y, const float *x, float a) {
  for (int i = 0; i < N; i++) y[i] = a * x[i] + y[i];
}

int main(void) {
  float *x = random_vector(1), *y = random_vector(2);
  for (int round = 0; round < ROUNDS; round++) {
    saxpy(y, x, (float)(round % 7 - 3) * 0.1f);
    if (round % 50000 == 49999) {
      int64_t h = 7;
      for (int i = 0; i < N; i++) h = (h * 31 + (int64_t)((double)y[i] * 64) + 1000000) % 1000003;
      printf("%lld\n", (long long)h);
    }
  }
  free(x);
  free(y);
  return 0;
}
