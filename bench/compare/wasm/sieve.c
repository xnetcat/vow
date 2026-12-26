// The sum of the primes below 1,000,000.
#include <stdint.h>
#include <stdlib.h>

enum { N = 1000000 };

int64_t compute(void) {
  uint8_t *a = calloc(N, 1);
  if (!a) return -1;
  for (int p = 2; p * p < N; p++)
    if (!a[p])
      for (int j = p * p; j < N; j += p) a[j] = 1;
  int64_t sum = 0;
  for (int i = 2; i < N; i++)
    if (!a[i]) sum += i;
  free(a);
  return sum;
}
