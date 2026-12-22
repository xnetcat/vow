// Sieve of Eratosthenes: the primes below 20,000,000.
// Prints how many there are, the largest, and their sum modulo 1,000,000,007.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { N = 20000000 };

int main(void) {
  uint8_t *composite = calloc(N, 1);
  if (!composite) return 1;
  for (int64_t p = 2, sq = 4; sq < N; sq += p + p + 1, p++) {
    if (!composite[p])
      for (int64_t j = sq; j < N; j += p) composite[j] = 1;
  }
  int64_t count = 0, last = 0, sum = 0;
  for (int64_t i = 2; i < N; i++) {
    if (!composite[i]) {
      count++;
      last = i;
      sum += i;
    }
  }
  printf("%lld\n%lld\n%lld\n", (long long)count, (long long)last, (long long)(sum % 1000000007));
  free(composite);
  return 0;
}
