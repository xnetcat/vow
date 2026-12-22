// Sieve of Eratosthenes: the primes below 20,000,000 (tuned port).
// Prints how many there are, the largest, and their sum modulo 1,000,000,007.
//
// Tuned: the same multiples are crossed out, but one block of 32 KiB (the L1 data cache) at
// a time, so that the array does not travel through the caches once per prime. A block is
// counted while it is still there, by a loop that vectorises.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { N = 20000000, BLOCK = 32768, PRIMES = 700 }; // 605 primes are below sqrt(N)

// Crosses out every p-th number from j on below `end`; returns the first one from there on.
static uint32_t cross(uint8_t *c, uint32_t j, uint32_t p, uint32_t end) {
  for (; j + 3 * p < end; j += 4 * p) {
    c[j] = 1;
    c[j + p] = 1;
    c[j + 2 * p] = 1;
    c[j + 3 * p] = 1;
  }
  for (; j < end; j += p) c[j] = 1;
  return j;
}

typedef struct {
  int64_t count, last, sum;
} Tally;

// Adds the primes of a block of n numbers that starts at the number `base`.
static void tally(const uint8_t *restrict c, int n, int64_t base, Tally *restrict t) {
  int i = 0;
  // 128 numbers at a time: their count and the sum of their offsets fit in 16 bits.
  for (; i + 128 <= n; i += 128) {
    uint16_t k = 0, offsets = 0;
    for (int j = 0; j < 128; j++) {
      uint8_t prime = c[i + j] ^ 1;
      k += prime;
      offsets += (uint8_t)(-prime & j);
    }
    t->count += k;
    t->sum += k * (base + i) + offsets;
  }
  for (; i < n; i++) {
    t->count += c[i] ^ 1;
    t->sum += c[i] ? 0 : base + i;
  }
  while (i > 0 && c[i - 1]) i--;
  if (i > 0) t->last = base + i - 1;
}

int main(void) {
  uint8_t *composite = calloc(N, 1);
  if (!composite) return 1;
  composite[0] = composite[1] = 1;
  Tally t = {0, 0, 0};
  // The primes whose square has been reached, and the next multiple of each.
  uint32_t primes[PRIMES], at[PRIMES];
  int known = 0;
  uint32_t p = 2;
  for (uint32_t lo = 0; lo < N; lo += BLOCK) {
    uint32_t hi = lo + BLOCK < N ? lo + BLOCK : N;
    for (int i = 0; i < known; i++) at[i] = cross(composite, at[i], primes[i], hi);
    for (; p * p < hi; p++) {
      if (composite[p]) continue;
      primes[known] = p;
      at[known++] = cross(composite, p * p, p, hi);
    }
    tally(composite + lo, (int)(hi - lo), lo, &t);
  }
  printf("%lld\n%lld\n%lld\n", (long long)t.count, (long long)t.last, (long long)(t.sum % 1000000007));
  free(composite);
  return 0;
}
