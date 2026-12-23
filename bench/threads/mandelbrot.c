// The Mandelbrot set on 1600x4000 points, with at most 200 iterations, on all processors.
// Rows in the middle take many times as long as those at the edge.
// Prints how many points are in the set, the sum of all iteration counts, and the sum of a
// checksum of each row.
#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { WIDTH = 1600, HEIGHT = 4000, LIMIT = 200, GRAIN = 16 };

// How many steps of z = z^2 + c stay within a distance of 2, at most LIMIT.
static int iterations(double cx, double cy) {
  double x = 0, y = 0, xx = 0, yy = 0;
  int n = 0;
  for (; n < LIMIT; n++) {
    y = 2 * x * y + cy;
    x = xx - yy + cx;
    xx = x * x;
    yy = y * y;
    if (!(xx + yy <= 4)) break;
  }
  return n;
}

static atomic_int next;
static atomic_llong all_inside, all_sum, all_hash;

// Takes the next rows until there are none.
static void *rows(void *arg) {
  int64_t inside = 0, sum = 0, hashes = 0;
  for (;;) {
    int row = atomic_fetch_add(&next, GRAIN);
    if (row >= HEIGHT) break;
    for (int end = row + GRAIN; row < end; row++) {
      double cy = row / 1600.0 - 1.25;
      int64_t hash = 7;
      for (int col = 0; col < WIDTH; col++) {
        int n = iterations(col / 500.0 - 2.2, cy);
        inside += n == LIMIT;
        sum += n;
        hash = (hash * 31 + n) % 1000003;
      }
      hashes += hash;
    }
  }
  atomic_fetch_add(&all_inside, inside);
  atomic_fetch_add(&all_sum, sum);
  atomic_fetch_add(&all_hash, hashes);
  return arg;
}

int main(void) {
  cpu_set_t cpus;
  if (sched_getaffinity(0, sizeof cpus, &cpus)) return 1;
  int threads = CPU_COUNT(&cpus);
  pthread_t others[threads];
  for (int k = 1; k < threads; k++)
    if (pthread_create(&others[k], NULL, rows, NULL)) exit(1);
  rows(NULL);
  for (int k = 1; k < threads; k++) pthread_join(others[k], NULL);
  printf("%lld\n%lld\n%lld\n", (long long)all_inside, (long long)all_sum, (long long)all_hash);
  return 0;
}
