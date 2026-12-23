// The Mandelbrot set on 1600x1000 points, with at most 200 iterations.
// Prints how many points are in the set, the sum of all iteration counts, and a checksum
// of them.
#include <stdint.h>
#include <stdio.h>

enum { WIDTH = 1600, HEIGHT = 1000, LIMIT = 200 };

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

int main(void) {
  int64_t inside = 0, sum = 0, hash = 7;
  for (int row = 0; row < HEIGHT; row++) {
    double cy = row / 400.0 - 1.25;
    for (int col = 0; col < WIDTH; col++) {
      int n = iterations(col / 500.0 - 2.2, cy);
      inside += n == LIMIT;
      sum += n;
      hash = (hash * 31 + n) % 1000003;
    }
  }
  printf("%lld\n%lld\n%lld\n", (long long)inside, (long long)sum, (long long)hash);
  return 0;
}
