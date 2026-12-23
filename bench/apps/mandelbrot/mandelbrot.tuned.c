// The Mandelbrot set on 1600x1000 points, with at most 200 iterations.
// Prints how many points are in the set, the sum of all iteration counts, and a checksum
// of them.
//
// Tuned: sixteen points at a time in arrays, so that the compiler makes vectors of them. A
// point that has left stays in the loop, no longer counted, until all sixteen have.
#include <stdint.h>
#include <stdio.h>

#pragma STDC FP_CONTRACT OFF

enum { WIDTH = 1600, HEIGHT = 1000, LIMIT = 200, LANES = 16 };

static void iterations(const double *restrict cx, double cy, double *restrict count) {
  double x[LANES] = {0}, y[LANES] = {0}, xx[LANES] = {0}, yy[LANES] = {0}, in[LANES];
  for (int k = 0; k < LANES; k++) count[k] = 0, in[k] = 1;
  for (int n = 0; n < LIMIT; n += 4) {
    for (int step = 0; step < 4; step++) {
      for (int k = 0; k < LANES; k++) {
        y[k] = 2 * x[k] * y[k] + cy;
        x[k] = xx[k] - yy[k] + cx[k];
        xx[k] = x[k] * x[k];
        yy[k] = y[k] * y[k];
        in[k] = xx[k] + yy[k] <= 4 ? in[k] : 0;
        count[k] += in[k];
      }
    }
    double left = 0;
    for (int k = 0; k < LANES; k++) left = in[k] > left ? in[k] : left;
    if (left == 0) break;
  }
}

int main(void) {
  static double cx[WIDTH], count[WIDTH];
  int64_t inside = 0, sum = 0, hash = 7;
  for (int col = 0; col < WIDTH; col++) cx[col] = col / 500.0 - 2.2;
  for (int row = 0; row < HEIGHT; row++) {
    for (int col = 0; col < WIDTH; col += LANES) iterations(cx + col, row / 400.0 - 1.25, count + col);
    for (int col = 0; col < WIDTH; col++) {
      int n = (int)count[col];
      inside += n == LIMIT;
      sum += n;
      hash = (hash * 31 + n) % 1000003;
    }
  }
  printf("%lld\n%lld\n%lld\n", (long long)inside, (long long)sum, (long long)hash);
  return 0;
}
