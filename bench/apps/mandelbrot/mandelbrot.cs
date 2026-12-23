// The Mandelbrot set on 1600x1000 points, with at most 200 iterations.
// Prints how many points are in the set, the sum of all iteration counts, and a checksum
// of them.
using System;

static class Program {
  const int Width = 1600, Height = 1000, Limit = 200;

  // How many steps of z = z^2 + c stay within a distance of 2, at most Limit.
  static int Iterations(double cx, double cy) {
    double x = 0, y = 0, xx = 0, yy = 0;
    int n = 0;
    for (; n < Limit; n++) {
      y = 2 * x * y + cy;
      x = xx - yy + cx;
      xx = x * x;
      yy = y * y;
      if (xx + yy > 4) break;
    }
    return n;
  }

  static void Main() {
    long inside = 0, sum = 0, hash = 7;
    for (int row = 0; row < Height; row++) {
      double cy = row / 400.0 - 1.25;
      for (int col = 0; col < Width; col++) {
        int n = Iterations(col / 500.0 - 2.2, cy);
        if (n == Limit) inside++;
        sum += n;
        hash = (hash * 31 + n) % 1000003;
      }
    }
    Console.WriteLine($"{inside}\n{sum}\n{hash}");
  }
}
