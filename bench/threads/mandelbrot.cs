// The Mandelbrot set on 1600x4000 points, with at most 200 iterations, on all processors.
// Rows in the middle take many times as long as those at the edge.
// Prints how many points are in the set, the sum of all iteration counts, and the sum of a
// checksum of each row.
using System;
using System.Threading;
using System.Threading.Tasks;

static class Program {
  const int Width = 1600, Height = 4000, Limit = 200;

  // How many steps of z = z^2 + c stay within a distance of 2, at most Limit.
  static int Iterations(double cx, double cy) {
    double x = 0, y = 0, xx = 0, yy = 0;
    int n = 0;
    for (; n < Limit; n++) {
      y = 2 * x * y + cy;
      x = xx - yy + cx;
      xx = x * x;
      yy = y * y;
      if (!(xx + yy <= 4)) break;
    }
    return n;
  }

  static (long, long, long) Row(int row, (long Inside, long Sum, long Hash) all) {
    double cy = row / 1600.0 - 1.25;
    long hash = 7, inside = 0, sum = 0;
    for (int col = 0; col < Width; col++) {
      int n = Iterations(col / 500.0 - 2.2, cy);
      if (n == Limit) inside++;
      sum += n;
      hash = (hash * 31 + n) % 1000003;
    }
    return (all.Inside + inside, all.Sum + sum, all.Hash + hash);
  }

  static void Main() {
    long inside = 0, sum = 0, hash = 0;
    Parallel.For(0, Height, () => (0L, 0L, 0L), (row, _, all) => Row(row, all), all => {
      Interlocked.Add(ref inside, all.Item1);
      Interlocked.Add(ref sum, all.Item2);
      Interlocked.Add(ref hash, all.Item3);
    });
    Console.WriteLine($"{inside}\n{sum}\n{hash}");
  }
}
