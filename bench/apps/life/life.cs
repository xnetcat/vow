// Game of Life on a 512x512 grid that wraps around, for 200 generations.
// Prints the population every 40 generations and a checksum of the last grid.
using System;

static class Program {
  const int N = 512, Cells = N * N;

  // The new value of the cell in column x of row m (rows u above, d below), whose
  // neighbours are in columns l and r.
  static byte Cell(byte[] g, int u, int m, int d, int l, int x, int r) {
    int n = g[u + l] + g[u + x] + g[u + r] + g[m + l] + g[m + r] + g[d + l] + g[d + x] + g[d + r];
    return n == 3 ? (byte)1 : n == 2 ? g[m + x] : (byte)0;
  }

  static void Step(byte[] g, byte[] h) {
    for (int y = 0; y < N; y++) {
      int u = (y == 0 ? N - 1 : y - 1) * N;
      int m = y * N;
      int d = (y == N - 1 ? 0 : y + 1) * N;
      h[m] = Cell(g, u, m, d, N - 1, 0, 1);
      h[m + N - 1] = Cell(g, u, m, d, N - 2, N - 1, 0);
      for (int x = 1; x < N - 1; x++) h[m + x] = Cell(g, u, m, d, x - 1, x, x + 1);
    }
  }

  static void Main() {
    byte[] g = new byte[Cells], h = new byte[Cells];
    long x = 42;
    for (int i = 0; i < g.Length; i++) {
      x = (x * 1366 + 150889) % 714025;
      g[i] = x < 200000 ? (byte)1 : (byte)0;
    }
    for (int t = 1; t <= 200; t++) {
      Step(g, h);
      (g, h) = (h, g);
      if (t % 40 == 0) {
        long n = 0;
        foreach (byte c in g) n += c;
        Console.WriteLine(n);
      }
    }
    long sum = 7;
    foreach (byte c in g) sum = (sum * 31 + c) % 1000003;
    Console.WriteLine(sum);
  }
}
