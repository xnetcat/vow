// 400x400 integer matrices in flat arrays: a = (a * b) mod 1009, eight times.
// Prints the trace after every multiplication and a checksum of the final matrix.
using System;

static class Program {
  const int N = 400, Cells = N * N;

  static long[] RandomMatrix(long x) {
    var a = new long[Cells];
    for (int i = 0; i < a.Length; i++) {
      x = (x * 1366 + 150889) % 714025;
      a[i] = x % 1009;
    }
    return a;
  }

  static long[] Multiply(long[] a, long[] b) {
    var c = new long[Cells];
    for (int i = 0; i < N; i++) {
      var row = c.AsSpan(i * N, N);
      for (int k = 0; k < N; k++) {
        long f = a[i * N + k];
        ReadOnlySpan<long> brow = b.AsSpan(k * N, N);
        for (int j = 0; j < row.Length; j++) row[j] += f * brow[j];
      }
    }
    return c;
  }

  static void Main() {
    var b = RandomMatrix(2);
    var a = RandomMatrix(1);
    for (int round = 0; round < 8; round++) {
      var c = Multiply(a, b);
      for (int i = 0; i < c.Length; i++) c[i] %= 1009;
      a = c;
      long trace = 0;
      for (int i = 0; i < N; i++) trace += a[i * (N + 1)];
      Console.WriteLine(trace);
    }
    long h = 7;
    foreach (long x in a) h = (h * 31 + x) % 1000003;
    Console.WriteLine(h);
  }
}
