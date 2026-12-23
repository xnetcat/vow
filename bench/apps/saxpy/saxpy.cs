// y = a x + y on vectors of 4,000 binary32 numbers, 200,000 times, with a small `a` that changes.
// Prints a checksum of y after every 50,000 rounds.
using System;

static class Program {
  const int N = 4000, Rounds = 200000;

  static float[] RandomVector(long x) {
    var v = new float[N];
    for (int i = 0; i < v.Length; i++) {
      x = (x * 1366 + 150889) % 714025;
      v[i] = (float)(x % 2001 - 1000) / 8;
    }
    return v;
  }

  static void Saxpy(Span<float> y, ReadOnlySpan<float> x, float a) {
    x = x.Slice(0, y.Length);
    for (int i = 0; i < y.Length; i++) y[i] = a * x[i] + y[i];
  }

  static void Main() {
    float[] x = RandomVector(1), y = RandomVector(2);
    for (int round = 0; round < Rounds; round++) {
      Saxpy(y, x, (float)(round % 7 - 3) * 0.1f);
      if (round % 50000 == 49999) {
        long h = 7;
        foreach (float v in y) h = (h * 31 + (long)((double)v * 64) + 1000000) % 1000003;
        Console.WriteLine(h);
      }
    }
  }
}
