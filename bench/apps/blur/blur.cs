// A gray picture of 640x480 bytes, squares with noise, blurred 400 times: each point becomes the
// mean of the nine around it, weighted 1 2 1, 2 4 2, 1 2 1. The points at the edges stay as they are.
// Prints the sum of all points every 100 rounds, and a checksum of the last picture.
using System;

static class Program {
  const int W = 640, H = 480;

  static void Row(ReadOnlySpan<byte> up, ReadOnlySpan<byte> mid, ReadOnlySpan<byte> down, Span<byte> to) {
    up = up.Slice(0, to.Length);
    mid = mid.Slice(0, to.Length);
    down = down.Slice(0, to.Length);
    for (int x = 1; x < to.Length - 1; x++) {
      int sum = up[x - 1] + 2 * up[x] + up[x + 1] + 2 * mid[x - 1] + 4 * mid[x] + 2 * mid[x + 1] + down[x - 1] +
                2 * down[x] + down[x + 1];
      to[x] = (byte)((sum + 8) / 16);
    }
  }

  static void Blur(byte[] from, byte[] to) {
    for (int y = 1; y < H - 1; y++)
      Row(from.AsSpan((y - 1) * W, W), from.AsSpan(y * W, W), from.AsSpan((y + 1) * W, W), to.AsSpan(y * W, W));
  }

  static void Main() {
    var a = new byte[W * H];
    long x = 42;
    for (int i = 0; i < a.Length; i++) {
      x = (x * 1366 + 150889) % 714025;
      a[i] = (byte)((i % W / 80 + i / W / 80) % 2 * 160 + x % 64);
    }
    var b = (byte[])a.Clone();
    for (int round = 1; round <= 400; round++) {
      Blur(a, b);
      (a, b) = (b, a);
      if (round % 100 == 0) {
        long sum = 0;
        foreach (byte v in a) sum += v;
        Console.WriteLine(sum);
      }
    }
    long h = 7;
    foreach (byte v in a) h = (h * 31 + v) % 1000003;
    Console.WriteLine(h);
  }
}
