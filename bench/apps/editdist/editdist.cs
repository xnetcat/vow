// Levenshtein distance of two strings of about 10,000 bytes, with a two-row table.
// The second string is the first with random substitutions, deletions and insertions.
// A row holds columns 1..m; column 0 is the row number and lives in a variable.
// Prints both lengths, the distance after every 2,500 rows, and the distance.
using System;
using System.Collections.Generic;

static class Program {
  const int N = 10000;

  static long Next(long x) => (x * 1366 + 150889) % 714025;
  static byte Letter(long x) => (byte)(97 + x / 7 % 4);

  static byte[] Original(int n) {
    var s = new byte[n];
    long x = 1;
    for (int i = 0; i < s.Length; i++) {
      x = Next(x);
      s[i] = Letter(x);
    }
    return s;
  }

  // The same letters, but of 20 one is dropped, one is replaced and one gets a new letter
  // behind it.
  static byte[] Mutated(int n) {
    var s = new List<byte>();
    long x = 1, y = 2;
    for (int i = 0; i < n; i++) {
      x = Next(x);
      y = Next(y);
      long kind = y % 20;
      if (kind == 0) continue;
      if (kind == 1) {
        s.Add(Letter(y));
      } else {
        s.Add(Letter(x));
        if (kind == 2) s.Add(Letter(y));
      }
    }
    return s.ToArray();
  }

  static long Distance(byte[] a, byte[] b) {
    int m = b.Length;
    long[] prev = new long[m], cur = new long[m];
    for (int j = 0; j < m; j++) prev[j] = j + 1;
    long last = m;
    for (int i = 0; i < a.Length; i++) {
      byte c = a[i];
      long diag = i, left = i + 1;
      for (int j = 0; j < b.Length; j++) {
        long up = prev[j];
        long change = b[j] == c ? diag : diag + 1;
        long v = Math.Min(change, Math.Min(up, left) + 1);
        cur[j] = v;
        diag = up;
        left = v;
      }
      last = left;
      if ((i + 1) % 2500 == 0) Console.WriteLine(last);
      (prev, cur) = (cur, prev);
    }
    return last;
  }

  static void Main() {
    byte[] a = Original(N), b = Mutated(N);
    Console.WriteLine($"{a.Length}\n{b.Length}");
    Console.WriteLine(Distance(a, b));
  }
}
