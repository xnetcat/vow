// A hash map from numbers to numbers: three million updates, three million lookups of which
// half find nothing, half a million removals and a million more updates.
using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;

static class Program {
  static long Next(long x) => (x * 1366 + 150889) % 714025;

  static long Count(Dictionary<long, long> m, long x, long n) {
    for (long i = 0; i < n; i++) {
      x = Next(x);
      CollectionsMarshal.GetValueRefOrAddDefault(m, x % 250000, out _) += i % 7;
    }
    return x;
  }

  static void Report(Dictionary<long, long> m, long sum) {
    long all = 0;
    foreach (var (k, c) in m) all += k * c;
    Console.WriteLine($"{sum}\n{m.Count}\n{all}");
  }

  static void Main() {
    var m = new Dictionary<long, long>();
    long x = Count(m, 5, 3000000), sum = 0;
    for (int i = 0; i < 3000000; i++) {
      x = Next(x);
      if (m.TryGetValue(x % 500000, out long c)) sum += c;
    }
    Report(m, sum);
    sum = 0;
    for (int i = 0; i < 500000; i++) {
      x = Next(x);
      if (m.Remove(x % 250000, out long c)) sum += c;
    }
    Report(m, sum);
    Count(m, x, 1000000);
    Report(m, 0);
  }
}
