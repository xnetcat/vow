// Sieve of Eratosthenes: the primes below 20,000,000.
// Prints how many there are, the largest, and their sum modulo 1,000,000,007.
using System;

static class Program {
  const int N = 20000000;

  static void Main() {
    var composite = new bool[N];
    for (long p = 2, sq = 4; sq < N; sq += p + p + 1, p++) {
      if (!composite[p])
        for (int j = (int)sq, step = (int)p; j < composite.Length; j += step) composite[j] = true;
    }
    long count = 0, last = 0, sum = 0;
    for (int i = 2; i < composite.Length; i++) {
      if (!composite[i]) {
        count++;
        last = i;
        sum += i;
      }
    }
    Console.WriteLine($"{count}\n{last}\n{sum % 1000000007}");
  }
}
