// Sorts 300,000 records by two keys: the score, highest first, and then the name.
using System;
using System.Collections.Generic;

struct Person {
  public string Name;
  public long Score;
}

static class Program {
  static long Next(long x) => (x * 1366 + 150889) % 714025;

  // Three syllables: a consonant-like letter b..u and one of a..e each.
  static string Name(long x) => string.Create(6, x, (s, x) => {
    for (int i = 0; i < 6; i += 2, x /= 100) {
      long k = x % 100;
      s[i] = (char)('b' + k / 5);
      s[i + 1] = (char)('a' + k % 5);
    }
  });

  static long Mix(long h, long x) => (h * 31 + x) & 0x7fffffff;

  static int Before(Person a, Person b) =>
    a.Score != b.Score ? b.Score.CompareTo(a.Score) : string.CompareOrdinal(a.Name, b.Name);

  static void Main() {
    var v = new List<Person>();
    long x = 5;
    for (int i = 0; i < 300000; i++) {
      long y = Next(x);
      x = Next(y);
      v.Add(new Person { Name = Name(y), Score = x % 1000 });
    }
    v.Sort(Before);
    foreach (var p in new[] { v[0], v[^1] }) Console.WriteLine($"{p.Name} {p.Score}");
    long h = 0;
    foreach (var p in v) {
      h = Mix(h, p.Score);
      foreach (char c in p.Name) h = Mix(h, c);
    }
    Console.WriteLine(h);
  }
}
