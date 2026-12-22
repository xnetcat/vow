// Word frequencies: generates about 12 MB of text, counts its words in an open-addressing
// hash table with linear probing, and prints the ten most frequent.
using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;
using System.Text;

static class Program {
  const int Words = 2000000, Slots = 65536;

  static long Next(long x) => (x * 1366 + 150889) % 714025;

  // A consonant-like letter b..u and one of a..e, for 0 <= k < 100.
  static void Syllable(List<byte> s, long k) {
    s.Add((byte)(98 + k / 5));
    s.Add((byte)(97 + k % 5));
  }

  // Word number id (below 30,000): two syllables, or three from 10,000 on.
  static void Word(List<byte> s, long id) {
    Syllable(s, id % 100);
    long rest = id / 100;
    Syllable(s, rest % 100);
    if (id >= 10000) Syllable(s, rest / 100);
  }

  // Half of the words are among 100, three in ten among 3,000, the rest among 30,000.
  static List<byte> Generate(int words) {
    var s = new List<byte>();
    long x = 5;
    for (int i = 0; i < words; i++) {
      long y = Next(x);
      x = Next(y);
      long kind = y % 10;
      Word(s, x % (kind < 5 ? 100 : kind < 8 ? 3000 : 30000));
      s.Add((byte)(i % 12 == 11 ? '\n' : ' '));
    }
    return s;
  }

  // A word of the text (by position), its hash and its count; a count of 0 is empty.
  struct Slot {
    public int Start, Len;
    public long Hash, Count;
  }

  static void Add(ReadOnlySpan<byte> t, Slot[] table, int start, int len, long hash) {
    for (int i = (int)((ulong)hash % Slots);; i = (i + 1) % Slots) {
      ref Slot s = ref table[i];
      if (s.Count == 0) {
        s = new Slot { Start = start, Len = len, Hash = hash, Count = 1 };
        return;
      }
      if (s.Hash == hash && s.Len == len && t.Slice(start, len).SequenceEqual(t.Slice(s.Start, len))) {
        s.Count++;
        return;
      }
    }
  }

  static bool IsLetter(byte c) => c >= 'a' && c <= 'z';

  static void CountWords(ReadOnlySpan<byte> t, Slot[] table) {
    int i = 0;
    while (i < t.Length) {
      if (!IsLetter(t[i])) {
        i++;
        continue;
      }
      int start = i;
      long h = t[i++];
      while (i < t.Length && IsLetter(t[i])) h = h * 31 + t[i++];
      Add(t, table, start, i - start, h);
    }
  }

  // Prints the ten most frequent words (earlier words first among equals).
  static void Top(ReadOnlySpan<byte> t, Slot[] table, int left) {
    long limit = 1000000000;
    int after = -1;
    for (; left > 0; left--) {
      int best = -1;
      for (int i = 0; i < table.Length; i++) {
        ref Slot s = ref table[i];
        if (s.Count == 0) continue;
        if (!(s.Count == limit ? after < s.Start : s.Count < limit)) continue;
        if (best < 0 || (s.Count == table[best].Count ? s.Start < table[best].Start : table[best].Count < s.Count))
          best = i;
      }
      if (best < 0) break;
      var b = table[best];
      Console.WriteLine($"{Encoding.ASCII.GetString(t.Slice(b.Start, b.Len))} {b.Count}");
      limit = b.Count;
      after = b.Start;
    }
  }

  static void Main() {
    var list = Generate(Words);
    ReadOnlySpan<byte> t = CollectionsMarshal.AsSpan(list);
    Console.WriteLine(t.Length);
    var table = new Slot[Slots];
    CountWords(t, table);
    long words = 0, distinct = 0;
    foreach (var s in table) {
      words += s.Count;
      if (s.Count != 0) distinct++;
    }
    Console.WriteLine($"{words}\n{distinct}");
    Top(t, table, 10);
  }
}
