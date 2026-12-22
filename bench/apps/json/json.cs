// Generates a JSON document of about 5 MB in memory, then 30 times validates it with a
// hand-written recursive parser that counts the values of every kind, the deepest nesting,
// the bytes in strings and the sum of the numbers in hundredths (an exponent is checked
// but not applied). Prints the length and the statistics summed over the passes.
using System;
using System.Collections.Generic;

static class Program {
  static readonly List<byte> Doc = new();

  static void Lit(ReadOnlySpan<byte> t) {
    foreach (byte c in t) Doc.Add(c);
  }

  static void PushI64(long v) {
    Span<byte> buf = stackalloc byte[24];
    v.TryFormat(buf, out int len);
    Lit(buf[..len]);
  }

  static long Next(long x) => (x * 1366 + 150889) % 714025;

  // 4 to 11 letters, sometimes with escapes.
  static void Name(long x) {
    long n = 4 + x % 8, y = x;
    for (long i = 0; i < n; i++) {
      Doc.Add((byte)(97 + y % 26));
      y /= 3;
    }
    if (x % 16 == 3) Lit("\\n\\\"\\u00e9"u8);
  }

  static void Repeat(byte b, long n) {
    for (long i = 0; i < n; i++) Doc.Add(b);
  }

  static void Record(long id, long x, long y) {
    Lit("{\"id\": "u8);
    PushI64(id);
    Lit(", \"name\": \""u8);
    Name(x);
    Lit("\", \"score\": "u8);
    if (x % 3 == 0) Lit("-"u8);
    PushI64(x % 1000);
    Lit("."u8);
    Doc.Add((byte)(48 + y / 10 % 10));
    Doc.Add((byte)(48 + y % 10));
    Lit(", \"tags\": [\""u8);
    Name(y);
    Lit("\", \""u8);
    Name(x / 2);
    Lit("\"], \"active\": "u8);
    Lit(y % 2 == 0 ? "true"u8 : "false"u8);
    Lit(", \"parent\": null, \"pos\": {\"x\": "u8);
    PushI64(x % 640);
    Lit(", \"y\": "u8);
    PushI64(0 - y % 480);
    long depth = y / 7 % 9;
    Lit("}, \"path\": ["u8);
    Repeat((byte)'[', depth);
    PushI64(depth);
    Repeat((byte)']', depth);
    Lit("]}"u8);
  }

  static byte[] Document(int records) {
    Lit("[\n"u8);
    long x = 9;
    for (int i = 0; i < records; i++) {
      long y = Next(x);
      x = Next(y);
      if (i > 0) Lit(",\n"u8);
      Record(i, y, x);
    }
    Lit("\n]\n"u8);
    return Doc.ToArray();
  }

  // The statistics: 0 objects, 1 arrays, 2 strings, 3 keys, 4 numbers, 5 true, 6 false,
  // 7 null, 8 deepest nesting, 9 sum of the numbers, 10 bytes in strings and keys.
  static readonly long[] Stats = new long[11];
  static byte[] s;

  // The parsing functions return the position after what they read, or -1 on a syntax
  // error.

  static int Blanks(int i) {
    while (i < s.Length) {
      byte c = s[i];
      if (c > 32 || !(c == ' ' || c == '\n' || c == '\r' || c == '\t')) break;
      i++;
    }
    return i;
  }

  static bool IsDigit(byte c) => c >= '0' && c <= '9';
  static bool IsHex(byte c) => (c >= '0' && c <= '9') || (c >= 'A' && c <= 'F') || (c >= 'a' && c <= 'f');
  static bool IsEscape(byte c) =>
    c == 'n' || c == '"' || c == '\\' || c == '/' || c == 't' || c == 'r' || c == 'b' || c == 'f';

  // A string after its opening quote; n is its length in the source.
  static int Str(int from, out long n) {
    n = 0;
    int i = from;
    while (i < s.Length) {
      byte c = s[i];
      if (c == '"') {
        n = i - from;
        return i + 1;
      }
      if (c == '\\') {
        if (i + 1 >= s.Length) return -1;
        byte e = s[i + 1];
        if (e == 'u') {
          i += 2;
          for (int k = 0; k < 4; k++, i++)
            if (i >= s.Length || !IsHex(s[i])) return -1;
        } else if (IsEscape(e)) {
          i += 2;
        } else {
          return -1;
        }
      } else if (c < 32) {
        return -1;
      } else {
        i++;
      }
    }
    return -1;
  }

  // Digits, at least one, as a number.
  static int Digits(int from, out long value) {
    int i = from;
    long v = 0;
    while (i < s.Length && IsDigit(s[i])) v = v * 10 + (s[i++] - '0');
    value = v;
    return i == from ? -1 : i;
  }

  // The digits after a point, at least one, in hundredths.
  static int Fraction(int from, out long value) {
    int i = from;
    long v = 0, unit = 10;
    while (i < s.Length && IsDigit(s[i])) {
      v += unit * (s[i++] - '0');
      unit /= 10;
    }
    value = v;
    return i == from ? -1 : i;
  }

  // An optional exponent: checked, not applied.
  static int Exponent(int from) {
    if (from >= s.Length || (s[from] != 'e' && s[from] != 'E')) return from;
    if (from + 1 >= s.Length) return -1;
    byte e = s[from + 1];
    return Digits(from + (e == '+' || e == '-' ? 2 : 1), out _);
  }

  // A number without its sign, in hundredths.
  static int Number(int from, out long value) {
    value = 0;
    int i = Digits(from, out long v);
    if (i < 0) return -1;
    // A leading zero stands alone.
    if (s[from] == '0' && from + 1 < i) return -1;
    v *= 100;
    if (i < s.Length && s[i] == '.') {
      i = Fraction(i + 1, out long f);
      if (i < 0) return -1;
      v += f;
    }
    value = v;
    return Exponent(i);
  }

  static int Keyword(int from, ReadOnlySpan<byte> w) =>
    s.AsSpan(from).StartsWith(w) ? from + w.Length : -1;

  // A key, its colon and the blanks around it; n is the length of the key.
  static int Key(int from, out long n) {
    n = 0;
    if (from >= s.Length || s[from] != '"') return -1;
    int i = Str(from + 1, out n);
    if (i < 0) return -1;
    i = Blanks(i);
    if (i >= s.Length || s[i] != ':') return -1;
    return Blanks(i + 1);
  }

  // What follows an element: a comma (end is false and the result is the position of the
  // next element) or the closing byte (end is true).
  static int Separator(int from, byte closing, out bool end) {
    end = false;
    int i = Blanks(from);
    if (i >= s.Length) return -1;
    byte c = s[i];
    if (c == ',') return Blanks(i + 1);
    if (c != closing) return -1;
    end = true;
    return i + 1;
  }

  // The value at `from`, which is `depth` levels deep. Nesting is limited to 1,000 levels.
  static int Value(int from, long depth) {
    if (from >= s.Length) return -1;
    long[] st = Stats;
    byte c = s[from];
    if (c == '"') {
      int j = Str(from + 1, out long len);
      if (j < 0) return -1;
      st[2]++;
      st[10] += len;
      return j;
    }
    if (c == '{' || c == '[') {
      if (depth >= 1000) return -1;
      bool isObject = c == '{';
      byte close = isObject ? (byte)'}' : (byte)']';
      st[isObject ? 0 : 1]++;
      if (st[8] < depth + 1) st[8] = depth + 1;
      int j = Blanks(from + 1);
      if (j < s.Length && s[j] == close) return j + 1;
      for (;;) {
        if (isObject) {
          j = Key(j, out long len);
          if (j < 0) return -1;
          st[3]++;
          st[10] += len;
        }
        j = Value(j, depth + 1);
        if (j < 0) return -1;
        j = Separator(j, close, out bool end);
        if (j < 0 || end) return j;
      }
    }
    if (c == 't') {
      st[5]++;
      return Keyword(from, "true"u8);
    }
    if (c == 'f') {
      st[6]++;
      return Keyword(from, "false"u8);
    }
    if (c == 'n') {
      st[7]++;
      return Keyword(from, "null"u8);
    }
    int i = Number(c == '-' ? from + 1 : from, out long v);
    if (i < 0) return -1;
    st[4]++;
    st[9] += c == '-' ? -v : v;
    return i;
  }

  // The whole document: one value and nothing after it.
  static bool Parse() {
    int i = Value(Blanks(0), 0);
    return i >= 0 && Blanks(i) == s.Length;
  }

  static void Main() {
    s = Document(20000);
    Console.WriteLine(s.Length);
    for (int pass = 0; pass < 30; pass++) {
      if (!Parse()) {
        Console.WriteLine("syntax error");
        break;
      }
    }
    foreach (long x in Stats) Console.WriteLine(x);
  }
}
