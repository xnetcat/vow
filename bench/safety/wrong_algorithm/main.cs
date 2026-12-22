using System;

using System.Diagnostics;
Console.WriteLine(Clamp(4, Environment.GetCommandLineArgs().Length + 8));
static long Clamp(long n, long x) {
  long r = x < 0 ? 0 : x < n ? x : n;
  Debug.Assert(0 <= r && r < n); // specification; removed in Release
  return r;
}
