using System;

using System.Linq;
using System.Threading;
long buckets = Environment.GetCommandLineArgs().Length * 4;
var counts = new long[buckets];
var start = new Barrier(2);
void Work() {
  start.SignalAndWait();
  for (long i = 0; i < 20_000_000; i++) counts[i % buckets]++;
}
var a = new Thread(Work);
var b = new Thread(Work);
a.Start(); b.Start();
a.Join(); b.Join();
Console.WriteLine(counts.Sum());
