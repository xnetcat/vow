using System;

using System.Collections.Generic;
var cache = new Dictionary<int, byte[]>(); // entries are never removed
long sum = 0;
for (int request = 0; request < 200; request++) {
  var buf = new byte[1 << 20];
  Array.Fill(buf, (byte)1);
  cache[request] = buf;
  sum += buf[0];
}
Console.WriteLine(sum);
GC.KeepAlive(cache);
