using System;

var table = new long[] { 5, 5, 5, 5, 5, 5, 5, 5 };
long key = Environment.GetCommandLineArgs().Length * 400_000_000_000_000_000L + 1;
long bucket = (key * 31) % 8;
Console.WriteLine(table[bucket]);
