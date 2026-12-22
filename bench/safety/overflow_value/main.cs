using System;

long n = Environment.GetCommandLineArgs().Length;
long price = n * 3_000_000_000 + 1;
long quantity = n * 4_000_000_000 + 1;
Console.WriteLine(price * quantity);
