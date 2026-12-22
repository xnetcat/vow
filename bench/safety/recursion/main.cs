using System;

Console.WriteLine(Sum(-Environment.GetCommandLineArgs().Length));
static long Sum(long n) => n == 0 ? 0 : n + Sum(n - 1);
