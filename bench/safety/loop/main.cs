using System;

long n = Environment.GetCommandLineArgs().Length * 5;
long i = 0;
while (i != n) i += 2;
Console.WriteLine(i);
