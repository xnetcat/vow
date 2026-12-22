using System;

var s = (Shape)(Environment.GetCommandLineArgs().Length + 1);
long area = s switch {
  Shape.Square => 16,
  Shape.Rect => 24,
};
Console.WriteLine(area);
enum Shape { Square, Rect, Triangle }
