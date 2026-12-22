// Binary trees: allocate, walk and free, over and over.
// A leaf is a node without children and an object of its own.
using System;

sealed class Tree {
  public readonly Tree Left, Right;
  public Tree(Tree left, Tree right) { Left = left; Right = right; }
}

static class Program {
  static Tree Make(int depth) =>
    depth == 0 ? new Tree(null, null) : new Tree(Make(depth - 1), Make(depth - 1));

  static long Check(Tree t) => t.Left is null ? 1 : Check(t.Left) + Check(t.Right) + 1;

  static void Rounds(int max) {
    for (int depth = 4, iterations = 65536; depth <= max; depth += 2, iterations /= 4) {
      long sum = 0;
      for (int i = 0; i < iterations; i++) sum += Check(Make(depth));
      Console.WriteLine($"trees of depth {depth} {sum}");
    }
  }

  static void Main() {
    Console.WriteLine($"stretch tree of depth 17 {Check(Make(17))}");
    var longLived = Make(16);
    Rounds(16);
    Console.WriteLine($"long lived tree of depth 16 {Check(longLived)}");
  }
}
