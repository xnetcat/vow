// The binary trees of `bench/apps/trees`, four times as many, on all processors: one large
// tree is made and walked by several threads, and many smaller ones are, each by one.
using System;
using System.Threading;
using System.Threading.Tasks;

sealed class Tree {
  public readonly Tree Left, Right;
  public Tree(Tree left, Tree right) { Left = left; Right = right; }
}

static class Program {
  static Tree Make(int depth) =>
    depth == 0 ? new Tree(null, null) : new Tree(Make(depth - 1), Make(depth - 1));

  static long Check(Tree t) => t.Left is null ? 1 : Check(t.Left) + Check(t.Right) + 1;

  // The same, with the two halves at the same time on the first `forks` levels.
  static Tree MakePar(int depth, int forks) {
    if (forks == 0) return Make(depth);
    Tree left = null, right = null;
    Parallel.Invoke(() => left = MakePar(depth - 1, forks - 1), () => right = MakePar(depth - 1, forks - 1));
    return new Tree(left, right);
  }

  static long CheckPar(Tree t, int forks) {
    if (forks == 0) return Check(t);
    long left = 0, right = 0;
    Parallel.Invoke(() => left = CheckPar(t.Left, forks - 1), () => right = CheckPar(t.Right, forks - 1));
    return left + right + 1;
  }

  static void Rounds(int max) {
    for (int depth = 4, iterations = 262144; depth <= max; depth += 2, iterations /= 4) {
      long sum = 0;
      int d = depth;
      Parallel.For(0, iterations, () => 0L, (i, _, nodes) => nodes + Check(Make(d)), nodes => Interlocked.Add(ref sum, nodes));
      Console.WriteLine($"trees of depth {depth} {sum}");
    }
  }

  static void Main() {
    Console.WriteLine($"stretch tree of depth 17 {CheckPar(MakePar(17, 5), 5)}");
    var longLived = MakePar(16, 5);
    Rounds(16);
    Console.WriteLine($"long lived tree of depth 16 {CheckPar(longLived, 5)}");
  }
}
