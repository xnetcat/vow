// The number of ways to place n queens on an n x n board, by backtracking.
// Prints the count for every size from 4 to 13.
using System;

static class Program {
  static readonly bool[] Cols = new bool[13], Up = new bool[25], Down = new bool[25];

  static long Place(int n, int row, long count) {
    if (row == n) return count + 1;
    for (int c = 0; c < n; c++) {
      if (Cols[c] || Up[row + c] || Down[row - c + 12]) continue;
      Cols[c] = Up[row + c] = Down[row - c + 12] = true;
      count = Place(n, row + 1, count);
      Cols[c] = Up[row + c] = Down[row - c + 12] = false;
    }
    return count;
  }

  static void Main() {
    for (int n = 4; n <= 13; n++) Console.WriteLine(Place(n, 0, 0));
  }
}
