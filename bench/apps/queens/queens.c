// The number of ways to place n queens on an n x n board, by backtracking.
// Prints the count for every size from 4 to 13.
#include <stdint.h>
#include <stdio.h>

static uint8_t cols[13], up[25], down[25];

static int64_t place(int n, int row, int64_t count) {
  if (row == n) return count + 1;
  for (int c = 0; c < n; c++) {
    if (cols[c] || up[row + c] || down[row - c + 12]) continue;
    cols[c] = up[row + c] = down[row - c + 12] = 1;
    count = place(n, row + 1, count);
    cols[c] = up[row + c] = down[row - c + 12] = 0;
  }
  return count;
}

int main(void) {
  for (int n = 4; n <= 13; n++) printf("%lld\n", (long long)place(n, 0, 0));
  return 0;
}
