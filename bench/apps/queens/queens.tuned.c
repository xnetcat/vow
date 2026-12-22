// The number of ways to place n queens on an n x n board, by backtracking (tuned port).
// Prints the count for every size from 4 to 13.
//
// Tuned: the occupied columns and diagonals are bits of three numbers that are passed on, so
// nothing has to be put back. As in the plain port every column of a row is tested, but
// without a branch, into a list of the free ones; the plain port mispredicts that test
// several times per queen placed.
#include <stdint.h>
#include <stdio.h>

// The ways to fill the last `left` rows; bit c of `up` and `down` is the diagonal through
// column c of the next row.
static uint32_t place(uint32_t n, uint32_t left, uint32_t cols, uint32_t up, uint32_t down) {
  if (left == 0) return 1;
  uint32_t open = ~(cols | up | down), found = 0, count = 0;
  uint8_t list[16];
  for (uint32_t c = 0; c < n; c++) {
    list[found] = (uint8_t)c;
    found += open >> c & 1;
  }
  for (uint32_t i = 0; i < found; i++) {
    uint32_t q = UINT32_C(1) << list[i];
    count += place(n, left - 1, cols | q, (up | q) << 1, (down | q) >> 1);
  }
  return count;
}

int main(void) {
  for (uint32_t n = 4; n <= 13; n++) printf("%u\n", place(n, n, 0, 0, 0));
  return 0;
}
