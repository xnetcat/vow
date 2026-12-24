// The number of ways to place n queens on an n x n board, by backtracking (tuned port).
// Prints the count for every size from 4 to 13.
//
// Tuned: the occupied columns and diagonals are bits of three numbers that are passed on, so
// nothing has to be put back. The free columns of a row are the set bits of one number, and
// the lowest one is taken until none is left (open & -open, open & (open - 1)): no column is
// tested that is not free. The plain port tests every column of a row and mispredicts that
// test several times per queen placed.
#include <stdint.h>
#include <stdio.h>

// The ways to fill the rows that are left, when the columns `cols` of `all` are taken; bit c
// of `up` and `down` is the diagonal through column c of the next row.
static uint32_t place(uint32_t all, uint32_t cols, uint32_t up, uint32_t down) {
  if (cols == all) return 1;
  uint32_t count = 0;
  for (uint32_t open = all & ~(cols | up | down); open; open &= open - 1) {
    uint32_t q = open & -open;
    count += place(all, cols | q, (up | q) << 1, (down | q) >> 1);
  }
  return count;
}

int main(void) {
  for (uint32_t n = 4; n <= 13; n++) printf("%u\n", place((UINT32_C(1) << n) - 1, 0, 0, 0));
  return 0;
}
