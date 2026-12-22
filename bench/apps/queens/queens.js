// The number of ways to place n queens on an n x n board, by backtracking.
// Prints the count for every size from 4 to 13.
"use strict";
const cols = new Uint8Array(13), up = new Uint8Array(25), down = new Uint8Array(25);

function place(n, row, count) {
  if (row === n) return count + 1;
  for (let c = 0; c < n; c++) {
    if (cols[c] | up[row + c] | down[row - c + 12]) continue;
    cols[c] = up[row + c] = down[row - c + 12] = 1;
    count = place(n, row + 1, count);
    cols[c] = up[row + c] = down[row - c + 12] = 0;
  }
  return count;
}

for (let n = 4; n <= 13; n++) console.log(String(place(n, 0, 0)));
