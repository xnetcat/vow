// Levenshtein distance of two strings of about 10,000 bytes (tuned port).
// The second string is the first with random substitutions, deletions and insertions.
// Prints both lengths, the distance after every 2,500 rows, and the distance.
//
// Tuned: the same cells of the same table, by anti-diagonals instead of rows. A cell depends
// on the two diagonals before its own and on none of its own, so the loop has no chain of
// dependent minima and vectorises; the distances fit in 16 bits.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { N = 10000 };

static uint32_t next(uint32_t x) { return (x * 1366 + 150889) % 714025; }
static uint8_t letter(uint32_t x) { return (uint8_t)(97 + x / 7 % 4); }
static int min(int a, int b) { return a < b ? a : b; }
static int max(int a, int b) { return a > b ? a : b; }

// n cells of the diagonal d0. The cell to the left of number i is number i of the last
// diagonal d1 and the cell above it is number i + 1; d2 is the diagonal before that one.
static void diagonal(int16_t *restrict d0, const int16_t *restrict d1, const int16_t *restrict d2,
                     const uint8_t *restrict a, const uint8_t *restrict b, int n) {
  for (int i = 0; i < n; i++) {
    int16_t change = (int16_t)(d2[i] + (a[i] != b[i]));
    int16_t gap = (int16_t)((d1[i] < d1[i + 1] ? d1[i] : d1[i + 1]) + 1);
    d0[i] = change < gap ? change : gap;
  }
}

int main(void) {
  static uint8_t a[N], b[2 * N], reversed[2 * N];
  int la = 0, m = 0;
  uint32_t x = 1;
  for (int i = 0; i < N; i++) {
    x = next(x);
    a[la++] = letter(x);
  }
  // The same letters, but of 20 one is dropped, one is replaced and one gets a new
  // letter behind it.
  x = 1;
  uint32_t y = 2;
  for (int i = 0; i < N; i++) {
    x = next(x);
    y = next(y);
    uint32_t kind = y % 20;
    if (kind == 0) continue;
    if (kind == 1) {
      b[m++] = letter(y);
    } else {
      b[m++] = letter(x);
      if (kind == 2) b[m++] = letter(y);
    }
  }
  printf("%d\n%d\n", la, m);

  // The letters of a diagonal are at rising positions in a and in the reversed b.
  for (int j = 0; j < m; j++) reversed[j] = b[m - 1 - j];
  // Element i of diagonal k is the cell in row i and column k - i (0 <= i <= la,
  // 0 <= k - i <= m).
  int16_t *d0 = calloc(la + 1, sizeof *d0), *d1 = calloc(la + 1, sizeof *d1);
  int16_t *d2 = calloc(la + 1, sizeof *d2);
  if (!d0 || !d1 || !d2) return 1;
  for (int k = 1; k <= la + m; k++) {
    // The cells that are in rows and columns from 1 on.
    int from = max(k - m, 1), to = min(k - 1, la);
    if (from <= to)
      diagonal(d0 + from, d1 + from - 1, d2 + from - 1, a + from - 1, reversed + m - k + from, to - from + 1);
    if (k <= m) d0[0] = (int16_t)k;
    if (k <= la) d0[k] = (int16_t)k;
    // The last column.
    if (k > m && (k - m) % 2500 == 0) printf("%d\n", d0[k - m]);
    int16_t *oldest = d2;
    d2 = d1;
    d1 = d0;
    d0 = oldest;
  }
  printf("%d\n", d1[la]);
  free(d0);
  free(d1);
  free(d2);
  return 0;
}
