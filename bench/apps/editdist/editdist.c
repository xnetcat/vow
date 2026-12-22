// Levenshtein distance of two strings of about 10,000 bytes, with a two-row table.
// The second string is the first with random substitutions, deletions and insertions.
// A row holds columns 1..m; column 0 is the row number and lives in a variable.
// Prints both lengths, the distance after every 2,500 rows, and the distance.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { N = 10000 };

static int64_t next(int64_t x) { return (x * 1366 + 150889) % 714025; }
static uint8_t letter(int64_t x) { return (uint8_t)(97 + x / 7 % 4); }
static int64_t min(int64_t a, int64_t b) { return a < b ? a : b; }

int main(void) {
  static uint8_t a[N], b[2 * N];
  int la = 0, lb = 0;
  int64_t x = 1;
  for (int i = 0; i < N; i++) {
    x = next(x);
    a[la++] = letter(x);
  }
  // The same letters, but of 20 one is dropped, one is replaced and one gets a new
  // letter behind it.
  x = 1;
  int64_t y = 2;
  for (int i = 0; i < N; i++) {
    x = next(x);
    y = next(y);
    int64_t kind = y % 20;
    if (kind == 0) continue;
    if (kind == 1) {
      b[lb++] = letter(y);
    } else {
      b[lb++] = letter(x);
      if (kind == 2) b[lb++] = letter(y);
    }
  }
  printf("%d\n%d\n", la, lb);

  int m = lb;
  int64_t *prev = malloc(m * sizeof *prev), *cur = calloc(m, sizeof *cur);
  if (!prev || !cur) return 1;
  for (int j = 0; j < m; j++) prev[j] = j + 1;
  int64_t last = m;
  for (int i = 0; i < la; i++) {
    uint8_t c = a[i];
    int64_t diag = i, left = i + 1;
    for (int j = 0; j < m; j++) {
      int64_t up = prev[j];
      int64_t change = b[j] == c ? diag : diag + 1;
      int64_t v = min(change, min(up, left) + 1);
      cur[j] = v;
      diag = up;
      left = v;
    }
    last = left;
    if ((i + 1) % 2500 == 0) printf("%lld\n", (long long)last);
    int64_t *swap = prev;
    prev = cur;
    cur = swap;
  }
  printf("%lld\n", (long long)last);
  free(prev);
  free(cur);
  return 0;
}
