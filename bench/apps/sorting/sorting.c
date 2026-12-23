// Sorts 300,000 records by two keys: the score, highest first, and then the name.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { N = 300000 };

typedef struct {
  char *name;
  int64_t score;
} Person;

static int64_t next(int64_t x) { return (x * 1366 + 150889) % 714025; }

// A consonant-like letter b..u and one of a..e, for 0 <= k < 100.
static char *syllable(char *s, int64_t k) {
  *s++ = (char)('b' + k / 5);
  *s++ = (char)('a' + k % 5);
  return s;
}

static char *name(int64_t x) {
  char *s = malloc(7);
  if (!s) abort();
  int64_t rest = x / 100;
  *syllable(syllable(syllable(s, x % 100), rest % 100), rest / 100) = 0;
  return s;
}

static int before(const void *x, const void *y) {
  const Person *a = x, *b = y;
  if (a->score != b->score) return a->score > b->score ? -1 : 1;
  return strcmp(a->name, b->name);
}

static int64_t mix(int64_t h, int64_t x) { return (h * 31 + x) & 0x7fffffff; }

int main(void) {
  Person *v = malloc(N * sizeof(Person));
  if (!v) abort();
  int64_t x = 5;
  for (int i = 0; i < N; i++) {
    int64_t y = next(x);
    x = next(y);
    v[i].name = name(y);
    v[i].score = x % 1000;
  }
  qsort(v, N, sizeof(Person), before);
  printf("%s %lld\n", v[0].name, (long long)v[0].score);
  printf("%s %lld\n", v[N - 1].name, (long long)v[N - 1].score);
  int64_t h = 0;
  for (int i = 0; i < N; i++) {
    h = mix(h, v[i].score);
    for (const char *s = v[i].name; *s; s++) h = mix(h, *s);
  }
  printf("%lld\n", (long long)h);
  for (int i = 0; i < N; i++) free(v[i].name);
  free(v);
  return 0;
}
