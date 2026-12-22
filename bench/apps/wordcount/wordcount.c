// Word frequencies: generates about 12 MB of text, counts its words in an open-addressing
// hash table with linear probing, and prints the ten most frequent.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { WORDS = 2000000, SLOTS = 65536 };

typedef struct {
  uint8_t *data;
  size_t len, cap;
} Text;

static void push(Text *t, uint8_t c) {
  if (t->len == t->cap) {
    t->cap = t->cap ? 2 * t->cap : 64;
    t->data = realloc(t->data, t->cap);
    if (!t->data) exit(1);
  }
  t->data[t->len++] = c;
}

static int64_t next(int64_t x) { return (x * 1366 + 150889) % 714025; }

// A consonant-like letter b..u and one of a..e, for 0 <= k < 100.
static void syllable(Text *t, int64_t k) {
  push(t, (uint8_t)(98 + k / 5));
  push(t, (uint8_t)(97 + k % 5));
}

// Word number id (below 30,000): two syllables, or three from 10,000 on.
static void word(Text *t, int64_t id) {
  syllable(t, id % 100);
  int64_t rest = id / 100;
  syllable(t, rest % 100);
  if (id >= 10000) syllable(t, rest / 100);
}

// Half of the words are among 100, three in ten among 3,000, the rest among 30,000.
static Text text(int words) {
  Text t = {0};
  int64_t x = 5;
  for (int i = 0; i < words; i++) {
    int64_t y = next(x);
    x = next(y);
    int64_t kind = y % 10;
    word(&t, x % (kind < 5 ? 100 : kind < 8 ? 3000 : 30000));
    push(&t, i % 12 == 11 ? '\n' : ' ');
  }
  return t;
}

// A word of the text (by position), its hash and its count; a count of 0 is an empty slot.
typedef struct {
  int64_t start, len, hash, count;
} Slot;

static void add(const uint8_t *t, Slot *table, int64_t start, int64_t len, int64_t hash) {
  for (size_t i = (uint64_t)hash % SLOTS;; i = (i + 1) % SLOTS) {
    Slot *s = &table[i];
    if (s->count == 0) {
      *s = (Slot){start, len, hash, 1};
      return;
    }
    if (s->hash == hash && s->len == len && memcmp(t + start, t + s->start, (size_t)len) == 0) {
      s->count++;
      return;
    }
  }
}

static int is_letter(uint8_t c) { return c >= 'a' && c <= 'z'; }

static void count_words(const Text *t, Slot *table) {
  size_t i = 0;
  while (i < t->len) {
    if (!is_letter(t->data[i])) {
      i++;
      continue;
    }
    size_t start = i;
    int64_t h = t->data[i++];
    while (i < t->len && is_letter(t->data[i])) h = h * 31 + t->data[i++];
    add(t->data, table, (int64_t)start, (int64_t)(i - start), h);
  }
}

// Prints the ten most frequent words (earlier words first among equals).
static void top(const uint8_t *t, const Slot *table, int left) {
  int64_t limit = 1000000000, after = -1;
  for (; left > 0; left--) {
    const Slot *best = NULL;
    for (int i = 0; i < SLOTS; i++) {
      const Slot *s = &table[i];
      if (s->count == 0) continue;
      if (!(s->count == limit ? after < s->start : s->count < limit)) continue;
      if (!best || (s->count == best->count ? s->start < best->start : best->count < s->count))
        best = s;
    }
    if (!best) break;
    printf("%.*s %lld\n", (int)best->len, (const char *)t + best->start, (long long)best->count);
    limit = best->count;
    after = best->start;
  }
}

int main(void) {
  Text t = text(WORDS);
  printf("%zu\n", t.len);
  Slot *table = calloc(SLOTS, sizeof *table);
  if (!table) return 1;
  count_words(&t, table);
  int64_t words = 0, distinct = 0;
  for (int i = 0; i < SLOTS; i++) {
    words += table[i].count;
    distinct += table[i].count != 0;
  }
  printf("%lld\n%lld\n", (long long)words, (long long)distinct);
  top(t.data, table, 10);
  free(table);
  free(t.data);
  return 0;
}
