// Word frequencies: generates about 12 MB of text, counts its words in an open-addressing
// hash table with linear probing, and prints the ten most frequent (tuned port).
//
// Tuned: a slot holds the first eight letters of its word instead of the hash and the
// length, so that a lookup reads one slot of 16 bytes (the plain port: 32 bytes, then the
// text where the word was first seen, through a call of memcmp). The text is allocated once,
// the third syllable is written without a branch, and zero bytes end it. The first letters
// are read as a little-endian number.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { WORDS = 2000000, SLOTS = 65536, PAD = 8 };

typedef struct {
  uint8_t *data;
  uint32_t len;
} Text;

static uint32_t next(uint32_t x) { return (x * 1366 + 150889) % 714025; }

// A consonant-like letter b..u and one of a..e, for 0 <= k < 100.
static inline void syllable(uint8_t *p, uint32_t k) {
  p[0] = (uint8_t)(98 + k / 5);
  p[1] = (uint8_t)(97 + k % 5);
}

// Half of the words are among 100, three in ten among 3,000, the rest among 30,000. A word
// is two syllables, or three from 10,000 on.
static Text text(int words) {
  Text t = {malloc((size_t)words * 7 + PAD), 0};
  if (!t.data) exit(1);
  uint8_t *p = t.data;
  uint32_t x = 5;
  for (int i = 0, column = 0; i < words; i++) {
    uint32_t y = next(x);
    x = next(y);
    uint32_t kind = y % 10;
    uint32_t id = x % (kind < 5 ? 100 : kind < 8 ? 3000 : 30000);
    uint32_t rest = id / 100;
    // The third syllable is always written, and overwritten when the word has only two.
    syllable(p, id % 100);
    syllable(p + 2, rest % 100);
    syllable(p + 4, rest / 100);
    p += id >= 10000 ? 6 : 4;
    int end = ++column == 12;
    if (end) column = 0;
    *p++ = end ? '\n' : ' ';
  }
  memset(p, 0, PAD);
  t.len = (uint32_t)(p - t.data);
  return t;
}

static inline int is_letter(uint8_t c) { return (uint8_t)(c - 'a') < 26; }

// A word of the text (by position), its first eight letters (zero after its end) and its
// count; a count of 0 is an empty slot.
typedef struct {
  uint64_t head;
  uint32_t start, count;
} Slot;

static inline void add(const uint8_t *t, Slot *table, uint32_t start, uint32_t len, uint32_t hash) {
  uint64_t head;
  memcpy(&head, t + start, 8);
  if (len < 8) head &= ~(~(uint64_t)0 << 8 * len);
  for (uint32_t i = hash % SLOTS;; i = (i + 1) % SLOTS) {
    Slot *s = &table[i];
    if (s->head == head &&
        (len < 8 || (memcmp(t + start, t + s->start, len) == 0 && !is_letter(t[s->start + len])))) {
      s->count++;
      return;
    }
    if (s->count == 0) {
      *s = (Slot){head, start, 1};
      return;
    }
  }
}

static void count_words(const Text *t, Slot *table) {
  const uint8_t *s = t->data;
  uint32_t i = 0;
  while (i < t->len) {
    if (!is_letter(s[i])) {
      i++;
      continue;
    }
    uint32_t start = i, h = s[i++];
    while (is_letter(s[i])) h = h * 31 + s[i++];
    add(s, table, start, i - start, h);
  }
}

// The number of letters from p on.
static int length(const uint8_t *p) {
  int n = 0;
  while (is_letter(p[n])) n++;
  return n;
}

// Prints the ten most frequent words (earlier words first among equals).
static void top(const uint8_t *t, const Slot *table, int left) {
  uint32_t limit = 1000000000, after = UINT32_MAX;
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
    printf("%.*s %u\n", length(t + best->start), (const char *)t + best->start, best->count);
    limit = best->count;
    after = best->start;
  }
}

int main(void) {
  Text t = text(WORDS);
  printf("%u\n", t.len);
  Slot *table = calloc(SLOTS, sizeof *table);
  if (!table) return 1;
  count_words(&t, table);
  uint32_t words = 0, distinct = 0;
  for (int i = 0; i < SLOTS; i++) {
    words += table[i].count;
    distinct += table[i].count != 0;
  }
  printf("%u\n%u\n", words, distinct);
  top(t.data, table, 10);
  free(table);
  free(t.data);
  return 0;
}
