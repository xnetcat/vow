// A hash map from numbers to numbers: three million updates, three million lookups of which
// half find nothing, half a million removals and a million more updates.
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

// C has no hash map, so this is the usual one: open addressing with linear probing, at most
// three quarters full, removal by shifting back.
typedef struct {
  int64_t key;
  int64_t value;
} Entry;

typedef struct {
  Entry *entries;
  bool *used;
  size_t cap, len;
} Map;

static size_t home(const Map *m, int64_t key) {
  uint64_t h = (uint64_t)key * 0x9e3779b97f4a7c15u;
  return (h ^ (h >> 32)) & (m->cap - 1);
}

static void *allocate(size_t n, size_t size) {
  void *p = calloc(n, size);
  if (!p) abort();
  return p;
}

static Map map_new(size_t cap) {
  Map m = {allocate(cap, sizeof(Entry)), allocate(cap, sizeof(bool)), cap, 0};
  return m;
}

static void map_free(Map *m) {
  free(m->entries);
  free(m->used);
}

// The slot of the key, or the empty slot where it would go.
static size_t slot(const Map *m, int64_t key) {
  size_t i = home(m, key);
  while (m->used[i] && m->entries[i].key != key) i = (i + 1) & (m->cap - 1);
  return i;
}

static void grow(Map *m) {
  Map big = map_new(2 * m->cap);
  for (size_t i = 0; i < m->cap; i++) {
    if (!m->used[i]) continue;
    size_t j = slot(&big, m->entries[i].key);
    big.used[j] = true;
    big.entries[j] = m->entries[i];
  }
  big.len = m->len;
  map_free(m);
  *m = big;
}

// The value of the key, which is added with the value 0 if it is not there.
static int64_t *map_at(Map *m, int64_t key) {
  size_t i = slot(m, key);
  if (!m->used[i]) {
    if (4 * (m->len + 1) > 3 * m->cap) {
      grow(m);
      i = slot(m, key);
    }
    m->used[i] = true;
    m->entries[i].key = key;
    m->entries[i].value = 0;
    m->len++;
  }
  return &m->entries[i].value;
}

static bool map_get(const Map *m, int64_t key, int64_t *value) {
  size_t i = slot(m, key);
  if (!m->used[i]) return false;
  *value = m->entries[i].value;
  return true;
}

static bool map_remove(Map *m, int64_t key, int64_t *value) {
  size_t i = slot(m, key);
  if (!m->used[i]) return false;
  *value = m->entries[i].value;
  size_t mask = m->cap - 1;
  for (size_t j = (i + 1) & mask; m->used[j]; j = (j + 1) & mask) {
    // An entry may move back to the hole unless its home lies after the hole.
    if (((j - home(m, m->entries[j].key)) & mask) >= ((j - i) & mask)) {
      m->entries[i] = m->entries[j];
      i = j;
    }
  }
  m->used[i] = false;
  m->len--;
  return true;
}

static int64_t next(int64_t x) { return (x * 1366 + 150889) % 714025; }

static int64_t count(Map *m, int64_t x, int64_t n) {
  for (int64_t i = 0; i < n; i++) {
    x = next(x);
    *map_at(m, x % 250000) += i % 7;
  }
  return x;
}

static void report(const Map *m, int64_t sum) {
  int64_t all = 0;
  for (size_t i = 0; i < m->cap; i++)
    if (m->used[i]) all += m->entries[i].key * m->entries[i].value;
  printf("%lld\n%zu\n%lld\n", (long long)sum, m->len, (long long)all);
}

int main(void) {
  Map m = map_new(16);
  int64_t x = count(&m, 5, 3000000), sum = 0, value;
  for (int i = 0; i < 3000000; i++) {
    x = next(x);
    if (map_get(&m, x % 500000, &value)) sum += value;
  }
  report(&m, sum);
  sum = 0;
  for (int i = 0; i < 500000; i++) {
    x = next(x);
    if (map_remove(&m, x % 250000, &value)) sum += value;
  }
  report(&m, sum);
  count(&m, x, 1000000);
  report(&m, 0);
  map_free(&m);
  return 0;
}
