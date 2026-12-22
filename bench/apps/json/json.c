// Generates a JSON document of about 5 MB in memory, then 30 times validates it with a
// hand-written recursive parser that counts the values of every kind, the deepest nesting,
// the bytes in strings and the sum of the numbers in hundredths (an exponent is checked
// but not applied). Prints the length and the statistics summed over the ten passes.
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
  uint8_t *data;
  size_t len, cap;
} Text;

static void reserve(Text *t, size_t more) {
  if (t->len + more <= t->cap) return;
  while (t->len + more > t->cap) t->cap = t->cap ? 2 * t->cap : 64;
  t->data = realloc(t->data, t->cap);
  if (!t->data) exit(1);
}

static void push(Text *t, uint8_t c) {
  reserve(t, 1);
  t->data[t->len++] = c;
}

static void lit(Text *t, const char *s) {
  size_t n = strlen(s);
  reserve(t, n);
  memcpy(t->data + t->len, s, n);
  t->len += n;
}

static void push_i64(Text *t, int64_t v) {
  char buf[24];
  char *end = buf + sizeof buf, *p = end;
  uint64_t u = v < 0 ? 0 - (uint64_t)v : (uint64_t)v;
  do {
    *--p = (char)('0' + u % 10);
    u /= 10;
  } while (u);
  if (v < 0) *--p = '-';
  size_t n = (size_t)(end - p);
  reserve(t, n);
  memcpy(t->data + t->len, p, n);
  t->len += n;
}

static int64_t next(int64_t x) { return (x * 1366 + 150889) % 714025; }

// 4 to 11 letters, sometimes with escapes.
static void name(Text *t, int64_t x) {
  int64_t n = 4 + x % 8, y = x;
  for (int64_t i = 0; i < n; i++) {
    push(t, (uint8_t)(97 + y % 26));
    y /= 3;
  }
  if (x % 16 == 3) lit(t, "\\n\\\"\\u00e9");
}

static void repeat(Text *t, uint8_t b, int64_t n) {
  for (int64_t i = 0; i < n; i++) push(t, b);
}

static void record(Text *s, int64_t id, int64_t x, int64_t y) {
  lit(s, "{\"id\": ");
  push_i64(s, id);
  lit(s, ", \"name\": \"");
  name(s, x);
  lit(s, "\", \"score\": ");
  if (x % 3 == 0) lit(s, "-");
  push_i64(s, x % 1000);
  lit(s, ".");
  push(s, (uint8_t)(48 + y / 10 % 10));
  push(s, (uint8_t)(48 + y % 10));
  lit(s, ", \"tags\": [\"");
  name(s, y);
  lit(s, "\", \"");
  name(s, x / 2);
  lit(s, "\"], \"active\": ");
  lit(s, y % 2 == 0 ? "true" : "false");
  lit(s, ", \"parent\": null, \"pos\": {\"x\": ");
  push_i64(s, x % 640);
  lit(s, ", \"y\": ");
  push_i64(s, 0 - y % 480);
  int64_t depth = y / 7 % 9;
  lit(s, "}, \"path\": [");
  repeat(s, '[', depth);
  push_i64(s, depth);
  repeat(s, ']', depth);
  lit(s, "]}");
}

static Text document(int records) {
  Text s = {0};
  lit(&s, "[\n");
  int64_t x = 9;
  for (int i = 0; i < records; i++) {
    int64_t y = next(x);
    x = next(y);
    if (i) lit(&s, ",\n");
    record(&s, i, y, x);
  }
  lit(&s, "\n]\n");
  return s;
}

// The statistics: 0 objects, 1 arrays, 2 strings, 3 keys, 4 numbers, 5 true, 6 false,
// 7 null, 8 deepest nesting, 9 sum of the numbers, 10 bytes in strings and keys.
typedef struct {
  const uint8_t *s;
  size_t len;
  int64_t stats[11];
} Parser;

// The parsing functions return the position after what they read, or -1 on a syntax error.

static ptrdiff_t blanks(const Parser *p, size_t i) {
  while (i < p->len) {
    uint8_t c = p->s[i];
    if (c > 32 || !(c == ' ' || c == '\n' || c == '\r' || c == '\t')) break;
    i++;
  }
  return (ptrdiff_t)i;
}

static int is_hex(uint8_t c) {
  return (c >= '0' && c <= '9') || (c >= 'A' && c <= 'F') || (c >= 'a' && c <= 'f');
}

static int is_escape(uint8_t c) {
  return c == 'n' || c == '"' || c == '\\' || c == '/' || c == 't' || c == 'r' || c == 'b' ||
         c == 'f';
}

// A string after its opening quote; *n is its length in the source.
static ptrdiff_t string(const Parser *p, size_t from, int64_t *n) {
  size_t i = from;
  while (i < p->len) {
    uint8_t c = p->s[i];
    if (c == '"') {
      *n = (int64_t)(i - from);
      return (ptrdiff_t)i + 1;
    }
    if (c == '\\') {
      if (i + 1 >= p->len) return -1;
      uint8_t e = p->s[i + 1];
      if (e == 'u') {
        i += 2;
        for (int k = 0; k < 4; k++, i++)
          if (i >= p->len || !is_hex(p->s[i])) return -1;
      } else if (is_escape(e)) {
        i += 2;
      } else {
        return -1;
      }
    } else if (c < 32) {
      return -1;
    } else {
      i++;
    }
  }
  return -1;
}

static int is_digit(uint8_t c) { return c >= '0' && c <= '9'; }

// Digits, at least one, as a number.
static ptrdiff_t digits(const Parser *p, size_t from, int64_t *value) {
  size_t i = from;
  int64_t v = 0;
  while (i < p->len && is_digit(p->s[i])) v = v * 10 + (p->s[i++] - '0');
  *value = v;
  return i == from ? -1 : (ptrdiff_t)i;
}

// The digits after a point, at least one, in hundredths.
static ptrdiff_t fraction(const Parser *p, size_t from, int64_t *value) {
  size_t i = from;
  int64_t v = 0, unit = 10;
  while (i < p->len && is_digit(p->s[i])) {
    v += unit * (p->s[i++] - '0');
    unit /= 10;
  }
  *value = v;
  return i == from ? -1 : (ptrdiff_t)i;
}

// An optional exponent: checked, not applied.
static ptrdiff_t exponent(const Parser *p, size_t from) {
  if (from >= p->len || (p->s[from] != 'e' && p->s[from] != 'E')) return (ptrdiff_t)from;
  if (from + 1 >= p->len) return -1;
  uint8_t e = p->s[from + 1];
  int64_t ignored;
  return digits(p, from + (e == '+' || e == '-' ? 2 : 1), &ignored);
}

// A number without its sign, in hundredths.
static ptrdiff_t number(const Parser *p, size_t from, int64_t *value) {
  int64_t v;
  ptrdiff_t i = digits(p, from, &v);
  if (i < 0) return -1;
  // A leading zero stands alone.
  if (p->s[from] == '0' && from + 1 < (size_t)i) return -1;
  v *= 100;
  if ((size_t)i < p->len && p->s[i] == '.') {
    int64_t f;
    i = fraction(p, (size_t)i + 1, &f);
    if (i < 0) return -1;
    v += f;
  }
  *value = v;
  return exponent(p, (size_t)i);
}

static ptrdiff_t keyword(const Parser *p, size_t from, const char *w) {
  size_t n = strlen(w);
  if (p->len - from < n || memcmp(p->s + from, w, n) != 0) return -1;
  return (ptrdiff_t)(from + n);
}

// A key, its colon and the blanks around it; *n is the length of the key.
static ptrdiff_t key(const Parser *p, size_t from, int64_t *n) {
  if (from >= p->len || p->s[from] != '"') return -1;
  ptrdiff_t i = string(p, from + 1, n);
  if (i < 0) return -1;
  i = blanks(p, (size_t)i);
  if ((size_t)i >= p->len || p->s[i] != ':') return -1;
  return blanks(p, (size_t)i + 1);
}

// What follows an element: a comma (then *end is 0 and the result is the position of the
// next element) or the closing byte (then *end is 1).
static ptrdiff_t separator(const Parser *p, size_t from, uint8_t closing, int *end) {
  size_t i = (size_t)blanks(p, from);
  if (i >= p->len) return -1;
  uint8_t c = p->s[i];
  if (c == ',') {
    *end = 0;
    return blanks(p, i + 1);
  }
  if (c != closing) return -1;
  *end = 1;
  return (ptrdiff_t)i + 1;
}

// The value at `from`, which is `depth` levels deep. Nesting is limited to 1,000 levels.
static ptrdiff_t value(Parser *p, size_t from, int64_t depth) {
  if (from >= p->len) return -1;
  int64_t *st = p->stats;
  uint8_t c = p->s[from];
  if (c == '"') {
    int64_t n;
    ptrdiff_t i = string(p, from + 1, &n);
    if (i < 0) return -1;
    st[2]++;
    st[10] += n;
    return i;
  }
  if (c == '{' || c == '[') {
    if (depth >= 1000) return -1;
    int object = c == '{';
    uint8_t close = object ? '}' : ']';
    st[object ? 0 : 1]++;
    if (st[8] < depth + 1) st[8] = depth + 1;
    ptrdiff_t i = blanks(p, from + 1);
    if ((size_t)i < p->len && p->s[i] == close) return i + 1;
    for (;;) {
      if (object) {
        int64_t n;
        i = key(p, (size_t)i, &n);
        if (i < 0) return -1;
        st[3]++;
        st[10] += n;
      }
      i = value(p, (size_t)i, depth + 1);
      if (i < 0) return -1;
      int end;
      i = separator(p, (size_t)i, close, &end);
      if (i < 0 || end) return i;
    }
  }
  if (c == 't') {
    st[5]++;
    return keyword(p, from, "true");
  }
  if (c == 'f') {
    st[6]++;
    return keyword(p, from, "false");
  }
  if (c == 'n') {
    st[7]++;
    return keyword(p, from, "null");
  }
  int64_t v;
  ptrdiff_t i = number(p, c == '-' ? from + 1 : from, &v);
  if (i < 0) return -1;
  st[4]++;
  st[9] += c == '-' ? -v : v;
  return i;
}

// The whole document: one value and nothing after it.
static int parse(Parser *p) {
  ptrdiff_t i = value(p, (size_t)blanks(p, 0), 0);
  return i >= 0 && (size_t)blanks(p, (size_t)i) == p->len;
}

int main(void) {
  Text t = document(20000);
  printf("%zu\n", t.len);
  Parser p = {t.data, t.len, {0}};
  for (int pass = 0; pass < 30; pass++) {
    if (!parse(&p)) {
      puts("syntax error");
      break;
    }
  }
  for (int k = 0; k < 11; k++) printf("%lld\n", (long long)p.stats[k]);
  free(t.data);
  return 0;
}
