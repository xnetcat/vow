// Generates a JSON document of about 5 MB in memory, then 30 times validates it with a
// hand-written recursive parser that counts the values of every kind, the deepest nesting,
// the bytes in strings and the sum of the numbers in hundredths (an exponent is checked
// but not applied). Prints the length and the statistics summed over the thirty passes
// (tuned port).
//
// Tuned: zero bytes behind the text end every loop, so that the parser never compares a
// position with the length; strings are scanned eight bytes at a time; the text is grown
// once per record. The scan assumes a little-endian machine.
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

enum { ROOM = 512, PAD = 8 }; // a record is shorter than 300 bytes

static void push(Text *t, uint8_t c) {
  t->data[t->len++] = c;
}

static void lit(Text *t, const char *s) {
  size_t n = strlen(s);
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
  reserve(&s, ROOM);
  lit(&s, "[\n");
  int64_t x = 9;
  for (int i = 0; i < records; i++) {
    int64_t y = next(x);
    x = next(y);
    reserve(&s, ROOM);
    if (i) lit(&s, ",\n");
    record(&s, i, y, x);
  }
  reserve(&s, ROOM);
  lit(&s, "\n]\n");
  memset(s.data + s.len, 0, PAD);
  return s;
}

// The statistics: 0 objects, 1 arrays, 2 strings, 3 keys, 4 numbers, 5 true, 6 false,
// 7 null, 8 deepest nesting, 9 sum of the numbers, 10 bytes in strings and keys.
static int64_t st[11];

// The parsing functions return the position after what they read, or NULL on a syntax error.
// They need no length: the text ends with zero bytes, which no rule accepts.
typedef const uint8_t *Pos;

static inline Pos blanks(Pos p) {
  while (*p <= ' ' && (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t')) p++;
  return p;
}

static int is_hex(uint8_t c) {
  return (c >= '0' && c <= '9') || (c >= 'A' && c <= 'F') || (c >= 'a' && c <= 'f');
}

static Pos escape(Pos p) {
  switch (p[1]) {
  case 'n': case '"': case '\\': case '/': case 't': case 'r': case 'b': case 'f':
    return p + 2;
  case 'u':
    for (int k = 2; k < 6; k++)
      if (!is_hex(p[k])) return NULL;
    return p + 6;
  default:
    return NULL;
  }
}

#define EACH(b) (0x0101010101010101u * (b))

// A string after its opening quote; its length in the source is added to st[10].
static inline Pos string(Pos from) {
  Pos p = from;
  for (;;) {
    // The first quote, backslash or control character among eight bytes: a borrow can only
    // mark a wrong byte behind a right one.
    uint64_t w;
    memcpy(&w, p, 8);
    uint64_t quote = w ^ EACH('"'), slash = w ^ EACH('\\');
    uint64_t hit = (((quote - EACH(1)) & ~quote) | ((slash - EACH(1)) & ~slash) | ((w - EACH(32)) & ~w)) & EACH(128);
    if (!hit) {
      p += 8;
      continue;
    }
    p += __builtin_ctzll(hit) / 8;
    if (*p == '"') {
      st[10] += p - from;
      return p + 1;
    }
    if (*p != '\\' || !(p = escape(p))) return NULL;
  }
}

static inline int is_digit(uint8_t c) { return (uint8_t)(c - '0') < 10; }

// Digits, at least one, as a number.
static inline Pos digits(Pos p, uint64_t *value) {
  if (!is_digit(*p)) return NULL;
  uint64_t v = 0;
  do v = v * 10 + (uint64_t)(*p++ - '0');
  while (is_digit(*p));
  *value = v;
  return p;
}

// The digits after a point, at least one, in hundredths.
static inline Pos fraction(Pos p, uint64_t *value) {
  if (!is_digit(*p)) return NULL;
  uint64_t v = 10 * (uint64_t)(*p++ - '0');
  if (is_digit(*p)) v += (uint64_t)(*p++ - '0');
  while (is_digit(*p)) p++;
  *value = v;
  return p;
}

// A number without its sign, in hundredths; an exponent is checked, not applied.
static inline Pos number(Pos from, uint64_t *value) {
  uint64_t v, f = 0, ignored;
  Pos p = digits(from, &v);
  if (!p || (*from == '0' && p != from + 1)) return NULL; // a leading zero stands alone
  if (*p == '.' && !(p = fraction(p + 1, &f))) return NULL;
  *value = v * 100 + f;
  if (*p != 'e' && *p != 'E') return p;
  p++;
  return digits(p + (*p == '+' || *p == '-'), &ignored);
}

// The value at `p`, which is `depth` levels deep. Nesting is limited to 1,000 levels.
static Pos value(Pos p, int64_t depth) {
  uint8_t c = *p;
  switch (c) {
  case '"':
    st[2]++;
    return string(p + 1);
  case '{':
  case '[': {
    if (depth >= 1000) return NULL;
    int object = c == '{';
    uint8_t close = object ? '}' : ']';
    st[!object]++;
    if (st[8] < depth + 1) st[8] = depth + 1;
    p = blanks(p + 1);
    if (*p == close) return p + 1;
    for (;;) {
      if (object) {
        if (*p != '"' || !(p = string(p + 1))) return NULL;
        p = blanks(p);
        if (*p != ':') return NULL;
        p = blanks(p + 1);
        st[3]++;
      }
      if (!(p = value(p, depth + 1))) return NULL;
      p = blanks(p);
      if (*p != ',') return *p == close ? p + 1 : NULL;
      p = blanks(p + 1);
    }
  }
  case 't':
    st[5]++;
    return memcmp(p, "true", 4) == 0 ? p + 4 : NULL;
  case 'f':
    st[6]++;
    return memcmp(p, "false", 5) == 0 ? p + 5 : NULL;
  case 'n':
    st[7]++;
    return memcmp(p, "null", 4) == 0 ? p + 4 : NULL;
  default: {
    uint64_t v;
    if (!(p = number(p + (c == '-'), &v))) return NULL;
    st[4]++;
    st[9] += (int64_t)(c == '-' ? 0 - v : v);
    return p;
  }
  }
}

// The whole document: one value and nothing after it.
static int parse(const Text *t) {
  Pos p = value(blanks(t->data), 0);
  return p && blanks(p) == t->data + t->len;
}

int main(void) {
  Text t = document(20000);
  printf("%zu\n", t.len);
  for (int pass = 0; pass < 30; pass++) {
    if (!parse(&t)) {
      puts("syntax error");
      break;
    }
  }
  for (int k = 0; k < 11; k++) printf("%lld\n", (long long)st[k]);
  free(t.data);
  return 0;
}
