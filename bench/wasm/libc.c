/* See libc.h. Compiled together with a benchmark, for the loader in
   crates/cli/tests/run_wasm.mjs. */
#include "libc.h"
#include <stdarg.h>

__attribute__((import_module("vow"), import_name("print_bytes"))) void print_bytes(const char *at, size_t n);
__attribute__((import_module("vow"), import_name("abort"))) void host_abort(long long code);

_Noreturn void exit(int code) {
  host_abort(code);
  __builtin_unreachable();
}

void *memcpy(void *restrict to, const void *restrict from, size_t n) { return __builtin_memcpy(to, from, n); }
void *memmove(void *to, const void *from, size_t n) { return __builtin_memmove(to, from, n); }
void *memset(void *to, int byte, size_t n) { return __builtin_memset(to, byte, n); }

int memcmp(const void *a, const void *b, size_t n) {
  const unsigned char *x = a, *y = b;
  for (; n && *x == *y; n--) x++, y++;
  return n ? *x - *y : 0;
}

size_t strlen(const char *s) {
  size_t n = 0;
  while (s[n]) n++;
  return n;
}

/* An allocator with one free list for each size: multiples of 16 up to 1 KiB, then powers of
   two. Blocks are never split or merged, which is enough here and as fast as it gets. The
   word before a block is the number of its list. */
#define SMALL 64
static void *lists[SMALL + 32];
static char *top, *end;
extern char __heap_base;

static size_t list_of(size_t n) {
  size_t units = (n + 8 + 15) / 16;
  return units < SMALL ? units : SMALL + 32 - (size_t)__builtin_clz((unsigned)(n + 8 - 1));
}

static size_t size_of(size_t list) { return list < SMALL ? list * 16 : (size_t)1 << (list - SMALL); }

void *malloc(size_t n) {
  size_t list = list_of(n);
  void *p = lists[list];
  if (p) {
    lists[list] = *(void **)p;
    return p;
  }
  size_t size = size_of(list);
  if (!top) top = end = (char *)(((uintptr_t)&__heap_base + 15) & ~(uintptr_t)15);
  while ((size_t)(end - top) < size) {
    size_t pages = (size + 65535) / 65536;
    char *more = (char *)(__builtin_wasm_memory_grow(0, pages) * 65536);
    if ((intptr_t)more == -65536) return 0;
    if (end != more && end < more) top = end = more; /* the part of the first page past the data */
    end = more + pages * 65536;
  }
  char *block = top;
  top += size;
  *(size_t *)block = list;
  return block + 8;
}

void free(void *p) {
  if (!p) return;
  size_t list = *(size_t *)((char *)p - 8);
  *(void **)p = lists[list];
  lists[list] = p;
}

void *calloc(size_t n, size_t size) {
  void *p = malloc(n * size);
  return p ? memset(p, 0, n * size) : 0;
}

void *realloc(void *p, size_t n) {
  if (!p) return malloc(n);
  size_t have = size_of(*(size_t *)((char *)p - 8)) - 8;
  if (n <= have) return p;
  void *q = malloc(n);
  if (!q) return 0;
  memcpy(q, p, have);
  free(p);
  return q;
}

/* Conversions: %s, %.*s, %d, %u, %zu and %lld. Output goes to the host line by line. */
int printf(const char *format, ...) {
  static char line[4096];
  size_t n = 0;
  va_list args;
  va_start(args, format);
  for (const char *f = format; *f; f++) {
    if (*f != '%') {
      line[n++] = *f;
      continue;
    }
    f++;
    size_t most = sizeof line;
    if (f[0] == '.' && f[1] == '*') {
      most = (size_t)va_arg(args, int);
      f += 2;
    }
    if (*f == 's') {
      const char *s = va_arg(args, const char *);
      while (most-- && *s && n < sizeof line - 32) line[n++] = *s++;
      continue;
    }
    long long value;
    if (*f == 'l') {
      f += 2;
      value = va_arg(args, long long);
    } else if (*f == 'z') {
      f++;
      value = (long long)va_arg(args, size_t);
    } else {
      value = *f == 'u' ? (long long)va_arg(args, unsigned) : va_arg(args, int);
    }
    char digits[24];
    size_t k = 0;
    unsigned long long left = value < 0 ? 0ull - (unsigned long long)value : (unsigned long long)value;
    do digits[k++] = (char)('0' + left % 10);
    while (left /= 10);
    if (value < 0) line[n++] = '-';
    while (k) line[n++] = digits[--k];
  }
  va_end(args);
  print_bytes(line, n);
  return (int)n;
}

int puts(const char *s) { return printf("%s\n", s); }
