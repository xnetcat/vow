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

_Noreturn void abort(void) { exit(134); }

/* The operations of the system that std/sys.vow uses, by their Linux numbers; a result below 0
   is the negative of an error number. */
__attribute__((import_module("vow"), import_name("sys")))
long long sys(long long op, long long a, long long b, long long c, long long d, long long e, long long f);

int errno;

static long long result(long long r) {
  if (r >= 0) return r;
  errno = (int)-r;
  return -1;
}

int open(const char *path, int flags, ...) { return (int)result(sys(2, (long long)(uintptr_t)path, flags, 0, 0, 0, 0)); }
ssize_t read(int fd, void *to, size_t n) { return (ssize_t)result(sys(0, fd, (long long)(uintptr_t)to, (long long)n, 0, 0, 0)); }
int close(int fd) { return (int)result(sys(3, fd, 0, 0, 0, 0, 0)); }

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

int strcmp(const char *a, const char *b) {
  for (; *a && *a == *b; a++) b++;
  return (unsigned char)*a - (unsigned char)*b;
}

/* A merge sort, as in glibc: the halves into `with`, then together again. */
static void sort(char *base, size_t n, size_t size, int (*compare)(const void *, const void *), char *with) {
  if (n < 2) return;
  size_t half = n / 2;
  char *right = base + half * size, *end = base + n * size;
  sort(base, half, size, compare, with);
  sort(right, n - half, size, compare, with);
  char *a = with, *a_end = with + half * size, *to = base;
  memcpy(with, base, half * size);
  while (a < a_end && right < end) {
    if (compare(a, right) <= 0) memcpy(to, a, size), a += size;
    else memcpy(to, right, size), right += size;
    to += size;
  }
  memcpy(to, a, (size_t)(a_end - a));
}

void qsort(void *base, size_t n, size_t size, int (*compare)(const void *, const void *)) {
  char *with = malloc(n * size + 1);
  if (!with) abort();
  sort(base, n, size, compare, with);
  free(with);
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

__attribute__((noinline)) static size_t decimal(char *to, unsigned long long value, size_t least) {
  char digits[24];
  size_t k = 0, n = 0;
  do digits[k++] = (char)('0' + value % 10);
  while ((value /= 10) || k < least);
  while (k) to[n++] = digits[--k];
  return n;
}

/* Conversions: %s, %.*s, %d, %u, %zu, %lld, and %.9f of small numbers. Output goes to the host line by line. */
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
    if (f[0] == '.' && f[1] == '9' && f[2] == 'f') {
      f += 2;
      double x = va_arg(args, double);
      if (x < 0) line[n++] = '-';
      unsigned long long scaled = (unsigned long long)((x < 0 ? -x : x) * 1e9 + 0.5);
      n += decimal(line + n, scaled / 1000000000, 1);
      line[n++] = '.';
      n += decimal(line + n, scaled % 1000000000, 9);
      continue;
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
    if (value < 0) line[n++] = '-';
    n += decimal(line + n, value < 0 ? 0ull - (unsigned long long)value : (unsigned long long)value, 1);
  }
  va_end(args);
  print_bytes(line, n);
  return (int)n;
}

int puts(const char *s) { return printf("%s\n", s); }
