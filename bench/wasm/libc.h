/* The part of the C library the benchmarks use, for clang's wasm32 target, which comes
   without one. The standard headers here all include this file. */
#ifndef VOW_BENCH_LIBC_H
#define VOW_BENCH_LIBC_H
#include <stddef.h>
#include <stdint.h>

#define EXIT_FAILURE 1
#define EXIT_SUCCESS 0

void *malloc(size_t n);
void *calloc(size_t n, size_t size);
void *realloc(void *p, size_t n);
void free(void *p);
_Noreturn void exit(int code);
_Noreturn void abort(void);
void qsort(void *base, size_t n, size_t size, int (*compare)(const void *, const void *));

void *memcpy(void *restrict to, const void *restrict from, size_t n);
void *memmove(void *to, const void *from, size_t n);
void *memset(void *to, int byte, size_t n);
int memcmp(const void *a, const void *b, size_t n);
size_t strlen(const char *s);
int strcmp(const char *a, const char *b);

static inline double sqrt(double x) { return __builtin_sqrt(x); }

typedef intptr_t ssize_t;
extern int errno;
#define EINTR 4
#define O_RDONLY 0
int open(const char *path, int flags, ...);
ssize_t read(int fd, void *to, size_t n);
int close(int fd);

int printf(const char *format, ...);
int puts(const char *s);
#endif
