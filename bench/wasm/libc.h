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

void *memcpy(void *restrict to, const void *restrict from, size_t n);
void *memmove(void *to, const void *from, size_t n);
void *memset(void *to, int byte, size_t n);
int memcmp(const void *a, const void *b, size_t n);
size_t strlen(const char *s);

int printf(const char *format, ...);
int puts(const char *s);
#endif
