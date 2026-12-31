// The few functions of the C library that the tests call, for a machine that has no headers of Windows. `../host.c` has the functions.
#pragma once
#include <stddef.h>
__declspec(dllimport) void *malloc(size_t n);
__declspec(dllimport) void *calloc(size_t n, size_t size);
__declspec(dllimport) void free(void *p);
__declspec(dllimport) void *realloc(void *p, size_t n);
__declspec(dllimport) long long strtoll(const char *s, char **end, int base);
__declspec(dllimport) int atoi(const char *s);
__declspec(dllimport) void exit(int status);
__declspec(dllimport) void abort(void);
__declspec(dllimport) int _crt_atexit(void (*f)(void));
#define atexit _crt_atexit
// What the compiler asks for where a file has floats.
__declspec(selectany) int _fltused = 1;
