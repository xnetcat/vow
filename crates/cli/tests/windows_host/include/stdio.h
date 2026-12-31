#pragma once
#include <stdarg.h>
#include <stddef.h>
typedef struct file FILE;
__declspec(dllimport) FILE *__acrt_iob_func(unsigned k);
__declspec(dllimport) int __stdio_common_vsprintf(unsigned long long options, char *to, size_t room, const char *format, void *locale, va_list args);
__declspec(dllimport) int __stdio_common_vfprintf(unsigned long long options, FILE *to, const char *format, void *locale, va_list args);
__declspec(dllimport) int fflush(FILE *file);
__declspec(dllimport) int puts(const char *s);
#define stdout __acrt_iob_func(1)
#define stderr __acrt_iob_func(2)
static __inline int vsnprintf(char *to, size_t room, const char *format, va_list args) {
    return __stdio_common_vsprintf(2, to, room, format, 0, args);
}
static __inline int snprintf(char *to, size_t room, const char *format, ...) {
    va_list args;
    va_start(args, format);
    int n = vsnprintf(to, room, format, args);
    va_end(args);
    return n;
}
static __inline int printf(const char *format, ...) {
    va_list args;
    va_start(args, format);
    int n = __stdio_common_vfprintf(2, stdout, format, 0, args);
    va_end(args);
    return n;
}
