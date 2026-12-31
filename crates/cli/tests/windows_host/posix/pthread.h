// The few functions of POSIX that the tests of libraries use, with those of Windows.
#pragma once
#include <stddef.h>
#include <stdlib.h>
typedef void *pthread_t;
typedef struct { size_t stack; } pthread_attr_t;
struct pthread_start { void *(*f)(void *); void *data, *result; };
__declspec(dllimport) void *CreateThread(void *security, size_t stack, unsigned long (*f)(void *), void *data, unsigned long flags, unsigned long *id);
__declspec(dllimport) unsigned long WaitForSingleObject(void *thread, unsigned long ms);
__declspec(dllimport) int CloseHandle(void *thread);
static __inline unsigned long pthread_run(void *given) {
    struct pthread_start *s = given;
    s->result = s->f(s->data);
    return 0;
}
static __inline int pthread_attr_init(pthread_attr_t *a) { a->stack = 0; return 0; }
static __inline int pthread_attr_destroy(pthread_attr_t *a) { (void)a; return 0; }
static __inline int pthread_attr_setstacksize(pthread_attr_t *a, size_t n) { a->stack = n; return 0; }
// The thread has a handle, and what it began with before that.
static __inline int pthread_create(pthread_t *t, const pthread_attr_t *a, void *(*f)(void *), void *data) {
    struct { struct pthread_start start; void *handle; } *all = malloc(sizeof *all);
    all->start.f = f;
    all->start.data = data;
    *t = all;
    all->handle = CreateThread(0, a ? a->stack : 0, pthread_run, all, 0x10000, 0);
    return all->handle == 0;
}
static __inline int pthread_join(pthread_t t, void **result) {
    struct { struct pthread_start start; void *handle; } *all = t;
    if (WaitForSingleObject(all->handle, 0xFFFFFFFF)) return 1;
    CloseHandle(all->handle);
    if (result) *result = all->start.result;
    free(all);
    return 0;
}
