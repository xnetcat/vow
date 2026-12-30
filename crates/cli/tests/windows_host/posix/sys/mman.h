#pragma once
#include <stddef.h>
#define PROT_NONE 1
#define PROT_READ 2
#define PROT_WRITE 4
#define MAP_PRIVATE 0
#define MAP_ANON 0
#define MAP_FAILED ((void *)0)
__declspec(dllimport) void *VirtualAlloc(void *at, size_t n, unsigned long kind, unsigned long protection);
__declspec(dllimport) int VirtualProtect(void *at, size_t n, unsigned long protection, unsigned long *old);
static __inline void *mmap(void *at, size_t n, int protection, int flags, int file, long offset) {
    (void)protection, (void)flags, (void)file, (void)offset;
    return VirtualAlloc(at, n, 0x3000, 4);
}
static __inline int mprotect(void *at, size_t n, int protection) {
    unsigned long old;
    return !VirtualProtect(at, n, protection == PROT_NONE ? 1 : 4, &old);
}
