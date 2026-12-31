#pragma once
#define _SC_PAGESIZE 0
__declspec(dllimport) int CreatePipe(void **from, void **to, void *security, unsigned long size);
__declspec(dllimport) int ReadFile(void *file, void *to, unsigned long n, unsigned long *done, void *overlapped);
__declspec(dllimport) int WriteFile(void *file, const void *from, unsigned long n, unsigned long *done, void *overlapped);
static __inline long sysconf(int what) { (void)what; return 4096; }
// The numbers are small, so an `int` has every handle.
static __inline int pipe(int ends[2]) {
    void *from, *to;
    if (!CreatePipe(&from, &to, 0, 0)) return -1;
    ends[0] = (int)(long long)from;
    ends[1] = (int)(long long)to;
    return 0;
}
static __inline long long read_file(int file, void *to, unsigned long n) {
    unsigned long done = 0;
    return ReadFile((void *)(long long)file, to, n, &done, 0) ? (long long)done : -1;
}
static __inline long long write_file(int file, const void *from, unsigned long n) {
    unsigned long done = 0;
    return WriteFile((void *)(long long)file, from, n, &done, 0) ? (long long)done : -1;
}
#define read read_file
#define write write_file
__declspec(dllimport) void Sleep(unsigned long ms);
static __inline int usleep(unsigned long us) { Sleep(us / 1000 + 1); return 0; }
