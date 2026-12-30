// Runs a program for Windows on Linux, as far as the tests of calls between Vow and C need it (`common/windows.rs`): it loads the program and the
// libraries that it asks for, and has a small part of `kernel32.dll`, `ntdll.dll` and `ucrtbase.dll`. All that is compiled for Windows has the
// convention and the types of Windows, so these tests need no Windows; the same ones run there, too.
//
//     host PROGRAM.exe ARGUMENTS
//
// What it lacks ends it with a message. An exception that C throws is one of these.
#define _GNU_SOURCE
#include <asm/prctl.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/futex.h>
#include <pthread.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

#define W __attribute__((ms_abi))
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;

static void fail(const char *what, const char *name) {
    fprintf(stderr, "host: %s %s\n", what, name);
    _exit(99);
}

// ----- The block of a thread, to which `gs` leads. -----

struct block { u64 words[0x2000 / 8]; };
static __thread u32 last_error;

static void own_block(void) {
    struct block *b = calloc(1, sizeof *b);
    b->words[0x30 / 8] = (u64)b;
    b->words[0x48 / 8] = (u64)syscall(SYS_gettid);
    b->words[0x08 / 8] = ~0ul;  // the ends of the stack, for __chkstk
    b->words[0x10 / 8] = 0x5000;
    if (syscall(SYS_arch_prctl, ARCH_SET_GS, b)) fail("cannot set", "gs");
}

// ----- Files -----

struct module { char name[256]; u8 *at; u32 size, users; struct module *next; };
static struct module *modules;
static u8 *program;
static int arguments;
static char **argument;
static char here[4096];

struct function { const char *library, *name; void *at; };
static const struct function functions[];

static u32 word(const u8 *p) { u32 v; memcpy(&v, p, 4); return v; }
static u64 longer(const u8 *p) { u64 v; memcpy(&v, p, 8); return v; }
static u8 *header(u8 *at) { return at + word(at + 60) + 24; }
static u32 directory(u8 *at, int k) { return word(header(at) + 112 + 8 * k); }

static W void lacking(const char *name) { fail("does not have", name); }

// A function that says what is missing once it is called.
static void *trap(const char *library, const char *name) {
    static u8 *room, *end;
    if (room == end) {
        room = mmap(0, 1 << 16, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        end = room + (1 << 16);
    }
    char *text;
    if (asprintf(&text, "%s in %s", name, library) < 0) abort();
    u8 *at = room;
    room += 32;
    void *to = lacking;
    memcpy(at, "\x48\xB9", 2);
    memcpy(at + 2, &text, 8);
    memcpy(at + 10, "\x48\xB8", 2);
    memcpy(at + 12, &to, 8);
    memcpy(at + 20, "\xFF\xE0", 2);
    return at;
}

static struct module *load(const char *path);
static char places[8][4096];

static void *exported(u8 *at, const char *name) {
    u32 table = directory(at, 0);
    if (!table) return 0;
    u8 *t = at + table;
    u32 names = word(t + 24), places = word(t + 28), numbers = word(t + 36), low = 0, high = names;
    // As Windows does: the names have to be in order.
    while (low < high) {
        u32 middle = (low + high) / 2;
        int c = strcmp(name, (char *)at + word(at + word(t + 32) + 4 * middle));
        if (c == 0) {
            u16 k;
            memcpy(&k, at + numbers + 2 * middle, 2);
            return at + word(at + places + 4 * k);
        }
        if (c < 0) high = middle; else low = middle + 1;
    }
    return 0;
}

static int same(const char *a, const char *b) { return strcasecmp(a, b) == 0; }
static int of_the_system(const char *library) {
    return same(library, "kernel32.dll") || same(library, "ntdll.dll") || same(library, "ucrtbase.dll") ||
        same(library, "ws2_32.dll");
}

static void *find(const char *library, const char *name, int must) {
    if (of_the_system(library)) {
        for (const struct function *f = functions; f->name; f++)
            if (same(f->library, library) && strcmp(f->name, name) == 0) return f->at;
        return must ? trap(library, name) : 0;
    }
    for (struct module *m = modules; m; m = m->next)
        if (same(m->name, library)) return exported(m->at, name);
    return 0;
}

static u8 *map_file(const char *path, u32 *whole) {
    int file = open(path, O_RDONLY);
    struct stat s;
    if (file < 0 || fstat(file, &s)) return 0;
    u8 *f = mmap(0, s.st_size, PROT_READ, MAP_PRIVATE, file, 0);
    close(file);
    if (f[0] != 'M' || f[1] != 'Z') fail("is no program for Windows:", path);
    u8 *h = header(f);
    u32 size = *whole = word(h + 56), sections = f[word(f + 60) + 6];
    u8 *at = mmap(0, size, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    memcpy(at, f, word(h + 60));
    u16 optional;
    memcpy(&optional, h - 4, 2);
    for (u32 k = 0; k < sections; k++) {
        u8 *s = h + optional + 40 * k;
        u32 size = word(s + 8), in_file = word(s + 16);
        memcpy(at + word(s + 12), f + word(s + 20), size && size < in_file ? size : in_file);
    }
    i64: ;
    int64_t distance = (int64_t)(at - longer(h + 24));
    u32 table = directory(at, 5), length = word(header(at) + 112 + 8 * 5 + 4);
    for (u8 *t = at + table; t < at + table + length;) {
        u32 page = word(t), bytes = word(t + 4);
        for (u32 k = 8; k < bytes; k += 2) {
            u16 r;
            memcpy(&r, t + k, 2);
            if (r >> 12 == 10) *(u64 *)(at + page + (r & 0xFFF)) += distance;
            else if (r >> 12) fail("knows no such relocation in", path);
        }
        t += bytes;
    }
    munmap(f, s.st_size);
    return at;
}

static struct module *load(const char *path) {
    const char *name = strrchr(path, '/');
    name = name ? name + 1 : path;
    for (struct module *m = modules; m; m = m->next)
        if (same(m->name, name)) { m->users++; return m; }
    u32 size;
    u8 *at = map_file(path, &size);
    if (!at) return 0;
    struct module *m = calloc(1, sizeof *m);
    snprintf(m->name, sizeof m->name, "%s", name);
    m->at = at;
    m->size = size;
    m->users = 1;
    m->next = modules;
    modules = m;
    for (u8 *t = at + directory(at, 1); directory(at, 1) && word(t + 12); t += 20) {
        const char *library = (char *)at + word(t + 12);
        if (!of_the_system(library)) {
            char file[8192] = "";
            for (int k = 0; k < 8 && places[k][0]; k++) {
                snprintf(file, sizeof file, "%s%s", places[k], library);
                if (access(file, R_OK) == 0) break;
            }
            if (!load(file)) {
                last_error = 126;
                return 0;
            }
        }
        u64 *to = (u64 *)(at + word(t + 16));
        for (; *to; to++) {
            const char *f = (char *)at + *to + 2;
            void *there = find(library, f, 1);
            if (!there) fail("a library lacks", f);
            *to = (u64)there;
        }
    }
    u32 start = word(header(at) + 16);
    u16 kind;
    memcpy(&kind, header(at) - 2, 2);
    if (start && kind & 0x2000 && !((W int (*)(void *, u32, void *))(at + start))(at, 1, 0)) fail("did not start:", name);
    return m;
}

// ----- kernel32 -----

static void narrow(const u16 *from, char *to, size_t room) {
    size_t n = 0;
    for (; *from && n + 4 < room; from++) {
        u32 c = *from;
        if (c < 0x80) to[n++] = c;
        else if (c < 0x800) { to[n++] = 0xC0 | c >> 6; to[n++] = 0x80 | (c & 63); }
        else { to[n++] = 0xE0 | c >> 12; to[n++] = 0x80 | (c >> 6 & 63); to[n++] = 0x80 | (c & 63); }
    }
    to[n] = 0;
}
static int widen(const char *s, int count, u16 *to, int room) {
    int n = 0;
    const u8 *p = (const u8 *)s, *end = p + (count < 0 ? strlen(s) + 1 : (size_t)count);
    while (p < end) {
        u32 c = *p++;
        if (c >= 0xE0) { c = (c & 15) << 12 | (p[0] & 63) << 6 | (p[1] & 63); p += 2; }
        else if (c >= 0xC0) { c = (c & 31) << 6 | (p[0] & 63); p += 1; }
        if (room) { if (n == room) return 0; to[n] = c; }
        n++;
    }
    return n;
}

// The files of this system are on the disk `Z:`, as Wine has them. `\\a` is no name for Windows that says all, and none here.
static char *plain(char *s) {
    for (char *p = s; *p; p++) if (*p == '\\') *p = '/';
    return s[0] == 'Z' && s[1] == ':' ? s + 2 : s;
}
static int whole(const char *s) { return (s[0] == '\\' && s[1] == '\\') || (s[0] && s[1] == ':' && (s[2] == '/' || s[2] == '\\')); }

static struct { W int (*f)(void *); } on_fault[16];
// How much of its stack each thread keeps for the time after it is full. Windows writes the registers there before it calls any handler: up to
// 11,567 bytes on a processor with AMX. Where there is no room, the process ends with 0xC0000005.
static __thread u32 kept;
static W int SetThreadStackGuarantee_(u32 *n) {
    u32 before = kept;
    if (*n > kept) kept = *n;
    *n = before;
    return 1;
}
static W void GetCurrentThreadStackLimits_(u64 *low, u64 *high) { *low = 0; *high = ~0ul; }
static W int _resetstkoflw_(void) { fail("makes a new guard", "for a good stack"); }
static void fault(int signal, siginfo_t *info, void *context) {
    ucontext_t *c = context;
    u64 at = c->uc_mcontext.gregs[REG_RIP];
    u64 sp = c->uc_mcontext.gregs[REG_RSP], where = (u64)info->si_addr;
    int overflow = signal == SIGSEGV && where + 65536 > sp && where < sp + 65536;
    struct { u32 code, flags; u64 next, at; u32 count; u64 more[15]; } record = {
        signal == SIGILL ? 0xC000001D : overflow ? 0xC00000FD : 0xC0000005, 0, 0, at, 0, {0}};
    void *both[2] = {&record, 0};
    if (signal == SIGSEGV && !memcmp((void *)at, "\xCD\x29", 2)) {
        fprintf(stderr, "host: int 29h with %d\n", (int)c->uc_mcontext.gregs[REG_RCX]);
        _exit(98);
    }
    if (overflow && kept < 16384) {
        fprintf(stderr, "host: the stack keeps %u bytes, and the exception does not fit\n", kept);
        _exit(98);
    }
    for (int k = 0; k < 16; k++) if (on_fault[k].f) on_fault[k].f(both);
    fprintf(stderr, "host: signal %d at %lx\n", signal, at);
    _exit(98);
}
static W void *AddVectoredExceptionHandler_(u32 first, void *f) {
    // As if the system had no memory for it.
    if (getenv("NO_HANDLERS")) return 0;
    for (int k = 0; k < 16; k++) if (!on_fault[k].f) { on_fault[k].f = f; return &on_fault[k]; }
    fail("has no room", "for more handlers");
}
static W u32 RemoveVectoredExceptionHandler_(void **one) { *one = 0; return 1; }
// Memory goes back as a whole, whose size is in this table.
static struct { void *at; u64 size; } reserved[64];
static W void *VirtualAlloc_(void *at, u64 size, u32 kind, u32 protection) {
    if (kind & 0x2000) {
        int p = kind & 0x1000 ? PROT_READ | PROT_WRITE : PROT_NONE;
        void *r = mmap(at, size, p, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (r == MAP_FAILED) return 0;
        for (int k = 0; k < 64; k++) if (!reserved[k].at) { reserved[k].at = r; reserved[k].size = size; return r; }
        fail("has no room", "for more memory");
    }
    u64 from = (u64)at & ~4095ul, to = ((u64)at + size + 4095) & ~4095ul;
    return mprotect((void *)from, to - from, PROT_READ | PROT_WRITE) ? 0 : at;
}
// Only which stack this is: none that Windows made with a size to ask for.
static W u64 VirtualQuery_(u64 at, u64 *about, u64 size) { memset(about, 0, size); return size; }
static W int VirtualFree_(void *at, u64 size, u32 kind) {
    if (kind == 0x4000) return 1;
    for (int k = 0; k < 64; k++)
        if (reserved[k].at == at && kind == 0x8000 && !size) {
            munmap(at, reserved[k].size);
            reserved[k].at = 0;
            return 1;
        }
    fail("frees", "what nobody reserved");
}
static W int VirtualProtect_(void *at, u64 size, u32 protection, u32 *old) {
    *old = 4;
    return !mprotect(at, size, protection == 1 ? PROT_NONE : PROT_READ | PROT_WRITE);
}
static W u32 DiscardVirtualMemory_(void *at, u64 size) { return madvise(at, size, MADV_DONTNEED) ? 87 : 0; }
static W int K32GetProcessMemoryInfo_(u64 process, u64 *to, u32 size) {
    long all, now;
    FILE *f = fopen("/proc/self/statm", "r");
    if (fscanf(f, "%ld %ld", &all, &now) != 2) return 0;
    fclose(f);
    to[2] = 4096 * now;
    return 1;
}
static W void *GetModuleHandleW_(void *name) { return name ? 0 : program; }
static W int GetModuleHandleExW_(u32 flags, void *at, void **to) {
    for (struct module *m = modules; m; m = m->next)
        if ((u8 *)at >= m->at && (u8 *)at < m->at + m->size) { *to = m->at; return 1; }
    return 0;
}
static W u16 *GetEnvironmentStringsW_(void) {
    size_t n = 0, room = 1;
    for (char **e = environ; *e; e++) room += strlen(*e) + 1;
    u16 *all = calloc(room, 2);
    for (char **e = environ; *e; e++) n += widen(*e, -1, all + n, room - n);
    return all;
}
static W int FreeEnvironmentStringsW_(u16 *all) { free(all); return 1; }
static W u16 *GetCommandLineW_(void) {
    static u16 all[8192];
    char line[8192] = "";
    for (int k = 0; k < arguments; k++) snprintf(line + strlen(line), sizeof line - strlen(line), "%s\"%s\"", k ? " " : "", argument[k]);
    widen(line, -1, all, 8192);
    return all;
}
static W u64 GetCurrentProcess_(void) { return -1; }
static W u64 GetCurrentThread_(void) { return -2; }
// The other threads are gone, and every library is told.
static W void ExitProcess_(u32 status) {
    for (struct module *m = modules; m; m = m->next) {
        u32 start = word(header(m->at) + 16);
        u16 kind;
        memcpy(&kind, header(m->at) - 2, 2);
        if (start && kind & 0x2000) ((W int (*)(void *, u32, void *))(m->at + start))(m->at, 0, (void *)1);
    }
    _exit(status);
}
static W int TerminateProcess_(u64 process, u32 status) {
    int as = status == 0xC000001D ? SIGILL : status >> 28 == 0xC ? SIGSEGV : 0;
    if (as) { signal(as, SIG_DFL); raise(as); }
    _exit(status);
}
static W u32 GetLastError_(void) { return last_error; }
static W void SetLastError_(u32 e) { last_error = e; }
static W u64 GetStdHandle_(u32 n) { return (u32)-n - 10 + 1000; }
static W int GetConsoleMode_(u64 h, u32 *mode) { last_error = 6; return 0; }
static W u32 GetFileType_(u64 h) { return 1; }
static W int WriteFile_(u64 h, const void *from, u32 n, u32 *done, void *o) { *done = write(h - 1000, from, n); return 1; }
static W int ReadFile_(u64 h, void *to, u32 n, u32 *done, void *o) {
    ssize_t r = read(h - 1000, to, n);
    *done = r < 0 ? 0 : r;
    return r >= 0;
}
static W int CreatePipe_(u64 *from, u64 *to, void *security, u32 size) {
    int ends[2];
    if (pipe(ends)) return 0;
    *from = ends[0] + 1000;
    *to = ends[1] + 1000;
    return 1;
}
static W u64 GetProcessHeap_(void) { return 1; }
static W void *HeapAlloc_(u64 h, u32 flags, u64 n) { return flags & 8 ? calloc(1, n) : malloc(n); }
static W int HeapFree_(u64 h, u32 flags, void *p) { free(p); return 1; }
static W int CloseHandle_(u64 h) { return 1; }
static W int MultiByteToWideChar_(u32 page, u32 flags, const char *from, int n, u16 *to, int room) { return widen(from, n, to, room); }
static W int WideCharToMultiByte_(u32 page, u32 flags, const u16 *from, int n, char *to, int room, void *other, void *used) {
    if (n < 0) for (n = 0; from[n++];);
    u16 *units = calloc(n + 1, 2);
    char *all = malloc(3 * n + 1);
    memcpy(units, from, 2 * n);
    narrow(units, all, 3 * n + 1);
    // A 0 at the end counts.
    int size = strlen(all) + (n && !from[n - 1]);
    if (room) memcpy(to, all, size < room ? size : room);
    free(units);
    free(all);
    return size;
}
static W u32 GetFullPathNameW_(const u16 *from, u32 room, u16 *to, void *part) {
    char s[4096], now[4096], all[8300];
    narrow(from, s, sizeof s);
    int as_it_is = whole(s);
    snprintf(all, sizeof all, "%s%s%s", as_it_is ? "" : "Z:", as_it_is ? "" : getcwd(now, sizeof now), as_it_is ? "" : "/");
    snprintf(all + strlen(all), sizeof all - strlen(all), "%s", s);
    for (char *p = all; *p; p++) if (*p == '/') *p = '\\';
    return widen(all, -1, to, room) - 1;
}
static W u32 GetModuleFileNameW_(void *module, u16 *to, u32 room) {
    char s[4200];
    snprintf(s, sizeof s, "Z:%sprogram.exe", here);
    for (char *p = s; *p; p++) if (*p == '/') *p = '\\';
    return widen(s, -1, to, room) - 1;
}
static W u32 GetFileAttributesW_(const u16 *name) {
    char s[4096];
    struct stat about;
    narrow(name, s, sizeof s);
    if (stat(plain(s), &about)) { last_error = 2; return 0xFFFFFFFF; }
    return S_ISDIR(about.st_mode) ? 0x10 : 0x80;
}
static W u32 GetEnvironmentVariableW_(const u16 *name, u16 *to, u32 room) {
    char s[256];
    narrow(name, s, sizeof s);
    // The PATH of the tests is not that of this system.
    const char *v = getenv(strcmp(s, "PATH") ? s : "WINDOWS_PATH");
    if (!v) { last_error = 203; return 0; }
    int n = widen(v, -1, 0, 0);
    return room < (u32)n ? n : (u32)widen(v, -1, to, room) - 1;
}
static W u32 GetCurrentDirectoryW_(u32 room, u16 *to) {
    // As Windows writes one, so that `fs.has_disks` finds a disk.
    int n = widen("C:\\", -1, 0, 0);
    return room < (u32)n ? n : (u32)widen("C:\\", -1, to, room) - 1;
}
static W int QueryPerformanceCounter_(int64_t *to) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    *to = t.tv_sec * 10000000 + t.tv_nsec / 100;
    return 1;
}
static W int QueryPerformanceFrequency_(int64_t *to) { *to = 10000000; return 1; }
static struct module system_library = {"ucrtbase.dll", 0, 0, 0};
// Where a library is looked for, each with a `/` at the end: with the flags of `LoadLibraryExW` beside the one that needs it, if they say so, and
// beside the program. Without flags beside the program, where the program is at the moment, and in `PATH`.
static char places[8][4096];
static void look_in(u32 flags, const char *library) {
    int n = 0;
    memset(places, 0, sizeof places);
    if (flags & 0x100) snprintf(places[n++], 4096, "%.*s", (int)(strrchr(library, '/') + 1 - library), library);
    snprintf(places[n++], 4096, "%s", here);
    if (flags) return;
    char now[4000], *path = getenv("WINDOWS_PATH");
    snprintf(places[n++], 4096, "%s/", getcwd(now, sizeof now));
    if (path) snprintf(places[n++], 4096, "%s/", path[0] == 'Z' ? path + 2 : path);
}
static W void *LoadLibraryExW_(const u16 *name, u64 zero, u32 flags) {
    char s[4096], file[8192];
    narrow(name, s, sizeof s);
    if (of_the_system(s)) return same(s, "ucrtbase.dll") ? &system_library : 0;
    int all = whole(s);
    if (!all && (flags & 0x100)) { last_error = 87; return 0; }
    char *at = plain(s);
    look_in(flags, all ? at : here);
    last_error = 126;
    if (all) snprintf(file, sizeof file, "%s", at);
    for (int k = 0; !all && k < 8 && places[k][0]; k++) {
        snprintf(file, sizeof file, "%s%s", places[k], at);
        if (access(file, R_OK) == 0) break;
    }
    struct module *m = load(file);
    return m ? m->at : 0;
}
static W void *LoadLibraryA_(const char *name) {
    look_in(0x100, strchr(name, '/') ? name : here);
    struct module *m = load(name);
    return m ? m->at : 0;
}
static W int FreeLibrary_(void *library) {
    for (struct module **p = &modules, *m; (m = *p); p = &m->next) {
        if (m->at != library) continue;
        if (--m->users) return 1;
        u32 start = word(header(m->at) + 16);
        if (start) ((W int (*)(void *, u32, void *))(m->at + start))(m->at, 0, 0);
        *p = m->next;
        munmap(m->at, m->size);
        free(m);
        return 1;
    }
    return 0;
}
static W void *GetProcAddress_(void *library, const char *name) {
    if (library == &system_library) return find("ucrtbase.dll", name, 0);
    return exported(library, name);
}
static W void Acquire_(u64 *lock) {
    while (__atomic_exchange_n((u32 *)lock, 1, __ATOMIC_ACQUIRE)) sched_yield();
}
static W void Release_(u64 *lock) { __atomic_store_n((u32 *)lock, 0, __ATOMIC_RELEASE); }

struct start { W u32 (*f)(void *); void *data; };
static void *run(void *p) {
    struct start s = *(struct start *)p;
    free(p);
    own_block();
    stack_t alternate = {malloc(65536), 0, 65536};
    sigaltstack(&alternate, 0);
    s.f(s.data);
    return 0;
}
static W u64 CreateThread_(void *security, u64 stack, void *f, void *data, u32 flags, u32 *number) {
    struct start *s = malloc(sizeof *s);
    *s = (struct start){f, data};
    pthread_t t;
    pthread_attr_t a;
    pthread_attr_init(&a);
    if (stack) pthread_attr_setstacksize(&a, stack);
    if (pthread_create(&t, &a, run, s)) return 0;
    return t;
}
static W void ExitThread_(u32 status) { pthread_exit(0); }
static W u32 WaitForSingleObject_(u64 h, u32 ms) { pthread_join(h, 0); return 0; }
static W void Sleep_(u32 ms) { usleep(1000 * ms); }
static W u32 TlsAlloc_(void) { static u32 next = 3; return __atomic_fetch_add(&next, 1, __ATOMIC_RELAXED); }
static W int TlsSetValue_(u32 slot, u64 v) { __asm__("movq %0, %%gs:(%1)" : : "r"(v), "r"(0x1480ul + 8 * slot)); return 1; }
static W int GetProcessAffinityMask_(u64 p, u64 *own, u64 *all) { *own = *all = 15; return 1; }
static W u32 GetCurrentThreadId_(void) { u64 v; __asm__("movq %%gs:0x48, %0" : "=r"(v)); return v; }
static W int WaitOnAddress_(u32 *word, u32 *old, u64 size, int64_t *limit) {
    struct timespec t = {0, 50000000};
    syscall(SYS_futex, word, FUTEX_WAIT_PRIVATE, *old, limit ? &t : 0, 0, 0);
    return 0;
}
static W void WakeOne_(u32 *word) { syscall(SYS_futex, word, FUTEX_WAKE_PRIVATE, 1, 0, 0, 0); }
static W void WakeAll_(u32 *word) { syscall(SYS_futex, word, FUTEX_WAKE_PRIVATE, 0x7FFFFFFF, 0, 0, 0); }
static W int BCryptGenRandom_(u64 a, void *to, u32 n, u32 flags) { return getentropy(to, n); }

// ----- The C library -----

static W u64 strlen_(const char *s) { return strlen(s); }
static W int strcmp_(const char *a, const char *b) { return strcmp(a, b); }
static W void *memcpy_(void *a, const void *b, u64 n) { return memmove(a, b, n); }
static W void *memset_(void *a, int c, u64 n) { return memset(a, c, n); }
static W int memcmp_(const void *a, const void *b, u64 n) { return memcmp(a, b, n); }
static W void *malloc_(u64 n) { return malloc(n); }
static W void *calloc_(u64 n, u64 k) { return calloc(n, k); }
static W void *realloc_(void *p, u64 n) { return realloc(p, n); }
static W int64_t strtoll_(const char *s, char **end, int base) { return strtoll(s, end, base); }
static W void abort_(void) { _exit(3); }
static W int *argc_(void) { return &arguments; }
static W char ***argv_(void) { return &argument; }
static W void free_(void *p) { free(p); }
static W int abs_(int n) { return abs(n); }
static W int32_t labs_(int32_t n) { return n < 0 ? -n : n; }
static W int32_t atol_(const char *s) { return atol(s); }
static W int atoi_(const char *s) { return atoi(s); }
static W double sin_(double x) { return x; }
static W char *getenv_(const char *s) { return getenv(s); }
static W void *file_(u32 k) { return k == 0 ? stdin : k == 1 ? stdout : stderr; }
static W int puts_(const char *s) { return puts(s); }
static W int fflush_(FILE *f) { return fflush(f); }
static W int64_t time_(int64_t *to) { if (to) *to = 1; return 1; }
static W void (*at_end[32])(void);
static int ends;
static W int _crt_atexit_(W void (*f)(void)) { at_end[ends++] = f; return 0; }
static W void exit_(int status) {
    while (ends) at_end[--ends]();
    fflush(0);
    ExitProcess_(status);
}
static W void qsort_(void *all, u64 n, u64 size, W int (*f)(const void *, const void *)) {
    char *a = all, t[256];
    for (u64 i = 1; i < n; i++)
        for (u64 k = i; k && f(a + (k - 1) * size, a + k * size) > 0; k--) {
            memcpy(t, a + k * size, size);
            memcpy(a + k * size, a + (k - 1) * size, size);
            memcpy(a + (k - 1) * size, t, size);
        }
}
// Every argument has 8 bytes. The `long` of Windows has 32 bits.
static int format(char *to, size_t room, const char *f, const u64 *args) {
    size_t n = 0;
    char one[512];
    for (; *f; f++) {
        const char *piece = f;
        int size = 1;
        if (*f == '%') {
            char spec[32] = "%";
            int k = 1;
            for (f++; *f && !strchr("diuxXcsfgeEGp%", *f); f++)
                if (*f != 'l' && *f != 'h' && *f != 'z' && *f != 'I') spec[k++] = *f; else if (f[-1] == 'l' || *f == 'z') spec[1 + 30] = 1;
            int whole = spec[31];
            spec[31] = 0;
            if (*f == '%') snprintf(one, sizeof one, "%%");
            else if (strchr("fgeEG", *f)) { double x; memcpy(&x, args++, 8); spec[k] = *f; snprintf(one, sizeof one, spec, x); }
            else if (*f == 's') { spec[k] = 's'; snprintf(one, sizeof one, spec, (char *)*args++); }
            else {
                int64_t v = *args++;
                spec[k] = 'l'; spec[k + 1] = 'l'; spec[k + 2] = *f == 'c' ? 'd' : *f;
                if (*f == 'c') { snprintf(one, sizeof one, "%c", (int)v); }
                else snprintf(one, sizeof one, spec, whole ? v : *f == 'd' || *f == 'i' ? (int32_t)v : (int64_t)(u32)v);
            }
            piece = one;
            size = strlen(one);
        }
        for (int k = 0; k < size; k++, n++) if (n + 1 < room) to[n] = piece[k];
    }
    if (room) to[n < room ? n : room - 1] = 0;
    return n;
}
static W int vfprintf_(u64 options, FILE *f, const char *text, void *locale, const u64 *args) {
    char all[4096];
    int n = format(all, sizeof all, text, args);
    fputs(all, f);
    return n;
}
static W int vsprintf_(u64 options, char *to, u64 room, const char *text, void *locale, const u64 *args) { return format(to, room, text, args); }
static W int vsscanf_(u64 options, const char *from, u64 room, const char *text, void *locale, void **args) {
    return sscanf(from, text, args[0], args[1], args[2], args[3]);
}

#define F(library, name) {library ".dll", #name, name##_},
#define G(library, name, at) {library ".dll", #name, at},
static const struct function functions[] = {
    F("kernel32", AddVectoredExceptionHandler) F("kernel32", RemoveVectoredExceptionHandler) F("kernel32", SetThreadStackGuarantee) F("kernel32", GetCurrentThreadStackLimits) F("kernel32", VirtualQuery) F("ucrtbase", _resetstkoflw) F("kernel32", VirtualAlloc) F("kernel32", VirtualFree)
    F("kernel32", DiscardVirtualMemory) F("kernel32", GetModuleHandleW) F("kernel32", GetModuleHandleExW) F("kernel32", GetCurrentProcess)
    F("kernel32", GetCurrentThread) F("kernel32", ExitProcess) F("kernel32", TerminateProcess) F("kernel32", GetLastError)
    F("kernel32", SetLastError) F("kernel32", GetStdHandle) F("kernel32", GetConsoleMode) F("kernel32", GetFileType) F("kernel32", WriteFile)
    F("kernel32", GetProcessHeap) F("kernel32", HeapAlloc) F("kernel32", HeapFree) F("kernel32", CloseHandle) F("kernel32", MultiByteToWideChar)
    F("kernel32", GetFullPathNameW) F("kernel32", GetEnvironmentVariableW) F("kernel32", GetModuleFileNameW) F("kernel32", GetFileAttributesW) F("kernel32", LoadLibraryExW)
    F("kernel32", GetProcAddress) G("kernel32", AcquireSRWLockExclusive, Acquire_) G("kernel32", ReleaseSRWLockExclusive, Release_)
    F("kernel32", CreateThread) F("kernel32", ExitThread) F("kernel32", WaitForSingleObject) F("kernel32", Sleep) F("kernel32", TlsAlloc)
    F("kernel32", GetCurrentDirectoryW) F("kernel32", QueryPerformanceCounter) F("kernel32", QueryPerformanceFrequency)
    F("kernel32", TlsSetValue) F("kernel32", GetProcessAffinityMask) F("kernel32", GetCurrentThreadId)
    G("ntdll", RtlWaitOnAddress, WaitOnAddress_) G("ntdll", RtlWakeAddressSingle, WakeOne_) G("ntdll", RtlWakeAddressAll, WakeAll_)
    F("ucrtbase", strlen) F("ucrtbase", strcmp) F("ucrtbase", memcpy) F("ucrtbase", memset) F("ucrtbase", memcmp) F("ucrtbase", malloc) F("ucrtbase", calloc)
    F("ucrtbase", free) F("ucrtbase", abs) F("ucrtbase", labs) F("ucrtbase", atol) F("ucrtbase", atoi) F("ucrtbase", sin) F("ucrtbase", getenv) F("ucrtbase", puts)
    F("ucrtbase", fflush) F("ucrtbase", exit) F("ucrtbase", qsort) G("ucrtbase", __acrt_iob_func, file_) G("ucrtbase", _time64, time_)
    G("ucrtbase", __stdio_common_vfprintf, vfprintf_) G("ucrtbase", __stdio_common_vsprintf, vsprintf_)
    G("ucrtbase", __stdio_common_vsscanf, vsscanf_)
    F("kernel32", VirtualProtect) F("kernel32", LoadLibraryA) F("kernel32", FreeLibrary) F("kernel32", ReadFile) F("kernel32", CreatePipe)
    F("ucrtbase", realloc) F("ucrtbase", strtoll) F("ucrtbase", abort) G("ucrtbase", __p___argc, argc_) G("ucrtbase", __p___argv, argv_)
    F("kernel32", K32GetProcessMemoryInfo) F("kernel32", GetCommandLineW) F("kernel32", WideCharToMultiByte)
    F("kernel32", GetEnvironmentStringsW) F("kernel32", FreeEnvironmentStringsW) F("ucrtbase", _crt_atexit)
    {0, 0, 0}};

int main(int argc, char **argv) {
    if (argc < 2) fail("needs a", "program");
    char path[4096];
    if (!realpath(argv[1], path)) fail("cannot find", argv[1]);
    snprintf(here, sizeof here, "%.*s", (int)(strrchr(path, '/') + 1 - path), path);
    arguments = argc - 1;
    argument = argv + 1;
    own_block();
    stack_t alternate = {malloc(65536), 0, 65536};
    sigaltstack(&alternate, 0);
    struct sigaction a = {.sa_sigaction = fault, .sa_flags = SA_SIGINFO | SA_ONSTACK | SA_NODEFER};
    sigaction(SIGSEGV, &a, 0);
    sigaction(SIGILL, &a, 0);
    sigaction(SIGBUS, &a, 0);
    u32 size;
    program = map_file(path, &size);
    if (!program) fail("cannot read", path);
    munmap(program, size);
    program = 0;
    // Libraries that it needs are started before it.
    look_in(0x1000, here);
    struct module *m = load(path);
    if (!m) fail("a library is missing for", path);
    program = m->at;
    ((W void (*)(void))(program + word(header(program) + 16)))();
    return 0;
}
