// The other side of `calls.vow`: every way in which a value reaches C and comes back.
#include <pthread.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { double x, y; } point;
typedef struct { float x, y, z; } small;
typedef struct { int32_t n; double x; } mixed;
typedef struct { int8_t a; uint16_t b; int32_t c; } packed;
typedef struct { point from, to; int32_t n; } large;
typedef struct { float x; int32_t n; } half;
typedef struct { small s; float w; } four;

// ----- Numbers -----

int8_t small_signed(int8_t a) { return a - 1; }
uint8_t small_unsigned(uint8_t a) { return a + 1; }
uint16_t middle(uint16_t a, int16_t b) { return a + b; }
uint32_t wide(uint32_t a) { return a - 1; }
bool not(bool b) { return !b; }
float half_of(float x) { return x / 2; }

// More arguments than registers, of sizes that Apple packs and nobody else does.
int64_t many(int32_t a, int64_t b, int32_t c, int64_t d, int32_t e, int64_t f, int32_t g, int64_t h, int8_t i, int16_t j, int32_t k,
             int64_t l, bool m, float n, double o) {
    return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h + 9 * i + 10 * j + 11 * k + 12 * l + 13 * m + 14 * (int64_t)n + 15 * (int64_t)o;
}

double floats(double a, float b, double c, float d, double e, float f, double g, float h, float i, double j, float k) {
    return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h + 9 * i + 10 * j + 11 * k;
}

// ----- Structs -----

point add(point a, point b) { return (point){a.x + b.x, a.y + b.y}; }
small turn(small s) { return (small){s.y, s.z, s.x}; }
mixed swap(mixed m) { return (mixed){(int32_t)m.x, m.n}; }
packed next(packed p) { return (packed){p.a - 1, p.b + 1, -p.c}; }
half flip(half h) { return (half){(float)h.n, (int32_t)h.x}; }
large reverse(large l) { return (large){l.to, l.from, -l.n}; }
four last(small a, small b, four c) { return (four){b, a.x + c.w}; }
// The struct does not fit in the registers that are left.
int64_t behind(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, mixed m, int64_t f, large l, small s, int32_t g) {
    return a + b + c + d + e + 10 * m.n + 100 * (int64_t)m.x + 1000 * f + 10000 * l.n + 100000 * (int64_t)s.z + 1000000 * g;
}

// ----- Places -----

void divide(int32_t a, int32_t b, int32_t *q, int32_t *r) { *q = a / b; *r = a % b; }
bool grow(point *p, const point *by, uint8_t *times) {
    p->x += by->x;
    p->y += by->y;
    ++*times;
    return true;
}
void fill(uint8_t *to, size_t n) { for (size_t i = 0; i < n; i++) to[i] = (uint8_t)('a' + i % 26); }
int32_t resize(size_t *size, uint8_t *b) { memset(b, 9, *size); *size = 1000000; return 7; }
int32_t seven(int64_t n, uint8_t *b) { return 7; }
int64_t sum(const int64_t *a, size_t n) { int64_t s = 0; for (size_t i = 0; i < n; i++) s += a[i]; return s; }

// ----- Pointers -----

typedef struct counter { int64_t n; } counter;
static int32_t alive;
int32_t counters(void) { return alive; }
counter *counter_new(int64_t n) { if (n < 0) return NULL; counter *c = malloc(sizeof *c); c->n = n; alive++; return c; }
int64_t counter_next(counter *c) { return ++c->n; }
void counter_free(counter *c) { alive--; free(c); }
int32_t counter_open(int64_t n, counter **out) { *out = counter_new(n); return *out ? 0 : -1; }
const char *name_of(int32_t n) { return n == 0 ? NULL : n == 1 ? "one" : "many"; }

// ----- What stands for the dots -----

int32_t join(char *to, size_t size, const char *format, ...) {
    va_list args;
    va_start(args, format);
    int n = vsnprintf(to, size, format, args);
    va_end(args);
    return n;
}

// ----- Calls back -----

typedef int32_t (*step)(void *data, int32_t n, float x);
int64_t each(int32_t n, void *data, step f) { int64_t s = 0; for (int32_t i = 0; i < n; i++) s += f(data, i, (float)i / 2); return s; }

typedef double (*shape)(const point *p, large l, bool flag, int8_t small, double a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f,
                        int64_t g, int32_t h, float i);
double call_shape(shape f) {
    point p = {1.5, 2.5};
    large l = {{1, 2}, {3, 4}, -5};
    return f(&p, l, true, -7, 0.25, 1, 2, 3, 4, 5, 6, -8, 0.5f);
}

typedef void (*text)(const char *s);
void call_text(text f) { f("from C"); }
typedef void (*number)(int64_t n);
static number kept;
void keep(number f) { kept = f; }
void fire(int64_t n) { kept(n); }

static void *other(void *f) { ((text)f)("on another thread"); return NULL; }
void on_a_thread(text f) { pthread_t t; pthread_create(&t, NULL, other, (void *)f); pthread_join(t, NULL); }

// ----- The stack -----

// Whether the stack is where the system wants it at a call.
int32_t aligned(void) { void *here = __builtin_frame_address(0); return (uintptr_t)here % 16; }
int32_t aligned_after(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f, int64_t g, int64_t h, int64_t i) {
    void *here = __builtin_frame_address(0);
    return (int32_t)(a + b + c + d + e + f + g + h + i) * 100 + (uintptr_t)here % 16;
}

// How the processor computes with floats: as usual, rounded up, numbers near 0 as 0, and with a trap for a wrong operation.
#ifdef __x86_64__
static const uint32_t modes[] = {0x1F80, 0x5F80, 0x9FC0, 0x1F00};
static uint32_t get(void) { uint32_t v; __asm__ volatile("stmxcsr %0" : "=m"(v)); return v & 0xFFC0; }
static void set(uint32_t v) { __asm__ volatile("ldmxcsr %0" : : "m"(v)); }
#else
static const uint64_t modes[] = {0, 1 << 22, 1 << 24, 1 << 8};
static uint64_t get(void) { uint64_t v; __asm__ volatile("mrs %0, fpcr" : "=r"(v)); return v; }
static void set(uint64_t v) { __asm__ volatile("msr fpcr, %0" : : "r"(v)); }
#endif
// As a library does that was built with -ffast-math: before the program starts.
__attribute__((constructor)) static void fast(void) { set(modes[2]); }
// The mode in which C is called, and another one that it leaves behind. The result is too small for a normal `float`.
float leave_mode(int32_t what, int32_t *usual) { *usual = get() == modes[0]; set(modes[what]); return 0x1p-140f; }
void only_mode(int32_t what) { set(modes[what]); }
// Whether the mode of C is still there after the program was called from it.
bool in_mode(int32_t what, double x, double (*f)(double, float)) {
    set(modes[what]);
    uint64_t was = get();
    double y = f(x, 0x1p-140f);
    return get() == was && *(uint64_t *)&y == 0x40091EB851EB851F;
}
struct pair { int32_t a; int64_t b; };
void no_pair(int32_t none, void (*f)(const struct pair *)) { struct pair p = {1, 2}; f(&p); f(none ? 0 : &p); }

// Sizes that are no `i64`: in a struct in each way that C can give one, and in memory that the program lent.
typedef struct { size_t n; int64_t m; } sized;
void sized_out(sized *s) { s->n = SIZE_MAX; s->m = 1; }
void sized_change(sized *s) { s->n = SIZE_MAX; }
sized sized_give(void) { return (sized){SIZE_MAX, 1}; }
void sized_point(int32_t (*f)(const sized *)) { sized s = {SIZE_MAX, 1}; f(&s); }
void sized_pass(int32_t (*f)(sized)) { f((sized){SIZE_MAX, 1}); }
size_t size_give(void) { return SIZE_MAX; }
void size_out(size_t *n) { *n = SIZE_MAX; }
void size_pass(int32_t (*f)(size_t)) { f(SIZE_MAX); }
