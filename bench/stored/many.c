// Eight closures (a function pointer and what it holds) in a table.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef uint64_t u64;
typedef struct { u64 (*call)(void *, u64); void *env; } Fun;
#define K(e) (*(u64 *)(e))
static u64 f0(void *e, u64 a) { return a + K(e); }
static u64 f1(void *e, u64 a) { return a ^ K(e); }
static u64 f2(void *e, u64 a) { return a * K(e); }
static u64 f3(void *e, u64 a) { return a - K(e); }
static u64 f4(void *e, u64 a) { return a * 2 + K(e); }
static u64 f5(void *e, u64 a) { return (a >> 1) ^ K(e); }
static u64 f6(void *e, u64 a) { return a * 3 + K(e); }
static u64 f7(void *e, u64 a) { return (a & K(e)) + a; }
int main(void) {
    u64 (*calls[8])(void *, u64) = {f0, f1, f2, f3, f4, f5, f6, f7};
    Fun *t = malloc(8 * sizeof *t);
    for (int k = 0; k < 8; k++) {
        u64 *e = malloc(sizeof *e);
        *e = 3 + 2 * (u64)k;
        t[k] = (Fun){calls[k], e};
    }
    u64 x = 1, s = 0;
    for (u64 i = 0; i < 100000000; i++) {
        x = x * 6364136223846793005u + 1442695040888963407u;
        Fun *f = &t[x >> 61];
        s += f->call(f->env, s ^ i);
    }
    printf("%lld\n", (long long)s);
    for (int k = 0; k < 8; k++) free(t[k].env);
    free(t);
}
