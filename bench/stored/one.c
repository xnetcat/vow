// Eight closures with one body.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef uint64_t u64;
typedef struct { u64 (*call)(void *, u64); void *env; } Fun;
#define K(e) (*(u64 *)(e))
static u64 f1(void *e, u64 a) { return a ^ K(e); }
int main(void) {
    u64 (*calls[8])(void *, u64) = {f1, f1, f1, f1, f1, f1, f1, f1};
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
