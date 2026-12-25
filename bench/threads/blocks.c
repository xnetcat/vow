// Buffers of 1 to 32 KB, as a server has one for each request: 64 jobs on all processors, each with a
// table of 64 buffers, 40000 times a new one in the place of one of them.
#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t next(uint64_t x) {
    x ^= x << 13;
    x ^= x >> 7;
    return x ^ x << 17;
}

// A buffer with room for 128 to 4095 numbers that holds two.
static uint64_t *buffer(uint64_t x) {
    uint64_t room = 128 + (x >> 20) % 3968;
    uint64_t *b = malloc(8 * room);
    if (!b) exit(1);
    b[0] = x;
    b[1] = room;
    return b;
}

static uint64_t job(uint64_t k) {
    uint64_t *table[64], x = 88172645463325252u + k, s = 0;
    for (int i = 0; i < 64; i++) table[i] = buffer(k + i);
    for (int n = 0; n < 40000; n++) {
        x = next(x);
        uint64_t *new = buffer(x), *old = table[x & 63];
        table[x & 63] = new;
        s += old[0] + old[1];
        free(old);
    }
    for (int i = 0; i < 64; i++) free(table[i]);
    return s;
}

static atomic_int taken;
static atomic_uint_fast64_t sum;

static void *work(void *unused) {
    (void)unused;
    uint64_t s = 0;
    for (int k; (k = atomic_fetch_add(&taken, 1)) < 64;) s += job(k);
    atomic_fetch_add(&sum, s);
    return NULL;
}

int main(void) {
    cpu_set_t set;
    sched_getaffinity(0, sizeof set, &set);
    int threads = CPU_COUNT(&set);
    pthread_t ids[1024];
    for (int i = 1; i < threads; i++) pthread_create(&ids[i], NULL, work, NULL);
    work(NULL);
    for (int i = 1; i < threads; i++) pthread_join(ids[i], NULL);
    printf("%lld\n", (long long)sum);
}
