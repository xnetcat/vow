/* Threads of C that use one library at the same time, loaded while they run (`exports.rs`). */
#include "geo.h"
#include <dlfcn.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

enum { THREADS = 8, ROUNDS = 300 };

static void *library;
static void *function(const char *name) {
    void *f = dlsym(library, name);
    if (!f) { puts(dlerror()); exit(1); }
    return f;
}
#define USE(name) __typeof__(&name) p_##name = (__typeof__(&name))function(#name)

/* Only functions that the library calls use it. One at a time runs, so nobody needs a lock of its own for it. */
static int64_t inside, calls;
static geo_Path *shared;

static geo_Point step(void *data, int64_t i, geo_Point p, const char *name, size_t size) {
    USE(geo_push);
    if (inside++ != 0) { puts("two threads are in the library"); exit(1); }
    calls++;
    p_geo_push(shared, (geo_Point){(double)i, (double)(size + (size_t)name[0])});
    p.x += *(double *)data;
    inside--;
    return p;
}

static void *work(void *given) {
    USE(geo_each); USE(geo_path); USE(geo_push); USE(geo_points); USE(geo_free); USE(geo_fill); USE(geo_sum);
    double by = (double)(1 + (int)(size_t)given);
    int64_t v[50];
    geo_Path *mine = p_geo_path();
    for (int i = 0; i < ROUNDS; i++) {
        geo_Point p = p_geo_each(5, step, &by);
        if (p.x != 5 * by || p.y != 1) { puts("wrong result"); exit(1); }
        if (p_geo_push(mine, p) != i + 1) { puts("wrong length"); exit(1); }
        p_geo_fill(50, v, i);
        if (p_geo_sum(50, v) != 50 * i) { puts("wrong sum"); exit(1); }
    }
    int64_t n = p_geo_points(mine);
    if ((size_t)given % 2) { p_geo_free(mine); return NULL; }
    if (n != ROUNDS) exit(1);
    return mine; /* Another thread frees it. */
}

/* A thread with a small stack that ends after the library was closed. */
static int ready[2], gone[2];
static void tell(int to) { if (write(to, "", 1) != 1) exit(1); }
static void hear(int from) { char c; if (read(from, &c, 1) != 1) exit(1); }
static void *late(void *data) {
    USE(geo_points);
    *(int64_t *)data = p_geo_points(shared);
    tell(ready[1]);
    hear(gone[0]);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    for (int turn = 0; turn < 3; turn++) {
        library = dlopen(argv[1], RTLD_NOW);
        if (!library) { puts(dlerror()); return 1; }
        USE(geo_path); USE(geo_free);
        calls = 0;
        shared = p_geo_path();
        pthread_t t[THREADS];
        for (size_t i = 0; i < THREADS; i++) if (pthread_create(&t[i], NULL, work, (void *)i)) return 1;
        for (int i = 0; i < THREADS; i++) {
            void *path;
            if (pthread_join(t[i], &path)) return 1;
            if (path) p_geo_free(path);
        }
        pthread_attr_t small;
        pthread_attr_init(&small);
        pthread_attr_setstacksize(&small, 256 << 10);
        if (pipe(ready) || pipe(gone)) return 1;
        int64_t seen = 0;
        pthread_t last;
        if (pthread_create(&last, &small, late, &seen)) return 1;
        hear(ready[0]);
        p_geo_free(shared);
        if (dlclose(library)) return 1;
        tell(gone[1]);
        pthread_join(last, NULL);
        printf("%ld %ld\n", (long)calls, (long)seen);
    }
    return 0;
}
