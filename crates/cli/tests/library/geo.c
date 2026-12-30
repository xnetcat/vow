#include "geo.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
static geo_Point step(void *data, int64_t i, geo_Point p, const char *name, size_t size) {
    int64_t *calls = data;
    *calls += 1;
    /* The library again, from inside of a call. */
    geo_Point q = geo_add(p, (geo_Point){(double)i, (double)size});
    if (name[0] != 'a') abort();
    return q;
}
static int64_t odd(void *data, int64_t i) { return i + *(int *)data; }
static geo_Path *held;
static void taker(void *data, int64_t i) { (void)data; (void)i; geo_free(held); }
static void pusher(void *data, int64_t i) { (void)data; (void)i; geo_push(held, (geo_Point){0, 0}); }
static void reader(void *data, int64_t i) { *(int64_t *)data = i * 100 + geo_points(held); }
static void looker(void *data, int64_t i) { (void)data; (void)i; geo_points(held); }
static void freer(void *data, int64_t i) { (void)i; geo_vec_Vec_i64_free(data); }
static void writer(void *data, int64_t i) { geo_fill(i, data, 0); }
static void summer(void *data, int64_t i) { printf("%ld\n", (long)geo_sum(i, data)); }
static void other(void *data, int64_t i) { (void)i; int64_t v[2] = {1, 2}; *(int64_t *)data = geo_sum(2, v); }

/* `size` bytes that end where the memory ends, or start where it starts, with what nobody may touch around them. */
static char *edge(size_t size, int end) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    static char *all;
    if (!all) {
        all = mmap(NULL, 3 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
        if (all == MAP_FAILED || mprotect(all, page, PROT_NONE) || mprotect(all + 2 * page, page, PROT_NONE)) abort();
    }
    return end ? all + 2 * page - size : all + page;
}

/* Arrays of each kind with every length up to 70, at both ends of a page. */
static void at_the_edge(void) {
    for (int n = 0; n < 70; n++) {
        for (int end = 0; end < 2; end++) {
            int64_t want = 0;
#define FILL(type, value) type *a = (type *)edge((size_t)n * sizeof(type), end); want = 0; \
            for (int i = 0; i < n; i++) { a[i] = (type)(value); want += (int64_t)a[i]; }
#define SAME(got) if ((int64_t)(got) != want) { printf("%s: %d\n", #got, n); abort(); }
            { FILL(int64_t, i * 5 - 100) SAME(geo_sum(n, a))
              if (geo_find(n, a, 1) != -1 || (n && geo_find(n, a, a[n - 1]) != n - 1)) { printf("find: %d\n", n); abort(); }
              geo_fill(n, a, 3); want = 3 * n; SAME(geo_sum(n, a)) }
            { FILL(int32_t, i * 1000003) SAME(geo_ints(n, a)) }
            { FILL(int16_t, i * 1009 - 30000) SAME(geo_shorts(n, a)) }
            { FILL(uint8_t, i * 37) SAME(geo_levels(n, a))
              char *text = geo_text(n, a, 0, NULL);
              if (memcmp(text, a, (size_t)n) || text[n]) abort();
              free(text);
              geo_xor(n, a, 255); int64_t before = want; want = 255 * n - before; SAME(geo_levels(n, a)) }
            { FILL(float, i * 0.5f - 7) double sum = 0; for (int i = 0; i < n; i++) sum += (double)a[i];
              if (geo_floats(n, a) != sum) abort(); }
            { FILL(double, i) SAME(geo_matrix(n, 1, a)) }
            { FILL(bool, i % 3 == 1) SAME(geo_truths(n, a)) }
            { FILL(int64_t, i * 2) SAME(geo_evens(n, a)) }
            { geo_Point *a = (geo_Point *)edge((size_t)n * sizeof *a, end);
              for (int i = 0; i < n; i++) a[i] = (geo_Point){i, -i};
              geo_scale(n, a, 2);
              for (int i = 0; i < n; i++) if (a[i].x != 2 * i || a[i].y != -i) abort(); }
        }
    }
}

/* A result over 16 bytes is written to a place of the caller. There the function writes no more than the result, and on x86-64 it
   returns where that is, which a compiler may rely on. */
static void places(void) {
    struct { int64_t before; geo_Twenty r; int32_t after; } s = {-1, {0, 0, 0, 0, 0}, -1};
#ifdef __x86_64__
    void *(*twenty)(void *, int64_t);
    memcpy(&twenty, &(geo_Twenty (*)(int64_t)){geo_twenty}, sizeof twenty);
    if (twenty(&s.r, 5) != &s.r) puts("the place is lost");
#else
    s.r = geo_twenty(5);
#endif
    if (s.before != -1 || s.after != -1 || s.r.a != 5 || s.r.e != 9) puts("written beside a result");
}

/* Numbers of fewer bytes behind a pointer have their sign, and nothing beside them is written. */
static void narrow(void) {
    struct { geo_Narrow n; int32_t after[2]; } s = {{-1, -2, -3, -4, -5}, {-7, -8}};
    printf("%ld ", (long)geo_narrow(&s.n));
    s.n = (geo_Narrow){1, 2, 3, 4, 5};
    geo_swapped(&s.n);
    printf("%d %d %d %d %d %d %d\n", s.n.a, s.n.b, s.n.c, s.n.d, s.n.e, s.after[0], s.after[1]);
}

/* Arrays that are beside each other share nothing, and each has its own length. */
static void neighbours(void) {
    struct { int64_t len[1]; uint8_t data[5]; uint8_t more[3]; } s = {{7}, {0, 0, 0, 0, 0}, {1, 2, 3}};
    printf("%ld ", (long)geo_lengths(1, s.len, 5, s.data));
    geo_mask(3, s.more, 5, s.data, 1, s.len);
    printf("%d %d\n", s.data[0], s.more[0]);
}

static void wide(void) {
    __int128 b = -((__int128)3 << 70) + 5;
    uint64_t a = UINT64_MAX;
    geo_i128 r = geo_wide((geo_u64){(int64_t)a}, (geo_i128){(int64_t)(b >> 64), (int64_t)b});
    if ((__int128)((unsigned __int128)r.high << 64 | (uint64_t)r.low) != b + a) puts("a wide number is another one");
}

int main(int argc, char **argv) {
    const char *wrong = argc > 1 ? argv[1] : "";
#define WRONG(name) if (strcmp(wrong, name) == 0)
    geo_Point a = {1, 2}, b = {3, 4}, c = geo_add(a, b);
    geo_Small s = {200, 0.25f, true};
    geo_Big big = {{1.5, 2.5}, 1000, 8};
    geo_Range r = {5, 9};
    int64_t v[5];
    int one = 1, zero = 0;
    WRONG("range") { r.to = 4; geo_mix(1, s, big, "", 0, r); }
    WRONG("odd number") geo_even(-3);
    WRONG("even") { big.even = 7; geo_mix(1, s, big, "", 0, r); }
    WRONG("small") geo_small(100);
    WRONG("null point") geo_length(NULL);
    WRONG("negative") geo_sum(-1, v);
    WRONG("huge") geo_sum(INT64_MAX / 4, v);
    WRONG("null array") geo_sum(1, NULL);
    WRONG("odd") geo_check(odd, &zero);
    WRONG("null function") geo_check(NULL, &zero);
    WRONG("taken inside") { held = geo_path(); geo_lent(held, taker, NULL); }
    WRONG("changed inside") { held = geo_path(); geo_lent(held, pusher, NULL); }
    WRONG("array changed inside") geo_during(3, v, writer, v);
    WRONG("array read inside") geo_during(3, v, summer, v + 1);
    WRONG("odd element") { v[0] = 2; v[1] = 4; v[2] = 5; geo_evens(3, v); }
    WRONG("overlap") geo_add_to(3, v, v + 2);
    WRONG("array read twice inside") geo_during(3, v, summer, v);
    WRONG("overlap of a byte") { uint8_t *u = (uint8_t *)v; geo_mask(3, u, 4, u + 2, 0, NULL); }
    WRONG("overlap of a byte at the end") { uint8_t *u = (uint8_t *)v; geo_mask(3, u + 3, 4, u, 0, NULL); }
    WRONG("overlap of two kinds") { geo_mask(0, NULL, 5, (uint8_t *)v + 7, 1, v); }
    WRONG("used while it is changed") { held = geo_path(); geo_change(held, looker, NULL); }
    WRONG("freed inside") { geo_vec_Vec_i64 *u = geo_squares(3); geo_lent_row(u, freer, u); }
    WRONG("wrapped") { geo_vec_Vec_i64 *u = geo_squares(3); geo_wrap(u); geo_vec_Vec_i64_size(u); }
    WRONG("swap") { int64_t u[3]; geo_swap(3, v, u); }
    WRONG("lose") geo_lose(3, v);
    WRONG("lose nothing") geo_lose(0, v);
    WRONG("text of an array") geo_to_text(3, (uint8_t *)v);
    WRONG("empty") { int64_t left; char *name; geo_pop(geo_path(), &left, &name, NULL); }
    WRONG("null result") { geo_Path *p = geo_path(); geo_push(p, a); geo_pop(p, NULL, NULL, NULL); }
    WRONG("in the library") { geo_vec_Vec_i64 *u = geo_squares(9); geo_fill(9, (int64_t *)geo_vec_Vec_i64_data(u), 1); }
    WRONG("freed vector") { geo_vec_Vec_i64 *u = geo_squares(9); geo_vec_Vec_i64_free(u); geo_vec_Vec_i64_size(u); }
    WRONG("twice") { geo_Path *p = geo_path(); geo_free(p); geo_free(p); }
    WRONG("same") { geo_Path *p = geo_path(); geo_joined(p, p, geo_path()); }
    WRONG("same lent") { geo_Path *p = geo_path(); geo_joined(p, geo_path(), p); }
    WRONG("type") { geo_free((geo_Path *)geo_squares(3)); }
    WRONG("garbage") { geo_free((geo_Path *)v); }
    WRONG("odd pointer") { geo_free((geo_Path *)((char *)geo_path() + 1)); }
    WRONG("null") geo_free(NULL);
    printf("%g %g\n", c.x, c.y);
    geo_Big m = geo_mix(7, s, big, "xy", 2, r);
    printf("%g %g %ld %ld\n", m.p.x, m.p.y, (long)m.n, (long)m.even);
    geo_Small t = geo_small(3);
    printf("%d %g %d\n", t.a, t.b, t.c);
    printf("%g\n", geo_length(&a));
    geo_move(&a, 10);
    printf("%g %g\n", a.x, a.y);
    int64_t *w = malloc(5 * sizeof *w);
    geo_fill(5, w, 9);
    w[2] = 1;
    printf("%ld %ld\n", (long)geo_sum(5, w), (long)geo_sum(0, NULL));
    free(w);
    geo_Path *p = geo_path(), *q = geo_path();
    for (int i = 0; i < 100; i++) {
        int64_t n = geo_push(p, c);
        if (n != i + 1) abort();
    }
    geo_push(q, c);
    printf("%ld ", (long)geo_points(p));
    geo_Path *z = geo_path();
    printf("%ld\n", (long)geo_joined(p, q, z));
    geo_free(z);
    geo_vec_Vec_i64 *sq = geo_squares(100);
    const int64_t *d = geo_vec_Vec_i64_data(sq);
    int64_t n = geo_vec_Vec_i64_size(sq), sum = 0;
    for (int64_t i = 0; i < n; i++) sum += d[i];
    /* A part of the memory of the library, as an array that C lends. */
    printf("%ld %ld %ld\n", (long)n, (long)sum, (long)geo_sum(n, d));
    geo_vec_Vec_i64_free(sq);
    int64_t calls = 0;
    geo_Point e = geo_each(10, step, &calls);
    printf("%g %g %ld %ld\n", e.x, e.y, (long)calls, (long)geo_check(odd, &one));

    p = geo_path();
    geo_push(p, a);
    geo_push(p, b);
    int64_t left = 0;
    char *name = NULL;
    size_t size = 0;
    geo_Point last = geo_pop(p, &left, &name, &size);
    printf("%g %g %ld %s %zu %ld\n", last.x, last.y, (long)left, name, size, (long)geo_points(p));
    free(name);
    geo_Path *old = geo_renew(p);
    printf("%ld %ld\n", (long)geo_points(p), (long)geo_points(old));
    held = old;
    int64_t inside = 0;
    geo_lent(old, reader, &inside);
    geo_free(p);
    geo_free(old);
    printf("%ld\n", (long)inside);

    geo_Point many[3] = {{1, 2}, {3, 4}, {5, 6}};
    geo_scale(3, many, 10);
    printf("%g %g %g %g\n", many[0].x, many[0].y, many[2].x, many[2].y);
    int64_t x[4] = {1, 2, 3, 4}, y[4] = {10, 20, 30, 40};
    geo_add_to(4, x, y);
    geo_same(4, x, y);
    /* The same memory twice, which nothing changes, also with two lengths. */
    printf("%ld %ld %ld\n", (long)y[3], (long)geo_both(4, x, 4, x), (long)geo_both(4, x, 2, x));
    geo_during(4, x, other, &inside);
    geo_vec_Vec_i64 *kept = geo_keep(4, x);
    printf("%ld %ld\n", (long)inside, (long)geo_vec_Vec_i64_data(kept)[3]);
    geo_vec_Vec_i64_free(kept);
    geo_vec_Vec_i64 *none = geo_keep(0, NULL);
    printf("%ld %d\n", (long)geo_vec_Vec_i64_size(none), geo_vec_Vec_i64_data(none) != NULL);
    geo_vec_Vec_i64_free(none);
    at_the_edge();
    places();
    narrow();
    neighbours();
    wide();
    /* Without its test, a function takes what is wrong. */
    printf("%ld %d\n", (long)geo_even_unchecked(-3), geo_small_unchecked(120).a);
    geo_Wrap *wrap = geo_wrap(geo_squares(4));
    sq = geo_unwrap(wrap);
    p = geo_path();
    geo_push(p, a);
    geo_Halves *halves = geo_both_of(p, geo_path());
    double back = 0;
    printf("%ld %ld %g ", (long)geo_vec_Vec_i64_size(sq), (long)geo_count(halves), geo_turn(3, &back));
    printf("%g\n", back);
    geo_vec_Vec_i64_free(sq);
    geo_drop(halves);
    int fourth = 4;
    if (geo_even(-4) != -4) abort();
    geo_fun_Proc_i64_i64 *hook = geo_hook(odd, &fourth);
    printf("%ld ", (long)geo_call(hook, 1));
    fourth = 40;
    printf("%ld\n", (long)geo_call(hook, 2));
    geo_unhook(hook);
    puts("done");
}
