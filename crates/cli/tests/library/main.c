// Calls everything of all.vow. The first argument says what to do; it prints what differs from what it should be.
#include "all.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void set_hook(long (*f)(long));

static int bad;
#define IS(what, want) do { if (!(what)) { printf("line %d: %s\n", __LINE__, want); bad = 1; } } while (0)
#define SAME(x) IS(x, #x)

static void text(char *got, size_t size, const char *want, size_t n) {
    SAME(size == n && memcmp(got, want, n + 1) == 0);
    free(got);
}

static void values(void) {
    SAME(t_not(true) == false && t_not(false) == true);
    SAME(t_half(5.0) == 2.5 && t_half(-0.0) == 0.0);
    size_t n;
    char *z = all_zeros(&n);
    text(z, n, "a\0b", 3);
    char *m = t_many(1, 2.5, "drei", 4, true, 5, 6, INT64_MIN, 8.5, "", 0, 9, false, -10.25, &n);
    const char *want = "1 2.5 drei true 5 6 -9223372036854775808 8.5  9 false -10.25";
    text(m, n, want, strlen(want));
    SAME(t_words(1, 2, "abcd", 4, 3) == 4321);
    SAME(t_div(7, 2) == 3 && t_div_unchecked(7, 2) == 3 && t_div(INT64_MAX, -1) == -INT64_MAX);
    SAME(t_promised(1) == 1);
    m = t_first_argument(&n);
    text(m, n, "one", 3);
    m = t_variable("LIBRARY", 7, &n);
    text(m, n, "from C", 6);
    m = t_variable("LIBRARY_", 8, &n);
    text(m, n, "missing", 7);
    // A text of a megabyte, there and back.
    size_t size = 1 << 20;
    char *big = malloc(size + 1);
    memset(big, 'x', size);
    big[size] = 0;
    m = t_many(0, 0.5, big, size, false, 0, 0, 0, 0.5, "end", 3, 0, true, 0.5, NULL);
    SAME(strlen(m) == size + strlen("0 0.5  false 0 0 0 0.5 end 0 true 0.5"));
    free(m);
    free(big);
}

static void stacks(void) {
    t_Stack *a = t_stack(), *b = t_stack();
    for (int64_t i = 0; i < 100000; i++) {
        a = t_push(a, i);
        if (i % 3 == 0) b = t_push(b, -i);
    }
    SAME(t_depth(a) == 100000 && t_top(a) == 99999 && t_top_unchecked(a) == 99999);
    SAME(t_depth(b) == 33334 && t_top(b) == -99999);
    t_done(a);
    t_done(b);
    // What is freed is used again, so this needs no more memory than one of them.
    for (int i = 0; i < 1000000; i++) t_done(t_push(t_stack(), i));
}

// Several threads at once, each with values of its own, and stacks from the smallest size of ARM64 Linux on.
static void *work(void *arg) {
    int64_t k = *(int64_t *)arg;
    for (int64_t round = 0; round < 200; round++) {
        t_Stack *s = t_stack();
        for (int64_t i = 0; i < 100; i++) s = t_push(s, i * k);
        SAME(t_depth(s) == 100 && t_top(s) == 99 * k);
        t_done(s);
        size_t n;
        char *r = t_many(k, 0.5, "x", 1, true, 0, 0, 0, 0.5, "y", 1, 0, true, 0.5, &n);
        SAME(strtoll(r, NULL, 10) == k && n == strlen(r));
        free(r);
    }
    SAME(t_deep(100) == 50);
    return NULL;
}

static void threads(void) {
    pthread_t t[8];
    int64_t k[8];
    for (int i = 0; i < 8; i++) {
        pthread_attr_t attr;
        pthread_attr_init(&attr);
        SAME(pthread_attr_setstacksize(&attr, (size_t)131072 << (i % 3)) == 0);
        k[i] = i + 1;
        SAME(pthread_create(&t[i], &attr, work, &k[i]) == 0);
        pthread_attr_destroy(&attr);
    }
    for (int i = 0; i < 8; i++) pthread_join(t[i], NULL);
}

static t_Stack *shared;
static long back(long n) {
    // The library is in the middle of a call.
    shared = t_push(shared, n);
    char *z = all_zeros(NULL);
    long is = z[0] == 'a' ? n * 2 : -1;
    free(z);
    return n > 0 ? is + t_through(n - 1) : is;
}

static void through(void) {
    set_hook(back);
    shared = t_stack();
    SAME(t_through(0) == 1);
    SAME(t_through(20) == 20 * 21 + 21);
    SAME(t_depth(shared) == 22 && t_top(shared) == 0);
    t_done(shared);
    t_steps(3);
}

static void *deep(void *arg) {
    (void)arg;
    return (void *)(intptr_t)t_deep(INT64_MAX);
}

int main(int argc, char **argv) {
    const char *what = argc > 1 ? argv[1] : "";
    if (!strcmp(what, "div")) t_div(1, 0);
    else if (!strcmp(what, "div2")) t_div(-1, 1);
    else if (!strcmp(what, "top")) t_top(t_stack());
    else if (!strcmp(what, "null")) t_depth(NULL);
    else if (!strcmp(what, "text")) t_say(NULL, 1);
    else if (!strcmp(what, "size")) t_say("x", SIZE_MAX);
    else if (!strcmp(what, "deep")) deep(NULL);
    else if (!strcmp(what, "deep thread")) {
        pthread_t t;
        pthread_create(&t, NULL, deep, NULL);
        pthread_join(t, NULL);
    } else {
        values();
        stacks();
        threads();
        through();
        SAME(t_deep(10000) == 5000);
        SAME(t_sum(1000000) > 0);
        SAME(t_vectors(5) == 168455 && t_vectors(3000001) == 98386670453);
        t_say("caf\xc3\xa9", 5);
        t_say(NULL, 0);
        puts(bad ? "wrong" : "fine");
        return bad;
    }
    puts("still there");
    return 0;
}
