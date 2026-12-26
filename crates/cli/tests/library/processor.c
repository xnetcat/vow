// Prints what `what_the_processor_has` in library.rs wants, from the library `all`.
#include "all.h"
#include <inttypes.h>
#include <stdio.h>
int main(int n, char **a) {
    (void)a;
    char s[1000];
    for (int i = 0; i < 1000; i++) s[i] = '0' + i % 10;
    // Whatever the stack of the host holds is no list of the kernel.
    volatile long there[64 * 1024];
    for (int i = 0; i < 64 * 1024; i++) there[i] = -n;
    (void)there[0];
    const char *aes = all_one_has(1) ? "true" : "false", *sha256 = all_one_has(2) ? "true" : "false";
    printf("%s %s %" PRId64 "\n", aes, sha256, all_one_hash(s, sizeof s));
}
