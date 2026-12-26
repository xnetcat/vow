#include <stdio.h>

static long depth(long n, volatile long *at) {
  volatile long here = n;
  return n == 0 ? *at : depth(n - 1, &here) + here;
}

int main(int argc, char **argv) {
  (void)argv;
  long x = 0;
  printf("%ld\n", depth(argc * 100000000L, &x));
  return 0;
}
