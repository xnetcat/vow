#include <stdio.h>
static long sum(long n) { return n == 0 ? 0 : n + sum(n - 1); }
int main(int argc, char **argv) {
  printf("%ld\n", sum(-argc));
  return 0;
}
