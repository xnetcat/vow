#include <assert.h>
#include <stdio.h>
static long clamp(long n, long x) {
  long r = x < 0 ? 0 : x < n ? x : n;
  assert(0 <= r && r < n); /* specification */
  return r;
}
int main(int argc, char **argv) {
  printf("%ld\n", clamp(4, argc + 8));
  return 0;
}
