#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
  long sum = 0;
  for (int i = 0; i < 200 * argc; i++) {
    char *buf = malloc(1 << 20);
    memset(buf, 1, 1 << 20);
    sum += buf[i];
  }
  printf("%ld\n", sum);
  return 0;
}
