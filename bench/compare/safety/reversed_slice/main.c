#include <stdio.h>
#include <string.h>

int main(int argc, char **argv) {
  (void)argv;
  char s[] = "name:value", out[16];
  size_t from = argc + 5, to = argc + 2;
  memcpy(out, s + from, to - from);
  printf("%.4s\n", out);
  return 0;
}
