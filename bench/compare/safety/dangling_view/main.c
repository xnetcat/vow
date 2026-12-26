#include <stdio.h>
#include <string.h>

static const char *name(int n) {
  char s[16];
  snprintf(s, sizeof s, "user%d", n);
  char *volatile p = s;
  return p;
}

int main(int argc, char **argv) {
  (void)argv;
  const char *p = name(argc);
  char other[64];
  memset(other, 'x', 63);
  other[63] = 0;
  printf("%.8s %.1s\n", p, other);
  return 0;
}
