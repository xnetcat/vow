#include <stdio.h>

int main(void) {
  int n = 0;
  for (int i = 0; i < 100; i++) n += fopen("/dev/null", "r") != 0;
  printf("%d\n", n);
  return 0;
}
