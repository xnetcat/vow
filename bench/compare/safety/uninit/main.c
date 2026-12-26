#include <stdio.h>

int main(int argc, char **argv) {
  (void)argv;
  int a;
  if (argc > 1) a = 1;
  printf("%d\n", a);
  return 0;
}
