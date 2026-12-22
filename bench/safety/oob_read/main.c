#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  long *a = malloc(4 * sizeof *a);
  for (int i = 0; i < 4; i++) a[i] = 7;
  long i = argc * 4;
  printf("%ld\n", a[i]);
  free(a);
  return 0;
}
