#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
  (void)argv;
  int *v = malloc(4 * sizeof *v), len = 4;
  for (int i = 0; i < 4; i++) v[i] = argc;
  int *first = &v[0];
  v = realloc(v, 100000 * sizeof *v);
  for (int i = len; i < 100000; i++) v[i] = 9;
  v[0] = 5;
  printf("%d\n", *first == 5);
  free(v);
  return 0;
}
