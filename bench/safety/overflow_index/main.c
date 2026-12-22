#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  long *table = malloc(8 * sizeof *table);
  for (int i = 0; i < 8; i++) table[i] = 5;
  long key = argc * 400000000000000000L + 1;
  long bucket = (key * 31) % 8;
  printf("%ld\n", table[bucket]);
  free(table);
  return 0;
}
