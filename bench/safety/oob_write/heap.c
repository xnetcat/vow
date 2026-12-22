#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  long *scores = calloc(4, sizeof *scores);
  long i = argc * 4;
  scores[i] = 999;
  printf("first %ld\n", scores[0]);
  free(scores);
  return 0;
}
