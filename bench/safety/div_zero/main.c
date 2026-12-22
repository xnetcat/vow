#include <stdio.h>
int main(int argc, char **argv) {
  long count = argc - 1;
  printf("%ld\n", 100 / count);
  return 0;
}
