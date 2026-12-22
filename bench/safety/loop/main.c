#include <stdio.h>
int main(int argc, char **argv) {
  long n = argc * 5;
  long i = 0;
  while (i != n) i += 2;
  printf("%ld\n", i);
  return 0;
}
