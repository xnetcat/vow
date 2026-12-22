#include <stdio.h>
struct account { long scores[4]; long balance; };
int main(int argc, char **argv) {
  struct account acc = { {0, 0, 0, 0}, 100 };
  long i = argc * 4;
  acc.scores[i] = 999;
  printf("balance %ld\n", acc.balance);
  return 0;
}
