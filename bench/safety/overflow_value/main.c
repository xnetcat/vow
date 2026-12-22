#include <stdio.h>
int main(int argc, char **argv) {
  long price = argc * 3000000000L + 1;
  long quantity = argc * 4000000000L + 1;
  printf("%ld\n", price * quantity);
  return 0;
}
