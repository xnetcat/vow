#include <stdint.h>
#include <stdio.h>

int main(int argc, char **argv) {
  (void)argv;
  int length = argc + 299;
  uint8_t header = length;
  printf("%d\n", header);
  return 0;
}
