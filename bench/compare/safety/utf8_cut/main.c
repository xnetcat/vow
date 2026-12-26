#include <stdio.h>

int main(int argc, char **argv) {
  (void)argv;
  printf("%.*s\n", argc + 3, "caf\xc3\xa9");
  return 0;
}
