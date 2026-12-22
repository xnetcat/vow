#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
  char *name = malloc(32 * argc);
  strcpy(name, "alice");
  puts(name);
  fflush(stdout);
  free(name);
  free(name);
  puts("done");
  return 0;
}
