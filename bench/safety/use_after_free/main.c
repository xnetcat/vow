#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
  char *name = malloc(32 * argc);
  strcpy(name, "alice");
  free(name);
  char *other = malloc(32 * argc);
  strcpy(other, "mallory");
  printf("%s %s\n", other, name);
  free(other);
  return 0;
}
