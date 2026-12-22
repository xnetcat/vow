#include <stdio.h>
struct user { long age; };
static struct user alice = { 30 };
static struct user *find(long id) { return id == 1 ? &alice : NULL; }
int main(int argc, char **argv) {
  struct user *u = find(argc + 1);
  printf("%ld\n", u->age + 1);
  return 0;
}
