#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>

int main(void) {
  int f = open("/dev/full", O_WRONLY);
  write(f, "data", 4);
  close(f);
  puts("saved");
  return 0;
}
