#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>

int main(void) {
  int log = open("/dev/null", O_WRONLY);
  close(log);
  int other = open("/dev/null", O_WRONLY); /* gets the number of the first */
  if (write(log, "late\n", 5) == 5) puts("written, into the other file");
  close(other);
  return 0;
}
