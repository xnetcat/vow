#include <stdio.h>
enum shape { SQUARE, RECT, TRIANGLE };
static long area(enum shape s, long a, long b) {
  long result = 0;
  switch (s) {
  case SQUARE: result = a * a; break;
  case RECT: result = a * b; break;
  }
  return result;
}
int main(int argc, char **argv) {
  printf("%ld\n", area((enum shape)(argc + 1), 4, 6));
  return 0;
}
