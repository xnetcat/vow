#include <pthread.h>
#include <stdio.h>
#include <unistd.h>

static pthread_mutex_t a = PTHREAD_MUTEX_INITIALIZER, b = PTHREAD_MUTEX_INITIALIZER;

static void *other(void *x) {
  pthread_mutex_lock(&b);
  usleep(100000);
  pthread_mutex_lock(&a);
  return x;
}

int main(void) {
  pthread_t t;
  pthread_create(&t, 0, other, 0);
  pthread_mutex_lock(&a);
  usleep(100000);
  pthread_mutex_lock(&b);
  puts("done");
  return 0;
}
