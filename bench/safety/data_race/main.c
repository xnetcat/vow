#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#define N 20000000L
static long counts[64];
static long buckets;
static pthread_barrier_t start;
static void *work(void *arg) {
  pthread_barrier_wait(&start);
  for (long i = 0; i < N; i++) counts[i % buckets]++;
  return arg;
}
int main(int argc, char **argv) {
  buckets = argc * 4;
  pthread_barrier_init(&start, NULL, 2);
  pthread_t a, b;
  pthread_create(&a, NULL, work, NULL);
  pthread_create(&b, NULL, work, NULL);
  pthread_join(a, NULL);
  pthread_join(b, NULL);
  long total = 0;
  for (int i = 0; i < 64; i++) total += counts[i];
  printf("%ld\n", total);
  return 0;
}
