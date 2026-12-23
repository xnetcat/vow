// The binary trees of `bench/apps/trees`, four times as many, on all processors: one large
// tree is made, walked and freed by several threads, and many smaller ones are, each by one.
#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct Tree {
  struct Tree *left, *right;
} Tree;

static Tree *make(int depth) {
  Tree *t = malloc(sizeof *t);
  if (!t) exit(1);
  if (depth == 0) {
    t->left = t->right = NULL;
  } else {
    t->left = make(depth - 1);
    t->right = make(depth - 1);
  }
  return t;
}

static int64_t check(const Tree *t) {
  return t->left ? check(t->left) + check(t->right) + 1 : 1;
}

static void release(Tree *t) {
  if (t->left) {
    release(t->left);
    release(t->right);
  }
  free(t);
}

// The same, with the two halves at the same time on the first `forks` levels: a new thread
// for one of them. `threads` is how many processors there are, `forks` its logarithm.
static int threads, forks;

static void start(pthread_t *thread, void *(*run)(void *), void *arg) {
  if (pthread_create(thread, NULL, run, arg)) exit(1);
}

typedef struct {
  int depth, forks;
  Tree *tree;
  int64_t nodes;
} Job;

static void *make_par(void *arg) {
  Job *job = arg;
  if (job->forks == 0) {
    job->tree = make(job->depth);
    return NULL;
  }
  Job left = {.depth = job->depth - 1, .forks = job->forks - 1}, right = left;
  pthread_t other;
  start(&other, make_par, &right);
  make_par(&left);
  pthread_join(other, NULL);
  Tree *t = malloc(sizeof *t);
  if (!t) exit(1);
  *t = (Tree){left.tree, right.tree};
  job->tree = t;
  return NULL;
}

static void *check_par(void *arg) {
  Job *job = arg;
  if (job->forks == 0) {
    job->nodes = check(job->tree);
    return NULL;
  }
  Job left = {.tree = job->tree->left, .forks = job->forks - 1};
  Job right = {.tree = job->tree->right, .forks = job->forks - 1};
  pthread_t other;
  start(&other, check_par, &right);
  check_par(&left);
  pthread_join(other, NULL);
  job->nodes = left.nodes + right.nodes + 1;
  return NULL;
}

static void *release_par(void *arg) {
  Job *job = arg;
  if (job->forks == 0) {
    release(job->tree);
    return NULL;
  }
  Job left = {.tree = job->tree->left, .forks = job->forks - 1};
  Job right = {.tree = job->tree->right, .forks = job->forks - 1};
  pthread_t other;
  start(&other, release_par, &right);
  release_par(&left);
  pthread_join(other, NULL);
  free(job->tree);
  return NULL;
}

static void show(const char *label, int depth, int64_t nodes) {
  printf("%s%d %lld\n", label, depth, (long long)nodes);
}

// Many trees of one depth: every thread takes the next 64th of them until there are none.
typedef struct {
  int depth, iterations, grain;
  atomic_int next;
  atomic_llong sum;
} Loop;

static void *trees(void *arg) {
  Loop *loop = arg;
  int64_t sum = 0;
  for (;;) {
    int i = atomic_fetch_add(&loop->next, loop->grain);
    if (i >= loop->iterations) break;
    for (int end = i + loop->grain; i < end; i++) {
      Tree *t = make(loop->depth);
      sum += check(t);
      release(t);
    }
  }
  atomic_fetch_add(&loop->sum, sum);
  return NULL;
}

static void rounds(int max) {
  for (int depth = 4, iterations = 262144; depth <= max; depth += 2, iterations /= 4) {
    Loop loop = {.depth = depth, .iterations = iterations, .grain = iterations >= 64 ? iterations / 64 : 1};
    pthread_t others[threads];
    for (int k = 1; k < threads; k++) start(&others[k], trees, &loop);
    trees(&loop);
    for (int k = 1; k < threads; k++) pthread_join(others[k], NULL);
    show("trees of depth ", depth, loop.sum);
  }
}

int main(void) {
  cpu_set_t cpus;
  if (sched_getaffinity(0, sizeof cpus, &cpus)) return 1;
  threads = CPU_COUNT(&cpus);
  while (1 << forks < threads) forks++;
  Job stretch = {.depth = 17, .forks = forks};
  make_par(&stretch);
  check_par(&stretch);
  show("stretch tree of depth ", 17, stretch.nodes);
  release_par(&stretch);
  Job long_lived = {.depth = 16, .forks = forks};
  make_par(&long_lived);
  rounds(16);
  check_par(&long_lived);
  show("long lived tree of depth ", 16, long_lived.nodes);
  release_par(&long_lived);
  return 0;
}
