// Binary trees: allocate, walk and free, over and over (tuned port).
// A leaf is a node without children and a heap block of its own.
//
// Tuned: nodes are freed in the order in which they were allocated, a parent before its
// children, which leaves malloc's free lists in an order that suits the next tree; the walks
// call themselves for the left child only.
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

// Adds the number of nodes of t to n.
static int64_t count(const Tree *t, int64_t n) {
  for (; t->left; t = t->right) n = count(t->left, n + 1);
  return n + 1;
}

static int64_t check(const Tree *t) { return count(t, 0); }

static void release(Tree *t) {
  for (;;) {
    Tree *left = t->left, *right = t->right;
    free(t);
    if (!left) return;
    release(left);
    t = right;
  }
}

static void show(const char *label, int depth, int64_t nodes) {
  printf("%s%d %lld\n", label, depth, (long long)nodes);
}

static void rounds(int max) {
  for (int depth = 4, iterations = 65536; depth <= max; depth += 2, iterations /= 4) {
    int64_t sum = 0;
    for (int i = 0; i < iterations; i++) {
      Tree *t = make(depth);
      sum += check(t);
      release(t);
    }
    show("trees of depth ", depth, sum);
  }
}

int main(void) {
  Tree *stretch = make(17);
  show("stretch tree of depth ", 17, check(stretch));
  release(stretch);
  Tree *long_lived = make(16);
  rounds(16);
  show("long lived tree of depth ", 16, check(long_lived));
  release(long_lived);
  return 0;
}
