// Binary trees: allocate, walk and free, over and over.
// A leaf is a node without children and an object of its own.
"use strict";

class Tree {
  constructor(left, right) {
    this.left = left;
    this.right = right;
  }
}

function make(depth) {
  return depth === 0 ? new Tree(null, null) : new Tree(make(depth - 1), make(depth - 1));
}

function check(t) {
  return t.left === null ? 1 : check(t.left) + check(t.right) + 1;
}

function rounds(max) {
  for (let depth = 4, iterations = 65536; depth <= max; depth += 2, iterations >>= 2) {
    let sum = 0;
    for (let i = 0; i < iterations; i++) sum += check(make(depth));
    console.log(`trees of depth ${depth} ${sum}`);
  }
}

function main() {
  console.log(`stretch tree of depth 17 ${check(make(17))}`);
  const long = make(16);
  rounds(16);
  console.log(`long lived tree of depth 16 ${check(long)}`);
}
main();
