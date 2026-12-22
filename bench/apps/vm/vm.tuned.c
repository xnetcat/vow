// An interpreter for a small register bytecode, running about 100 million instructions.
// The machine has 16 registers and stops when it runs off the end of the program (tuned port).
//
// Tuned: direct threading. The program is decoded once into instructions that hold the
// address of their handler, every handler jumps straight to the next one (GNU C's computed
// goto), and a HALT at the end replaces the test of the program counter.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum Op { LDI, ADD, SUB, ADDI, MODI, JLT, OUT, HALT };

typedef struct {
  uint8_t op, a, b, c;
  int32_t imm; // the constant, or the jump target
} Insn;

//   for i in 0..1000 {
//     for j in 0..10000 {
//       x = x + 7919; if x >= 65521 { x = x - 65521 }
//       sum = sum + x; if x - j >= 10000 { count = count + 1 }; sum = sum + j
//     }
//     sum = sum mod 1000003
//   }
//   print sum, count, x
static const Insn program[] = {
    {LDI, 0, 0, 0, 0},        {LDI, 1, 0, 0, 1000},  {LDI, 3, 0, 0, 10000},
    {LDI, 4, 0, 0, 1},        {LDI, 5, 0, 0, 0},     {LDI, 7, 0, 0, 0},
    {LDI, 6, 0, 0, 65521},    {LDI, 2, 0, 0, 0},     {ADDI, 4, 4, 0, 7919},
    {JLT, 4, 6, 0, 11},       {SUB, 4, 4, 6, 0},     {ADD, 5, 5, 4, 0},
    {SUB, 8, 4, 2, 0},        {JLT, 8, 3, 0, 15},    {ADDI, 7, 7, 0, 1},
    {ADD, 5, 5, 2, 0},        {ADDI, 2, 2, 0, 1},    {JLT, 2, 3, 0, 8},
    {MODI, 5, 5, 0, 1000003}, {ADDI, 0, 0, 0, 1},    {JLT, 0, 1, 0, 7},
    {OUT, 5, 0, 0, 0},        {OUT, 7, 0, 0, 0},     {OUT, 4, 0, 0, 0},
    {HALT, 0, 0, 0, 0},
};

typedef struct {
  const void *go; // the handler
  uint8_t a, b, c;
  int32_t imm; // the constant, or the distance to the jump target
} Code;

static void run(const Insn *code, size_t n) {
  static const void *const labels[] = {&&ldi, &&add, &&sub, &&addi, &&modi, &&jlt, &&out, &&halt};
  Code *start = malloc(n * sizeof *start);
  if (!start) exit(1);
  for (size_t k = 0; k < n; k++) {
    Insn i = code[k];
    start[k] = (Code){labels[i.op], i.a, i.b, i.c, i.op == JLT ? i.imm - (int32_t)k : i.imm};
  }
  int64_t r[16] = {0};
  const Code *i = start;
#define NEXT goto *i->go
  NEXT;
ldi:
  r[i->a] = i->imm;
  i++;
  NEXT;
add:
  r[i->a] = r[i->b] + r[i->c];
  i++;
  NEXT;
sub:
  r[i->a] = r[i->b] - r[i->c];
  i++;
  NEXT;
addi:
  r[i->a] = r[i->b] + i->imm;
  i++;
  NEXT;
modi:
  r[i->a] = r[i->b] % i->imm;
  i++;
  NEXT;
jlt:
  if (r[i->a] < r[i->b]) {
    i += i->imm;
    NEXT;
  }
  i++;
  NEXT;
out:
  printf("%lld\n", (long long)r[i->a]);
  i++;
  NEXT;
halt:
  free(start);
}

int main(void) {
  run(program, sizeof program / sizeof *program);
  return 0;
}
