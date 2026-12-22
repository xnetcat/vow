// An interpreter for a small register bytecode, running about 100 million instructions.
// The machine has 16 registers and stops when it runs off the end of the program.
#include <stdint.h>
#include <stdio.h>

enum Op { LDI, ADD, SUB, ADDI, MODI, JLT, OUT };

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
};

static void run(const Insn *code, size_t n) {
  int64_t r[16] = {0};
  for (size_t pc = 0; pc < n;) {
    Insn i = code[pc];
    switch (i.op) {
    case LDI: r[i.a] = i.imm; pc++; break;
    case ADD: r[i.a] = r[i.b] + r[i.c]; pc++; break;
    case SUB: r[i.a] = r[i.b] - r[i.c]; pc++; break;
    case ADDI: r[i.a] = r[i.b] + i.imm; pc++; break;
    case MODI: r[i.a] = r[i.b] % i.imm; pc++; break;
    case JLT: pc = r[i.a] < r[i.b] ? (size_t)i.imm : pc + 1; break;
    case OUT: printf("%lld\n", (long long)r[i.a]); pc++; break;
    default: __builtin_unreachable();
    }
  }
}

int main(void) {
  run(program, sizeof program / sizeof *program);
  return 0;
}
