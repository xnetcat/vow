// An interpreter for a small register bytecode, running about 100 million instructions.
// The machine has 16 registers and stops when it runs off the end of the program.
// Every register stays below 2^31, so Int32Array is exact.
"use strict";
const LDI = 0, ADD = 1, SUB = 2, ADDI = 3, MODI = 4, JLT = 5, OUT = 6;

//   for i in 0..1000 {
//     for j in 0..10000 {
//       x = x + 7919; if x >= 65521 { x = x - 65521 }
//       sum = sum + x; if x - j >= 10000 { count = count + 1 }; sum = sum + j
//     }
//     sum = sum mod 1000003
//   }
//   print sum, count, x
const insn = (op, a, b = 0, c = 0, imm = 0) => ({ op, a, b, c, imm });
const program = [
  insn(LDI, 0, 0, 0, 0), insn(LDI, 1, 0, 0, 1000), insn(LDI, 3, 0, 0, 10000),
  insn(LDI, 4, 0, 0, 1), insn(LDI, 5, 0, 0, 0), insn(LDI, 7, 0, 0, 0),
  insn(LDI, 6, 0, 0, 65521), insn(LDI, 2, 0, 0, 0), insn(ADDI, 4, 4, 0, 7919),
  insn(JLT, 4, 6, 0, 11), insn(SUB, 4, 4, 6), insn(ADD, 5, 5, 4),
  insn(SUB, 8, 4, 2), insn(JLT, 8, 3, 0, 15), insn(ADDI, 7, 7, 0, 1),
  insn(ADD, 5, 5, 2), insn(ADDI, 2, 2, 0, 1), insn(JLT, 2, 3, 0, 8),
  insn(MODI, 5, 5, 0, 1000003), insn(ADDI, 0, 0, 0, 1), insn(JLT, 0, 1, 0, 7),
  insn(OUT, 5), insn(OUT, 7), insn(OUT, 4),
];

function run(code) {
  const r = new Int32Array(16);
  for (let pc = 0; pc < code.length;) {
    const i = code[pc];
    switch (i.op) {
      case LDI: r[i.a] = i.imm; pc++; break;
      case ADD: r[i.a] = r[i.b] + r[i.c]; pc++; break;
      case SUB: r[i.a] = r[i.b] - r[i.c]; pc++; break;
      case ADDI: r[i.a] = r[i.b] + i.imm; pc++; break;
      case MODI: r[i.a] = r[i.b] % i.imm; pc++; break;
      case JLT: pc = r[i.a] < r[i.b] ? i.imm : pc + 1; break;
      case OUT: console.log(String(r[i.a])); pc++; break;
      default: throw new Error("bad opcode");
    }
  }
}
run(program);
