// An interpreter for a small register bytecode, running about 100 million instructions.
// The machine has 16 registers and stops when it runs off the end of the program.
using System;

enum Op : byte { Ldi, Add, Sub, Addi, Modi, Jlt, Out }

readonly record struct Insn(Op Op, byte A, byte B = 0, byte C = 0, int Imm = 0);

static class Program {
  //   for i in 0..1000 {
  //     for j in 0..10000 {
  //       x = x + 7919; if x >= 65521 { x = x - 65521 }
  //       sum = sum + x; if x - j >= 10000 { count = count + 1 }; sum = sum + j
  //     }
  //     sum = sum mod 1000003
  //   }
  //   print sum, count, x
  static readonly Insn[] Code = {
    new(Op.Ldi, 0, 0, 0, 0), new(Op.Ldi, 1, 0, 0, 1000), new(Op.Ldi, 3, 0, 0, 10000),
    new(Op.Ldi, 4, 0, 0, 1), new(Op.Ldi, 5, 0, 0, 0), new(Op.Ldi, 7, 0, 0, 0),
    new(Op.Ldi, 6, 0, 0, 65521), new(Op.Ldi, 2, 0, 0, 0), new(Op.Addi, 4, 4, 0, 7919),
    new(Op.Jlt, 4, 6, 0, 11), new(Op.Sub, 4, 4, 6), new(Op.Add, 5, 5, 4),
    new(Op.Sub, 8, 4, 2), new(Op.Jlt, 8, 3, 0, 15), new(Op.Addi, 7, 7, 0, 1),
    new(Op.Add, 5, 5, 2), new(Op.Addi, 2, 2, 0, 1), new(Op.Jlt, 2, 3, 0, 8),
    new(Op.Modi, 5, 5, 0, 1000003), new(Op.Addi, 0, 0, 0, 1), new(Op.Jlt, 0, 1, 0, 7),
    new(Op.Out, 5), new(Op.Out, 7), new(Op.Out, 4),
  };

  static void Run(Insn[] code) {
    var r = new long[16];
    for (int pc = 0; pc < code.Length;) {
      ref readonly Insn i = ref code[pc];
      switch (i.Op) {
        case Op.Ldi: r[i.A] = i.Imm; pc++; break;
        case Op.Add: r[i.A] = r[i.B] + r[i.C]; pc++; break;
        case Op.Sub: r[i.A] = r[i.B] - r[i.C]; pc++; break;
        case Op.Addi: r[i.A] = r[i.B] + i.Imm; pc++; break;
        case Op.Modi: r[i.A] = r[i.B] % i.Imm; pc++; break;
        case Op.Jlt: pc = r[i.A] < r[i.B] ? i.Imm : pc + 1; break;
        case Op.Out: Console.WriteLine(r[i.A]); pc++; break;
        default: throw new InvalidOperationException("bad opcode");
      }
    }
  }

  static void Main() => Run(Code);
}
