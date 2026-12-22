// An interpreter for a small register bytecode, running about 100 million instructions.
// The machine has 16 registers and stops when it runs off the end of the program.

#[derive(Clone, Copy)]
enum Insn {
    Ldi(u8, i64),
    Add(u8, u8, u8),
    Sub(u8, u8, u8),
    Addi(u8, u8, i64),
    Modi(u8, u8, i64),
    Jlt(u8, u8, usize),
    Out(u8),
}

use Insn::*;

//   for i in 0..1000 {
//     for j in 0..10000 {
//       x = x + 7919; if x >= 65521 { x = x - 65521 }
//       sum = sum + x; if x - j >= 10000 { count = count + 1 }; sum = sum + j
//     }
//     sum = sum mod 1000003
//   }
//   print sum, count, x
const PROGRAM: [Insn; 24] = [
    Ldi(0, 0),
    Ldi(1, 1000),
    Ldi(3, 10000),
    Ldi(4, 1),
    Ldi(5, 0),
    Ldi(7, 0),
    Ldi(6, 65521),
    Ldi(2, 0),
    Addi(4, 4, 7919),
    Jlt(4, 6, 11),
    Sub(4, 4, 6),
    Add(5, 5, 4),
    Sub(8, 4, 2),
    Jlt(8, 3, 15),
    Addi(7, 7, 1),
    Add(5, 5, 2),
    Addi(2, 2, 1),
    Jlt(2, 3, 8),
    Modi(5, 5, 1000003),
    Addi(0, 0, 1),
    Jlt(0, 1, 7),
    Out(5),
    Out(7),
    Out(4),
];

fn run(code: &[Insn]) {
    let mut r = [0i64; 16];
    // Register numbers are below 16; masking says so without a bounds check.
    let reg = |x: u8| usize::from(x & 15);
    let mut pc = 0;
    while let Some(&insn) = code.get(pc) {
        pc += 1;
        match insn {
            Ldi(a, imm) => r[reg(a)] = imm,
            Add(a, b, c) => r[reg(a)] = r[reg(b)] + r[reg(c)],
            Sub(a, b, c) => r[reg(a)] = r[reg(b)] - r[reg(c)],
            Addi(a, b, imm) => r[reg(a)] = r[reg(b)] + imm,
            Modi(a, b, imm) => r[reg(a)] = r[reg(b)] % imm,
            Jlt(a, b, to) => {
                if r[reg(a)] < r[reg(b)] {
                    pc = to;
                }
            }
            Out(a) => println!("{}", r[reg(a)]),
        }
    }
}

fn main() {
    // Keep the program opaque, so that it is interpreted and not folded away.
    run(std::hint::black_box(&PROGRAM));
}
