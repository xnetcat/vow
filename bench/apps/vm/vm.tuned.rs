// An interpreter for a small register bytecode, running about 100 million instructions.
// The machine has 16 registers and stops when it runs off the end of the program (tuned port).
//
// Tuned: the program is decoded once into instructions of eight bytes with every field at a
// fixed place, padded with `Halt` to a power of two, so that masking the program counter
// replaces the test for the end. (Safe Rust has no computed goto.)

#[derive(Clone, Copy)]
enum Insn {
    Ldi(u8, i32),
    Add(u8, u8, u8),
    Sub(u8, u8, u8),
    Addi(u8, u8, i32),
    Modi(u8, u8, i32),
    Jlt(u8, u8, u32),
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

// Longer than the program.
const SIZE: usize = 32;

#[derive(Clone, Copy)]
#[repr(u8)]
enum Op {
    Ldi,
    Add,
    Sub,
    Addi,
    Modi,
    Jlt,
    Out,
    Halt,
}

#[derive(Clone, Copy)]
#[repr(C, align(8))]
struct Code {
    op: Op,
    a: u8,
    b: u8,
    c: u8,
    imm: i32, // the constant, or the jump target
}

fn decode(insn: Insn) -> Code {
    let (op, a, b, c, imm) = match insn {
        Ldi(a, imm) => (Op::Ldi, a, 0, 0, imm),
        Add(a, b, c) => (Op::Add, a, b, c, 0),
        Sub(a, b, c) => (Op::Sub, a, b, c, 0),
        Addi(a, b, imm) => (Op::Addi, a, b, 0, imm),
        Modi(a, b, imm) => (Op::Modi, a, b, 0, imm),
        Jlt(a, b, to) => (Op::Jlt, a, b, 0, to as i32),
        Out(a) => (Op::Out, a, 0, 0, 0),
    };
    Code { op, a, b, c, imm }
}

fn run(program: &[Insn]) {
    assert!(program.len() < SIZE);
    let mut code = [Code { op: Op::Halt, a: 0, b: 0, c: 0, imm: 0 }; SIZE];
    for (c, &insn) in code.iter_mut().zip(program) {
        *c = decode(insn);
    }
    // One register for every value of a byte: no bounds checks and no masks.
    let mut r = [0i64; 256];
    let mut pc = 0;
    loop {
        let i = code[pc % SIZE];
        pc += 1;
        let (a, b, c, imm) = (usize::from(i.a), usize::from(i.b), usize::from(i.c), i64::from(i.imm));
        match i.op {
            Op::Ldi => r[a] = imm,
            Op::Add => r[a] = r[b] + r[c],
            Op::Sub => r[a] = r[b] - r[c],
            Op::Addi => r[a] = r[b] + imm,
            Op::Modi => r[a] = r[b] % imm,
            Op::Jlt => {
                if r[a] < r[b] {
                    pc = imm as usize;
                }
            }
            Op::Out => println!("{}", r[a]),
            Op::Halt => return,
        }
    }
}

fn main() {
    // Keep the program opaque, so that it is interpreted and not folded away.
    run(std::hint::black_box(&PROGRAM));
}
