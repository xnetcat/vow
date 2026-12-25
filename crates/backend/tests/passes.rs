//! That the passes whose loss changes no result still run: each has a program here in whose machine code
//! it shows. (What programs do is compared in every other file.) First those for x86-64, then those that only ARM64 has;
//! `recent.rs` has its program in `arm64.rs`.

mod common;
use common::vectors::{native, neon};
use common::*;
use vow_backend::Vectors;

/// Where 16 words lie that the optimiser knows nothing about.
const WORDS: i64 = 4096;

fn word(k: i64) -> Expr {
    load64(int(WORDS + 8 * k))
}

fn real(k: i64) -> Expr {
    prim(PrimOp::FLoad, vec![int(WORDS + 8 * k)])
}

fn program(mut pb: ProgramBuilder, body: impl FnOnce(&mut Fb) -> Expr) -> Program {
    let main = pb.func("main", &[], Ty::I64, |fb, _| body(fb));
    let mut p = pb.finish(main);
    p.data = vec![(WORDS, (3..19u64).flat_map(u64::to_le_bytes).collect())];
    check("a program that shows a pass", p.clone());
    p
}

/// The machine code for processors without AVX2 only, or for those with it only.
fn code(pb: ProgramBuilder, vectors: Vectors, body: impl FnOnce(&mut Fb) -> Expr) -> Vec<u8> {
    native(&program(pb, body), vectors)
}

/// The instructions of the program for ARM64.
fn arm64(pb: ProgramBuilder, body: impl FnOnce(&mut Fb) -> Expr) -> Vec<u32> {
    neon(&program(pb, body), Vectors::Auto).as_chunks::<4>().0.iter().map(|w| u32::from_le_bytes(*w)).collect()
}

/// Where `code` has `bytes`.
fn places(code: &[u8], bytes: &[u8]) -> Vec<usize> {
    (0..code.len()).filter(|k| code[*k..].starts_with(bytes)).collect()
}

/// Where `code` has a number that stands in the program for this purpose.
fn number(code: &[u8], n: i32) -> Vec<usize> {
    places(code, &n.to_le_bytes())
}

const VZEROUPPER: [u8; 3] = [0xC5, 0xF8, 0x77];

/// `a64twins::run`: of two sides that do the same with other values one is left.
#[test]
fn like_sides_become_one() {
    const K: i32 = 0x1234_5677;
    let mut pb = ProgramBuilder::new();
    let turn = pb.declare("turn", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(turn, |fb, p| {
        let (i, sum) = (p[0].clone(), p[1].clone());
        let at = |x: &Expr| add(int(WORDS), mul(prim(PrimOp::And, vec![x.clone(), int(7)]), int(8)));
        let turns = fb.let_(Ty::I64, load64(at(&sum)), |fb, x| {
            fb.let_(Ty::I64, load64(at(&i)), |fb, y| {
                let side = |fb: &mut Fb, one: &Expr, other: &Expr| {
                    let value = prim(PrimOp::Xor, vec![one.clone(), int(i64::from(K))]);
                    fb.seq(store64(at(other), value), call(turn, vec![add(i.clone(), int(1)), add(sum.clone(), one.clone())]))
                };
                let (t, f) = (side(fb, &x, &y), side(fb, &y, &x));
                if_(lt(x, y), t, f, Ty::I64)
            })
        });
        if_(lt(i.clone(), int(100)), turns, sum.clone(), Ty::I64)
    });
    let code = code(pb, Vectors::Off, |_| call(turn, vec![int(0), word(1)]));
    assert_eq!(number(&code, K).len(), 1);
}

/// 90 turns that mostly end early, in one of three tests. A turn ends with a comparison with `end`, after `more` steps, and
/// `body` stands in the work behind the tests.
fn early(end: i32, body: i32, more: usize) -> Vec<u8> {
    let mut pb = ProgramBuilder::new();
    let turn = pb.declare("turn", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(turn, |fb, p| {
        let (i, sum) = (p[0].clone(), p[1].clone());
        let next = |sum: Expr| call(turn, vec![add(i.clone(), int(1)), sum]);
        // What all turns begin with, and so end with once the loop is turned.
        let mut limit = i.clone();
        for k in 0..more {
            limit = prim(PrimOp::Xor, vec![mul(limit, int(3 + 2 * k as i64)), word(k as i64)]);
        }
        let at = add(int(WORDS), mul(prim(PrimOp::And, vec![sum.clone(), int(7)]), int(8)));
        let work =
            fb.seq(store64(at.clone(), prim(PrimOp::Xor, vec![sum.clone(), int(i64::from(body))])), next(add(sum.clone(), load64(at))));
        let mut tests = work;
        for k in 0..3 {
            let test = lt(prim(PrimOp::And, vec![mul(sum.clone(), int(5 + 2 * k)), int(255)]), word(8 + k));
            tests = if_(test, next(add(mul(sum.clone(), int(7)), int(k))), tests, Ty::I64);
        }
        if_(lt(limit, int(i64::from(end))), tests, sum, Ty::I64)
    });
    code(pb, Vectors::Off, |_| call(turn, vec![int(i64::from(end) - 90), word(1)]))
}

/// `place::turn_loops`: the end, which is too long for a copy to each way, stands in front of the work.
#[test]
fn a_loop_with_early_ends_begins_with_its_end() {
    const END: i32 = 0x0123_4567;
    const BODY: i32 = 0x0765_4321;
    let code = early(END, BODY, 4);
    let (ends, work) = (number(&code, END), number(&code, BODY));
    assert!(ends.len() <= 2 && work.len() == 1, "{ends:?} {work:?}");
    assert!(*ends.last().unwrap() < work[0], "{ends:?} {work:?}");
}

/// `tails::run`: a short end is there once for each way into it.
#[test]
fn a_short_end_is_copied_to_each_way() {
    const END: i32 = 0x0123_4567;
    let code = early(END, 0x0765_4321, 0);
    // One in front of the loop, and one is there anyway.
    assert!(number(&code, END).len() > 2, "{:?}", number(&code, END));
}

/// Four quotients of 32 bytes in memory.
fn fours(fb: &mut Fb, then: Expr) -> Expr {
    (0..4).rev().fold(then, |then, k| {
        let value = prim(PrimOp::FDiv, vec![real(k), prim(PrimOp::FSqrt, vec![real(4 + k)])]);
        fb.seq(prim(PrimOp::FStore, vec![int(WORDS + 64 + 8 * k), value]), then)
    })
}

/// Whether there is arithmetic on 32 bytes: `vsqrtpd ymm`.
fn has_fours(code: &[u8]) -> bool {
    [0xFDu8, 0x7D].iter().any(|p| !places(code, &[0xC5, *p, 0x51]).is_empty())
}

/// `Upper::used`: the function ends where the 32 bytes were in use, and clears them before.
#[test]
fn upper_halves_are_cleared_before_the_end() {
    let code = code(ProgramBuilder::new(), Vectors::Avx2, |fb| {
        let last = word(9);
        fours(fb, last)
    });
    assert!(has_fours(&code));
    assert_eq!(places(&code, &VZEROUPPER).len(), 1);
}

/// `Upper::clears`: behind the last use comes a loop with a call, and in front of the loop they are cleared.
#[test]
fn upper_halves_are_cleared_in_front_of_a_loop() {
    let mut pb = ProgramBuilder::new();
    let turn = pb.declare("turn", &[Ty::I64], Ty::I64);
    pb.define(turn, |fb, p| {
        let next = fb.seq(print(word(1)), call(turn, vec![add(p[0].clone(), int(1))]));
        if_(lt(p[0].clone(), word(2)), next, p[0].clone(), Ty::I64)
    });
    let code = code(pb, Vectors::Avx2, |fb| fours(fb, call(turn, vec![int(0)])));
    assert!(has_fours(&code));
    assert!(!places(&code, &VZEROUPPER).is_empty());
}

/// Behind the clearing no copy between registers is of 32 bytes: that would count as writing the upper halves again.
#[test]
fn arguments_are_copied_without_upper_halves() {
    let mut pb = ProgramBuilder::new();
    let show = pb.declare("show", &[Ty::F64, Ty::F64, Ty::I64], Ty::I64);
    pb.define(show, |fb, p| {
        let again = call(show, vec![p[1].clone(), p[0].clone(), sub(p[2].clone(), int(1))]);
        let again = add(again.clone(), prim(PrimOp::And, vec![again, int(1)]));
        let print = fb.seq(print(bits(p[0].clone())), again);
        if_(lt(int(0), p[2].clone()), print, int(1), Ty::I64)
    });
    let code = code(pb, Vectors::Avx2, |fb| {
        // One number for both parameters: it is in one register and has to get into two.
        let y = prim(PrimOp::FMul, vec![real(10), real(11)]);
        let shown = fb.let_(Ty::F64, y, |_, y| add(call(show, vec![y.clone(), y, word(1)]), word(2)));
        fours(fb, shown)
    });
    assert!(has_fours(&code));
    // From the clearing in front of the call to the one in front of the end.
    let cleared = places(&code, &VZEROUPPER);
    assert_eq!(cleared.len(), 2);
    let behind = &code[cleared[0]..cleared[1]];
    // vmovaps between registers, with a prefix of two or three bytes that says how many bytes it copies.
    let copies = |last_of_prefix: u8| {
        let copy = |w: &[u8]| match w {
            [0xC5, last, 0x28, rm, _] | [0xC4, _, last, 0x28, rm] => last & 0x7F == last_of_prefix && *rm >= 0xC0,
            _ => false,
        };
        behind.windows(5).filter(|w| copy(w)).count()
    };
    assert_eq!((copies(0x78) > 0, copies(0x7C)), (true, 0));
}

/// How many of the instructions are `op` with any registers.
fn vector_ops(code: &[u32], op: u32) -> usize {
    code.iter().filter(|w| **w & 0xFFE0_FC00 == op).count()
}

/// A loop over 100 places for ARM64: `body` gets the number of the place and the sum, and gives the next sum.
fn places_for_arm64(body: impl FnOnce(&mut Fb, Expr, Expr) -> Expr) -> Vec<u32> {
    let mut pb = ProgramBuilder::new();
    let turn = pb.declare("turn", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    pb.define(turn, |fb, p| {
        let (i, n, sum) = (p[0].clone(), p[1].clone(), p[2].clone());
        let next = body(fb, i.clone(), sum.clone());
        if_(lt(i.clone(), n.clone()), call(turn, vec![add(i, int(1)), n, next]), sum, Ty::I64)
    });
    arm64(pb, |_| call(turn, vec![int(0), mul(word(2), int(20)), int(0)]))
}

fn byte(i: Expr) -> Expr {
    prim(PrimOp::Load8, vec![add(int(WORDS), i)])
}

/// `lower::Near`: what is counted collects in lanes of a byte, and goes into wider ones after many rounds.
#[test]
fn counts_collect_in_bytes_on_arm64() {
    let code = places_for_arm64(|_, i, sum| if_(lt(byte(i), int(5)), add(sum.clone(), int(1)), sum, Ty::I64));
    // `sub v.16b, v.16b, v.16b`, as a lane where the condition holds is -1.
    assert!(vector_ops(&code, 0x6E20_8400) > 0);
}

/// `arm::join`: a product and what it is added to are one instruction.
#[test]
fn products_are_added_in_one_instruction_on_arm64() {
    let place = |base: i64, i: Expr| add(int(base), mul(i, int(4)));
    let code = places_for_arm64(|fb, i, sum| {
        let old = prim(PrimOp::Load32, vec![place(3 * WORDS, i.clone())]);
        let product = mul(prim(PrimOp::Load32, vec![place(WORDS, i.clone())]), prim(PrimOp::Load32, vec![place(2 * WORDS, i.clone())]));
        let new = prim(PrimOp::And, vec![add(old, product), int(0xFFFF_FFFF)]);
        fb.seq(prim(PrimOp::Store32, vec![place(3 * WORDS, i), new]), sum)
    });
    // `mla v.4s, v.4s, v.4s` and `mul v.4s, v.4s, v.4s`.
    assert_eq!((vector_ops(&code, 0x4EA0_9400) > 0, vector_ops(&code, 0x4EA0_9C00)), (true, 0));
}

/// `arm::join`: half of 16 is added by the shift itself.
#[test]
fn shifts_round_in_one_instruction_on_arm64() {
    let code = places_for_arm64(|fb, i, sum| {
        let value = add(add(mul(byte(i.clone()), int(3)), byte(add(i.clone(), int(9)))), int(8));
        let write = prim(PrimOp::Store8, vec![add(int(3 * WORDS), i), prim(PrimOp::ShrU, vec![value, int(4)])]);
        fb.seq(write, sum)
    });
    // `rshrn v.8b, v.8h, 4` and `shrn v.8b, v.8h, 4`.
    let count = |op: u32| code.iter().filter(|w| **w & 0xFFFF_FC00 == op).count();
    assert_eq!((count(0x0F0C_8C00) > 0, count(0x0F0C_8400)), (true, 0));
}

/// `split::allocate`: there are more numbers than registers, but no loop needs all of them. So what the second loop needs is
/// on the stack during the first one, and in registers after it.
#[test]
fn values_leave_their_registers_between_loops_on_arm64() {
    const FIRST: usize = 20;
    const SECOND: usize = 10;
    let mut pb = ProgramBuilder::new();
    let two = pb.declare("two", &[Ty::I64; 2 + SECOND], Ty::I64);
    let one = pb.declare("one", &[Ty::I64; 2 + FIRST + SECOND], Ty::I64);
    // Uses each number so many times.
    let mix = |sum: &Expr, numbers: &[Expr], times: usize| {
        let ops = [PrimOp::Add, PrimOp::Xor, PrimOp::Sub, PrimOp::Xor].into_iter().cycle();
        let all = numbers.iter().cycle().take(times * numbers.len());
        all.zip(ops).fold(sum.clone(), |sum, (x, op)| prim(op, vec![sum, x.clone()]))
    };
    let turns = |this: FuncId, p: &[Expr], used: usize, times: usize, then: Expr| {
        let next = [add(p[0].clone(), int(1)), mix(&p[1], &p[2..2 + used], times)].into_iter().chain(p[2..].iter().cloned());
        if_(lt(p[0].clone(), int(100)), call(this, next.collect()), then, Ty::I64)
    };
    pb.define(two, |_, p| turns(two, p, SECOND, 1, p[1].clone()));
    pb.define(one, |_, p| {
        let rest = [int(0), p[1].clone()].into_iter().chain(p[2 + FIRST..].iter().cloned());
        turns(one, p, FIRST, 3, call(two, rest.collect()))
    });
    let code = arm64(pb, |_| {
        let numbers = (0..(FIRST + SECOND) as i64).map(|k| mul(word(k % 16), int(2 * k + 1)));
        call(one, [int(0), int(1)].into_iter().chain(numbers).collect())
    });
    // Conditional branches back, and in what they jump over `ldr` and `ldp` from the stack.
    let loops = code.iter().enumerate().filter_map(|(at, w)| {
        let back = (*w as i32) << 8 >> 13;
        (w & 0xFF00_0010 == 0x5400_0000 && back < 0).then(|| &code[at.checked_add_signed(back as isize).expect("a target")..at])
    });
    let mixes: Vec<&[u32]> = loops.filter(|l| l.iter().filter(|w| **w & 0xFFE0_FC00 == 0xCA00_0000).count() >= SECOND / 3).collect();
    let loads = |l: &&[u32]| l.iter().filter(|w| **w & 0xFFC0_03E0 == 0xF940_03E0 || **w & 0xFFC0_03E0 == 0xA940_03E0).count();
    assert_eq!(mixes.iter().map(loads).collect::<Vec<_>>(), [0, 0]);
}
