//! Code with the right operands and the right kinds of steps, which computes something else. The bytes for x86-64 come from the
//! assembler of the GNU binutils, those for ARM64 from its manual.

use super::*;
use crate::meaning::{Asks, Lane, LaneOp, Meaning, Real, RealOne, Whole};

const LESS: Asks = Asks::Real { is: Is::Less, not: false };
const SAME: Asks = Asks::Real { is: Is::Same, not: false };
const OTHER: &str = "and the graph says";
const UNKNOWN: &str = "this check does not know what";
const FLAGS: &str = "it goes by flags, and nothing has set them";
const FROM_X86: [u8; 3] = [RDI, RSI, RAX];
const FROM_ARM: [u8; 3] = [0, 1, 0];

/// An instruction with this meaning. `at`: the registers of its operands, and the one of the result, of so many `words`.
fn means(arch: Arch, meaning: Meaning, at: &[u8], words: u8, text: &str) -> Result<Report, Fault> {
    let count = at.len() as Value - 1;
    let args: Vec<Value> = (0..count).collect();
    let back = if arch == Arch::Arm64 { "c0 03 5f d6" } else { "c3" };
    let c = code(ORIGIN, &[(text, true), (back, true)]);
    let i = Inst { meaning, ..inst(Does::Compute, &args, &[count]) };
    let source = Function {
        name: "means".into(),
        words: (0..=count).map(|v| if v < count || matches!(meaning, Meaning::Lanes { .. }) { words } else { 1 }).collect(),
        params: args,
        blocks: vec![block(vec![i], End::Ret(vec![Arg::Value(count)]))],
    };
    let (from, to) = (reg(&at[..count as usize]), reg(&at[count as usize..]));
    let f = simple(0, ORIGIN, &c, source, [from.clone(), to.clone()], vec![[from, to], [vec![], vec![]]]);
    check(&image(arch, &c.bytes, vec![f]))
}

fn x86(meaning: Meaning, text: &str) -> Result<Report, Fault> {
    means(Arch::X86_64, meaning, &FROM_X86, 1, text)
}

fn arm(meaning: Meaning, text: &str) -> Result<Report, Fault> {
    means(Arch::Arm64, meaning, &FROM_ARM, 1, text)
}

#[test]
fn operands_in_the_other_order_are_found() {
    // mov rax, rdi; sub rax, rsi, and with both exchanged
    x86(Meaning::Whole(Whole::Sub), "48 89 f8 48 29 f0").unwrap();
    fails(x86(Meaning::Whole(Whole::Sub), "48 89 f0 48 29 f8"), OTHER);
    // sub x0, x0, x1; sub x0, x1, x0; sdiv
    arm(Meaning::Whole(Whole::Sub), "00 00 01 cb").unwrap();
    fails(arm(Meaning::Whole(Whole::Sub), "20 00 00 cb"), OTHER);
    for rest in [false, true] {
        let divide = |zero, text: &str| arm(Meaning::Divide { rest, small: false, zero }, text);
        // sdiv x16, x0, x1; msub x0, x16, x1, x0
        let (right, wrong) = if rest { ("10 0c c1 9a 00 82 01 9b", "30 0c c0 9a 00 86 00 9b") } else { ("00 0c c1 9a", "20 0c c0 9a") };
        divide(false, right).unwrap();
        fails(divide(false, wrong), OTHER);
        // Nothing ends the program if the second one is 0.
        fails(divide(true, right), "the program has to end, and goes on");
    }
    // divsd xmm0, xmm1; movaps xmm2, xmm1; divsd xmm2, xmm0; movaps xmm0, xmm2
    let floats = |text: &str| means(Arch::X86_64, Meaning::Real(Real::Div), &[16, 17, 16], 1, text);
    floats("f2 0f 5e c1").unwrap();
    fails(floats("0f 28 d1 f2 0f 5e d0 0f 28 c2"), OTHER);
}

#[test]
fn another_comparison_of_floats_is_found() {
    let x86 = |asks, text: &str| means(Arch::X86_64, Meaning::Ask(asks), &[16, 17, RAX], 1, text);
    // ucomisd xmm1, xmm0; seta al; movzx eax, al
    x86(LESS, "66 0f 2e c8 0f 97 c0 0f b6 c0").unwrap();
    // ucomisd xmm0, xmm1: that is `>`, and with `setb` another answer for NaN only.
    fails(x86(LESS, "66 0f 2e c1 0f 97 c0 0f b6 c0"), OTHER);
    fails(x86(LESS, "66 0f 2e c1 0f 92 c0 0f b6 c0"), OTHER);
    let arm = |asks, text: &str| means(Arch::Arm64, Meaning::Ask(asks), &[32, 33, 0], 1, text);
    // fcmp d0, d1; cset x0, mi; and `lt`, which holds for NaN; fcmp d1, d0
    arm(LESS, "00 20 61 1e e0 57 9f 9a").unwrap();
    fails(arm(LESS, "00 20 61 1e e0 a7 9f 9a"), OTHER);
    fails(arm(LESS, "20 20 60 1e e0 57 9f 9a"), OTHER);
}

#[test]
fn a_branch_by_another_comparison_of_floats_is_found() {
    let goes = |asks: Asks, jump: &str| {
        let bytes = hex(&format!("{jump} 48 89 f8 c3 48 89 f8 c3"));
        let [first, second] = [8, 4].map(|k| ORIGIN + bytes.len() as u64 - k);
        let edges = [1, 2].map(|to| Edge { to, args: vec![] });
        let end = End::Branch { args: vec![Arg::Value(0), Arg::Value(1)], edges, known: None, test: None, real: Some(asks) };
        let ret = || block(vec![], End::Ret(vec![Arg::Value(2)]));
        let source =
            Function { name: "goes".into(), words: vec![1; 3], params: vec![0, 1, 2], blocks: vec![block(vec![], end), ret(), ret()] };
        let point = |block, from, to, args| Point { block, first: 0, count: 1, from, to, args: List::from(args), results: List::default() };
        let points =
            vec![point(0, ORIGIN, first, reg(&[16, 17])), point(1, first + 3, first + 4, vec![]), point(2, second + 3, second + 4, vec![])];
        let blocks = vec![Some(ORIGIN), Some(first), Some(second)];
        let results = Some(reg(&[RAX]));
        let f = Compiled { number: 0, start: ORIGIN, params: reg(&[16, 17, RDI]), results, blocks, points, source };
        check(&image(Arch::X86_64, &bytes, vec![f]))
    };
    const TO: &str = "it goes to another block than the graph";
    // ucomisd xmm1, xmm0; jbe second. ucomisd xmm0, xmm1; jae second: NaN is less then.
    goes(LESS, "66 0f 2e c8 76 04").unwrap();
    fails(goes(LESS, "66 0f 2e c1 73 04"), TO);
    // ucomisd xmm0, xmm1; jne second; jp second
    goes(SAME, "66 0f 2e c1 75 06 7a 04").unwrap();
    fails(goes(SAME, "66 0f 2e c1 75 06 90 90"), TO);
}

#[test]
fn another_shift_in_one_instruction_is_found() {
    let sum = |by, text: &str| arm(Meaning::Shifted { op: Whole::Add, not: false, shift: Whole::Shl, by }, text);
    // add x0, x0, x1, lsl #3; lsl #4; lsr #3
    sum(3, "00 0c 01 8b").unwrap();
    fails(sum(3, "00 10 01 8b"), OTHER);
    fails(sum(3, "00 0c 41 8b"), OTHER);
    // ubfx x0, x0, #4, #8; #5, #8; sbfx
    let field = |text: &str| means(Arch::Arm64, Meaning::Extract { signed: false, from: 4, width: 8 }, &[0, 0], 1, text);
    field("00 2c 44 d3").unwrap();
    fails(field("00 30 45 d3"), OTHER);
    fails(field("00 2c 44 93"), OTHER);
}

#[test]
fn lanes_in_another_order_are_found() {
    let x86 = |op, lane, at: &[u8], text: &str| means(Arch::X86_64, Meaning::Lanes { op, lane, wide: false }, at, 2, text);
    // packuswb xmm0, xmm1; movaps xmm2, xmm1; packuswb xmm2, xmm0; movaps xmm0, xmm2
    x86(LaneOp::Narrow, Lane::U8, &[16, 17, 16], "66 0f 67 c1").unwrap();
    fails(x86(LaneOp::Narrow, Lane::U8, &[16, 17, 16], "0f 28 d1 66 0f 67 d0 0f 28 c2"), OTHER);
    // punpcklwd xmm0, xmm0; psrad xmm0, 16; and punpckhwd
    let (low, high) = ("66 0f 61 c0 66 0f 72 e0 10", "66 0f 69 c0 66 0f 72 e0 10");
    for (op, right, wrong) in [(LaneOp::WidenLow, low, high), (LaneOp::WidenHigh, high, low)] {
        x86(op, Lane::I32, &[16, 16], right).unwrap();
        fails(x86(op, Lane::I32, &[16, 16], wrong), OTHER);
    }
}

#[test]
fn a_step_too_many_or_too_few_is_found() {
    // mov rax, rdi; add rax, rsi, once and twice; the same for add x0, x0, x1
    x86(Meaning::Whole(Whole::Add), "48 89 f8 48 01 f0").unwrap();
    fails(x86(Meaning::Whole(Whole::Add), "48 89 f8 48 01 f0 48 01 f0"), OTHER);
    fails(arm(Meaning::Whole(Whole::Add), "00 00 01 8b 00 00 01 8b"), OTHER);
    // movaps xmm2, xmm0; minsd xmm2, xmm1; minsd xmm1, xmm0; orps xmm2, xmm1; movaps xmm0, xmm2
    let min = |second: &str| {
        let text = format!("0f 28 d0 f2 0f 5d d1 {second} 0f 56 d1 0f 28 c2");
        means(Arch::X86_64, Meaning::Real(Real::Min), &[16, 17, 16], 1, &text)
    };
    min("f2 0f 5d c8").unwrap();
    fails(min("90 90 90 90"), OTHER);
}

/// `f64.to_i64` for x86-64, whose instruction gives the least number for all that do not fit.
#[test]
fn a_jump_that_is_missing_within_an_instruction_is_found() {
    let number = |jumps: [&str; 3]| {
        let [fits, nan, large] = jumps;
        // cvttsd2si rax, xmm0; cmp rax, 1; <jno done>; mov eax, 0; ucomisd xmm0, xmm0; <jp done>; xorps xmm1, xmm1;
        // ucomisd xmm0, xmm1; movabs rax, i64::MAX; <ja done>; movabs rax, i64::MIN; done:
        let text = format!(
            "f2 48 0f 2c c0 48 83 f8 01 {fits} b8 00 00 00 00 66 0f 2e c0 {nan} 0f 57 c9 66 0f 2e c1 \
             48 b8 ff ff ff ff ff ff ff 7f {large} 48 b8 00 00 00 00 00 00 00 80"
        );
        means(Arch::X86_64, Meaning::ToInt, &[16, RAX], 1, &text)
    };
    let right = ["71 28", "7a 1d", "77 0a"];
    number(right).unwrap();
    for k in 0..3 {
        let mut jumps = right;
        jumps[k] = "90 90";
        fails(number(jumps), OTHER);
    }
    // The jump that all numbers take: what does not fit is the least number.
    fails(number(["eb 28", "7a 1d", "77 0a"]), OTHER);
    fails(means(Arch::X86_64, Meaning::ToInt, &[16, RAX], 1, "f2 48 0f 2c c0"), OTHER);
    // fcvtzs x0, d0 has the right result for all of them. frintn is not frintz.
    means(Arch::Arm64, Meaning::ToInt, &[32, 0], 1, "00 00 78 9e").unwrap();
    let nearest = |text: &str| means(Arch::Arm64, Meaning::RealOne(RealOne::Nearest), &[32, 32], 1, text);
    nearest("00 40 64 1e").unwrap();
    fails(nearest("00 c0 65 1e"), OTHER);
}

/// `a < b ? a : b` is one instruction, whose operands have an order: it has the second one if they are not comparable.
#[test]
fn the_smaller_one_of_two_floats_is_the_right_one() {
    let pick = |more, text: &str| means(Arch::X86_64, Meaning::Pick { more }, &[16, 17, 16], 1, text);
    // minsd xmm0, xmm1; maxsd xmm0, xmm1; movaps xmm2, xmm1; minsd xmm2, xmm0; movaps xmm0, xmm2
    pick(false, "f2 0f 5d c1").unwrap();
    pick(true, "f2 0f 5f c1").unwrap();
    fails(pick(true, "f2 0f 5d c1"), OTHER);
    fails(pick(false, "0f 28 d1 f2 0f 5d d0 0f 28 c2"), OTHER);
}

/// What the model of the processor does not know it says, and takes no answer for it.
#[test]
fn what_the_trial_does_not_know_is_no_answer() {
    // vroundsd xmm0, xmm0, xmm0, 9 is down. With 13 it rounds as the processor is set, whatever the lowest bits say.
    let down = |text: &str| means(Arch::X86_64, Meaning::RealOne(RealOne::Down), &[16, 16], 1, text);
    down("c4 e3 79 0b c0 09").unwrap();
    fails(down("c4 e3 79 0b c0 0a"), OTHER);
    fails(down("c4 e3 79 0b c0 0d"), UNKNOWN);
    // vcmpeqpd xmm0, xmm0, xmm1, and the comparison 8, which holds for NaN, too.
    let same = |text: &str| means(Arch::X86_64, Meaning::Lanes { op: LaneOp::Same, lane: Lane::F64, wide: false }, &[16, 17, 16], 2, text);
    same("c5 f9 c2 c1 00").unwrap();
    fails(same("c5 f9 c2 c1 08"), UNKNOWN);

    // mov ecx, 5; mov rax, rdi; imul rax, rsi; and then something that goes by the flags: seto, setc, sete, sets, setp, setl, setbe cl
    let product = |more: &str| x86(Meaning::Whole(Whole::Mul), &format!("b9 05 00 00 00 48 89 f8 48 0f af c6 {more}"));
    for known in ["0f 90 c1", "0f 92 c1"] {
        product(known).unwrap();
    }
    for open in ["0f 94 c1", "0f 98 c1", "0f 9a c1", "0f 9c c1", "0f 96 c1"] {
        fails(product(open), FLAGS);
    }
    // shl rcx, 3; sete, and setc and seto, which are of the bits that went out; the same after `test` and `rol`, which leaves the others.
    for before in ["48 c1 e1 03", "48 85 c9 48 c1 c1 03"] {
        product(&format!("{before} 0f 94 c1")).unwrap();
        fails(product(&format!("{before} 0f 92 c1")), FLAGS);
        fails(product(&format!("{before} 0f 90 c1")), FLAGS);
    }
    // After an `inc` the carry is what it was: of the product known, of the shift not.
    product("48 ff c1 0f 92 c1").unwrap();
    fails(product("48 c1 e1 03 48 ff c1 0f 92 c1"), FLAGS);

    // orr sp, x0, #1 writes the stack pointer, and `ands xzr, x0, #1` nothing but flags.
    let sum = |more: &str| arm(Meaning::Whole(Whole::Add), &format!("00 00 01 8b {more}"));
    sum("1f 00 40 f2").unwrap();
    assert!(sum("1f 00 40 b2").is_err());
}

/// A division whose result nothing reads. In a build that tests for zero that is all its code does.
#[test]
fn a_division_by_zero_ends_the_program_also_without_a_result() {
    let divide = |zero, text: &str| {
        // What ends the program is a trap behind the return.
        let c = code(ORIGIN, &[(text, true), ("c0 03 5f d6", true), ("00 00 20 d4", false)]);
        let i = Inst { meaning: Meaning::Divide { rest: false, small: false, zero }, ..inst(Does::Compute, &[0, 1], &[2]) };
        let end = End::Ret(vec![Arg::Value(1)]);
        let source = Function { name: "dead".into(), words: vec![1; 3], params: vec![0, 1], blocks: vec![block(vec![i], end)] };
        let places = vec![[reg(&[0, 1]), vec![Place::Nowhere]], [reg(&[1]), vec![]]];
        let f = simple(0, ORIGIN, &c, source, [reg(&[0, 1]), reg(&[1])], places);
        let mut image = image(Arch::Arm64, &c.bytes, vec![f]);
        image.ends = vec![ORIGIN + 8];
        check(&image)
    };
    // cbz x1, end; cbnz x1, end; nop
    divide(true, "41 00 00 b4").unwrap();
    fails(divide(true, "41 00 00 b5"), "the program ends");
    fails(divide(true, "1f 20 03 d5"), "the program has to end, and goes on");
    divide(false, "1f 20 03 d5").unwrap();
}

/// The conversions and the test that divisions of integers in lanes need.
#[test]
fn whole_numbers_of_lanes_are_those_of_the_floats() {
    // A float from 4 up to 8, whose fraction is made of the operand: mov rax, rdi; shl rax, 12; or rax, 0x401; ror rax, 12;
    // movq xmm0, rax; cvttpd2dq xmm0, xmm0; movd eax, xmm0; sub eax, 4
    let two = |from: u8, text: &str| means(Arch::X86_64, Meaning::Extract { signed: false, from, width: 2 }, &[RDI, RAX], 1, text);
    let long = |to: &str| format!("48 89 f8 48 c1 e0 0c 48 0d 01 04 00 00 48 c1 c8 0c 66 48 0f 6e c0 {to} 66 0f 7e c0 83 e8 04");
    two(50, &long("66 0f e6 c0")).unwrap();
    // The other two instructions with this code: cvtpd2dq, which rounds and which nobody here makes, and cvtdq2pd
    fails(two(50, &long("f2 0f e6 c0")), "no instruction the validator knows");
    fails(two(50, &long("f3 0f e6 c0")), OTHER);
    // The same with 32 bits: cvttps2dq
    let short = |to: &str| format!("89 f8 c1 e0 09 0d 81 00 00 00 c1 c8 09 66 0f 6e c0 {to} 66 0f 7e c0 83 e8 04");
    two(21, &short("f3 0f 5b c0")).unwrap();
    fails(two(21, &short("66 0f 5b c0")), "no instruction the validator knows");
    fails(two(21, &short("0f 5b c0")), OTHER);
    // vmovq xmm0, rdi; vmovq xmm1, rsi; vpxor xmm0, xmm0, xmm1; vptest xmm0, xmm0; sete al; movzx eax, al
    let equal = Meaning::Ask(Asks::Whole(Test { and: false, is: Is::Same, made: false }));
    let test = |jump: &str| x86(equal, &format!("c4 e1 f9 6e c7 c4 e1 f9 6e ce c5 f9 ef c1 c4 e2 79 17 c0 0f {jump} c0 0f b6 c0"));
    test("94").unwrap();
    fails(test("95"), OTHER);
    // vmovq xmm0, rdi; vmovq xmm1, rsi; vpsllvq xmm0, xmm0, xmm1; vmovq rax, xmm0: a shift by 64 or more gives 0, so the number
    // is taken modulo 64 first: and esi, 63
    let by = |op: &str| x86(Meaning::Whole(Whole::Shl), &format!("83 e6 3f c4 e1 f9 6e c7 c4 e1 f9 6e ce {op} c4 e1 f9 7e c0"));
    by("c4 e2 f9 47 c1").unwrap();
    fails(by("c4 e2 79 47 c1"), OTHER);
    fails(by("c4 e2 f9 45 c1"), OTHER);
    // fcvtzs v0.2d, v0.2d; umov x0, v0.d[0]
    let whole = |text: &str| means(Arch::Arm64, Meaning::ToInt, &[32, 0], 1, text);
    whole("00 b8 e1 4e 00 3c 08 4e").unwrap();
    // fcvtzs v0.4s
    fails(whole("00 b8 a1 4e 00 3c 08 4e"), OTHER);
}

#[test]
fn two_short_floats_are_put_next_to_each_other() {
    // movd xmm0, edi; movd xmm1, esi; unpcklps xmm0, xmm1; movq rax, xmm0
    let zip = |text: &str| x86(Meaning::Zip, &format!("66 0f 6e c7 66 0f 6e ce {text}"));
    zip("0f 14 c1 66 48 0f 7e c0").unwrap();
    // The other way round, two of 64 bits, and the first one alone.
    fails(zip("0f 14 c8 66 48 0f 7e c8"), OTHER);
    fails(zip("66 0f 14 c1 66 48 0f 7e c0"), "the code does not use operand 1");
    fails(zip("66 48 0f 7e c0"), "the code does not use operand 1");
    // zip1 v0.2s, v0.2s, v1.2s; umov x0, v0.d[0]
    let zip = |text: &str| means(Arch::Arm64, Meaning::Zip, &[32, 33, 0], 1, &format!("{text} 00 3c 08 4e"));
    zip("00 38 81 0e").unwrap();
    // With its operands exchanged, and zip2, which takes the upper ones.
    fails(zip("20 38 80 0e"), OTHER);
    fails(zip("00 78 81 0e"), OTHER);
}
