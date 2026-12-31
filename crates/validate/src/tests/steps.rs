//! The steps that the graph names are among those of the code, the words of a result are where they belong, bytes that no
//! processor knows are refused, and the code for some processors only runs on those.

use super::*;
use crate::work::{ADD, CLZ, CONST, DOUBLE, FADD, FMUL, FNEG, FROM_INT, MUL, OPERAND, REVERSE, SET, SINGLE, SUB, W32, W64};

const MISSING: &str = "the step that the instruction is for is not among those of its code";
const NOP: &str = "1f 20 03 d5";

/// One instruction of the graph with the operands `args`, from the registers `at` to that at the end, with these steps.
fn does(arch: Arch, steps: &'static [work::Works], args: &[Value], at: [u8; 3], text: &str) -> Result<Report, Fault> {
    let back = if arch == Arch::Arm64 { "c0 03 5f d6" } else { "c3" };
    let c = code(ORIGIN, &[(text, true), (back, true)]);
    let i = Inst { steps, ..inst(Does::Compute, args, &[2]) };
    let source = Function {
        name: "does".into(),
        words: vec![1; 3],
        params: vec![0, 1],
        blocks: vec![block(vec![i], End::Ret(vec![Arg::Value(2)]))],
    };
    let from = args.iter().map(|v| Place::Reg(at[*v as usize])).collect();
    let f = simple(0, ORIGIN, &c, source, [reg(&at[..2]), reg(&at[2..])], vec![[from, reg(&at[2..])], [vec![], vec![]]]);
    check(&image(arch, &c.bytes, vec![f]))
}

/// The last step of a result is missing, and what is there instead has all operands.
#[test]
fn a_last_step_that_is_missing_is_found() {
    let zeros = |text: &str| does(Arch::Arm64, &[REVERSE | W64, CLZ | W64], &[0], [0, 1, 0], text);
    let (rbit, clz) = ("00 00 c0 da", "00 10 c0 da");
    zeros(&format!("{rbit} {clz}")).unwrap();
    fails(zeros(&format!("{rbit} {NOP}")), MISSING);
    fails(zeros(&format!("{NOP} {clz}")), MISSING);
    // mov rax, rdi; imul rax, rdi
    let square = |text: &str| does(Arch::X86_64, &[MUL | W64], &[0, 0], [RDI, RSI, RAX], text);
    square("48 89 f8 48 0f af c7").unwrap();
    fails(square("48 89 f8 90 90 90 90"), MISSING);
    // The same for floats, where the operand is in the register of the result: `mulsd xmm0, xmm0`, and `fneg d0, d0`.
    let square = |text: &str| does(Arch::X86_64, &[FMUL | W64], &[0, 0], [16, 17, 16], text);
    square("f2 0f 59 c0").unwrap();
    fails(square("90 90 90 90"), "it does not write its result");
    // movaps xmm0, xmm0
    fails(square("0f 28 c0"), MISSING);
    let negative = |text: &str| does(Arch::Arm64, &[FNEG | W64], &[0], [32, 33, 32], text);
    negative("00 40 61 1e").unwrap();
    // fmov d0, d0
    fails(negative("00 40 60 1e"), MISSING);
}

#[test]
fn another_step_in_its_place_is_found() {
    let sum = |steps, text: &str| does(Arch::Arm64, steps, &[0, 1], [0, 1, 0], text);
    let (add, sub) = ("00 00 01 8b", "00 00 01 cb");
    sum(&[ADD | W64], add).unwrap();
    sum(&[SUB | W64], sub).unwrap();
    fails(sum(&[ADD | W64], sub), MISSING);
    fails(sum(&[SUB | W64], add), MISSING);
    let product = |text: &str| does(Arch::Arm64, &[FMUL | W64], &[0, 1], [32, 33, 32], text);
    product("00 08 61 1e").unwrap();
    fails(product("00 28 61 1e"), MISSING);
    assert!(work::is(FADD | W64, FADD | W64) && !work::is(FADD | W64, FMUL | W64));
    // `imul eax, edi` and `mulss xmm0, xmm0` have half of the bits.
    fails(does(Arch::X86_64, &[MUL | W64], &[0, 0], [RDI, RSI, RAX], "48 89 f8 0f af c7"), MISSING);
    fails(does(Arch::X86_64, &[FMUL | W64], &[0, 0], [16, 17, 16], "f3 0f 59 c0 f3 0f 5a c0"), MISSING);
    // cvtsd2ss and cvtss2sd
    let narrow = |text: &str| does(Arch::X86_64, &[SINGLE, DOUBLE], &[0], [16, 17, 16], text);
    narrow("f2 0f 5a c0 f3 0f 5a c0").unwrap();
    fails(narrow("f2 0f 5a c0 90 90 90 90"), "not a whole word yet");
}

/// A step has to be there on every way, unless the graph lets a way do without.
#[test]
fn a_step_is_there_on_every_way() {
    // mov rax, rdi; test rsi, rsi; je behind; imul rax, rdi
    let one = |steps| does(Arch::X86_64, steps, &[0, 1], [RDI, RSI, RAX], "48 89 f8 48 85 f6 74 04 48 0f af c7");
    one(&[MUL | OPERAND | W64]).unwrap();
    fails(one(&[MUL | W64]), MISSING);
    // Behind the meeting a step counts for both: add rax, rdi
    let behind = |steps| does(Arch::X86_64, steps, &[0, 1], [RDI, RSI, RAX], "48 89 f8 48 85 f6 74 04 48 0f af c7 48 01 f8");
    behind(&[ADD | W64]).unwrap();
    behind(&[MUL | OPERAND | W64, ADD | W64]).unwrap();
    fails(behind(&[MUL | W64, ADD | W64]), MISSING);
}

/// `setl al; movzx eax, al`: two bytes of the register have one that nobody has written.
#[test]
fn a_byte_is_made_a_word_by_itself() {
    let less = |last: &str| does(Arch::X86_64, &[SET | CONST], &[0, 1], [RDI, RSI, RAX], &format!("48 39 f7 0f 9c c0 {last}"));
    less("0f b6 c0").unwrap();
    fails(less("0f b7 c0"), "not a whole word yet");
    fails(less("90 90 90"), "not a whole word yet");
    // mov rax, rax
    fails(less("48 89 c0"), "not a whole word yet");
}

#[test]
fn a_sum_that_may_stop_is_that_sum() {
    // adds x0, x0, x1; b.vs, which goes to 0x100 bytes behind the start; and the same with subs.
    let one = |steps, text: &str| {
        let c = code(ORIGIN, &[(text, true), ("c0 03 5f d6", true)]);
        // mov x0, 0x1234; b <the end>
        let mut bytes = c.bytes.clone();
        bytes.extend(hex("80 46 82 d2"));
        bytes.extend((0x1400_0000 + (0x100 - bytes.len() as u32) / 4).to_le_bytes());
        let i = Inst { stops: Some(Stop { text: 0x1234, differs: false, steps }), steps, ..inst(Does::Effect, &[0, 1], &[2]) };
        let end = End::Ret(vec![Arg::Value(2)]);
        let source = Function { name: "sum".into(), words: vec![1; 3], params: vec![0, 1], blocks: vec![block(vec![i], end)] };
        let f = simple(0, ORIGIN, &c, source, [reg(&[0, 1]), reg(&[0])], vec![[reg(&[0, 1]), reg(&[0])], [vec![], vec![]]]);
        let mut image = image(Arch::Arm64, &bytes, vec![f]);
        image.overflow = Some((ORIGIN + 0x100, 0));
        check(&image)
    };
    let adds = "00 00 01 ab 46 00 00 54";
    one(&[ADD | W64], adds).unwrap();
    fails(one(&[SUB | W64], adds), MISSING);
    assert!(!work::is(ADD | W32, ADD | W64) && work::is(FROM_INT, FROM_INT | W64));
}

/// Two values of two words each in the first two registers for floats, and one in the first.
fn ordered(arch: Arch, words: &'static [(u8, u8)], text: &str) -> Result<Report, Fault> {
    let (back, first) = if arch == Arch::Arm64 { ("c0 03 5f d6", 32) } else { ("c3", 16) };
    let c = code(ORIGIN, &[(text, true), (back, true)]);
    let i = Inst { words, ..inst(Does::Compute, &[0, 1], &[2]) };
    let end = End::Ret(vec![Arg::Value(2)]);
    let source = Function { name: "order".into(), words: vec![2; 3], params: vec![0, 1], blocks: vec![block(vec![i], end)] };
    let at = [reg(&[first, first + 1]), reg(&[first])];
    let f = simple(0, ORIGIN, &c, source, at.clone(), vec![at, [vec![], vec![]]]);
    check(&image(arch, &c.bytes, vec![f]))
}

#[test]
fn words_go_where_the_graph_has_them() {
    const LOW: &[(u8, u8)] = &[(0, 0), (1, 0)];
    const HIGH: &[(u8, u8)] = &[(0, 1), (1, 1)];
    const ACROSS: &[(u8, u8)] = &[(0, 1), (1, 0)];
    const STRAIGHT: &[(u8, u8)] = &[(0, 0), (1, 1)];
    // unpcklpd, unpckhpd and shufpd; uzp1, uzp2 and ext
    let x86 = [("66 0f 14 c1", LOW), ("66 0f 15 c1", HIGH), ("66 0f c6 c1 01", ACROSS), ("66 0f c6 c1 02", STRAIGHT)];
    let arm = [("00 18 c1 4e", LOW), ("00 58 c1 4e", HIGH), ("00 40 01 6e", ACROSS)];
    for (arch, all) in [(Arch::X86_64, &x86[..]), (Arch::Arm64, &arm)] {
        for (text, is) in all {
            for (_, wanted) in all {
                match is == wanted {
                    true => assert!(ordered(arch, wanted, text).is_ok(), "{text}"),
                    false => fails(ordered(arch, wanted, text), "of the result is not word"),
                }
            }
        }
    }
}

/// What has a number in a field that means nothing, or a prefix, is an illegal instruction on every processor, or does
/// something else than without it.
#[test]
fn what_no_processor_has_is_refused() {
    let takes = |text: &str| {
        let mut bytes = hex(text);
        bytes.resize(16, 0);
        crate::x86::decode(&bytes, ORIGIN, false, &mut crate::machine::Step::default()).is_ok()
    };
    // The field behind the opcode, with a register and with memory: all numbers of it that mean something.
    let groups: &[(&str, &[u8], &[u8])] = &[
        ("c6", &[0], &[0]),
        ("c7", &[0], &[0]),
        ("48 c7", &[0], &[0]),
        ("8f", &[0], &[0]),
        ("48 81", &[0, 1, 2, 3, 4, 5, 6, 7], &[0, 1, 2, 3, 4, 5, 6, 7]),
        // Two of the shifts take the carry with them, which nothing here follows.
        ("48 c1", &[0, 1, 4, 5, 7], &[0, 1, 4, 5, 7]),
        ("48 d3", &[0, 1, 4, 5, 7], &[0, 1, 4, 5, 7]),
        ("48 f7", &[0, 2, 3, 4, 5, 6, 7], &[0, 2, 3, 4, 5, 6, 7]),
        ("f6", &[0, 2, 3], &[0, 2, 3]),
        ("fe", &[0, 1], &[0, 1]),
        ("ff", &[0, 1, 2, 4, 6], &[0, 1, 2, 6]),
        ("0f 1f", &[0], &[0]),
        ("0f 94", &[0], &[0]),
        ("0f ba", &[], &[]),
        ("0f 18", &[], &[]),
        ("0f c7", &[], &[]),
        ("0f ae", &[5, 6, 7], &[2, 3]),
        ("66 0f 71", &[2, 4, 6], &[]),
        ("66 0f 72", &[2, 4, 6], &[]),
        ("66 0f 73", &[2, 3, 6, 7], &[]),
    ];
    for (op, registers, memory) in groups {
        // The fences have no register, and nothing divides by a part of what it divides.
        let register = if *op == "0f ae" { 0xC0 } else { 0xC3 };
        for field in 0..8 {
            assert_eq!(takes(&format!("{op} {:02x}", register | field << 3)), registers.contains(&field), "{op} /{field}");
            // [rdi + disp32]
            assert_eq!(takes(&format!("{op} {:02x}", 0x87 | field << 3)), memory.contains(&field), "{op} /{field} of memory");
        }
    }
    let all = [
        // xgetbv, and what else stands there
        ("0f 01 d0", true),
        ("0f 01 d1", false),
        ("0f 01 c1", false),
        // nop, and xchg r8, rax
        ("90", true),
        ("41 90", false),
        // `lock` where nothing is written to memory; two prefixes that exclude each other; one that is there twice
        ("f0 48 01 07", true),
        ("f0 48 01 c7", false),
        ("f0 48 8b 07", false),
        ("f2 f3 0f 10 07", false),
        ("66 66 0f 1f 00", false),
        ("f3 48 01 c7", false),
        ("66 e9", false),
        // tzcnt, and what lacks its prefix or has another
        ("f3 48 0f bc c7", true),
        ("f2 48 0f bc c7", false),
        // xorps, xorpd, and with a prefix that means nothing there
        ("0f 57 c1", true),
        ("66 0f 57 c1", true),
        ("f3 0f 57 c1", false),
        ("f2 0f 57 c1", false),
        // vxorps xmm0, xmm1, xmm2 and vmovaps xmm0, xmm2, which has no third register
        ("c5 f0 57 c2", true),
        ("c5 f8 28 c2", true),
        ("c5 f0 28 c2", false),
        // A VEX prefix behind another one
        ("66 c5 f0 57 c2", false),
        ("48 c5 f0 57 c2", false),
        // vpermq ymm0, ymm1, 0 and the same with 16 bytes, and without the bit for 64 bits; vpbroadcastq with it
        ("c4 e3 fd 00 c1 00", true),
        ("c4 e3 f9 00 c1 00", false),
        ("c4 e3 7d 00 c1 00", false),
        ("c4 e2 79 59 c1", true),
        ("c4 e2 f9 59 c1", false),
        // vptest ymm0, ymm1, and one without VEX, which some processors lack
        ("c4 e2 7d 17 c1", true),
        ("66 0f 38 17 c1", false),
        // vpsravd, and the same for 64 bits, which only AVX-512 has
        ("c4 e2 75 46 c2", true),
        ("c4 e2 f5 46 c2", false),
        // Tables that nothing is in
        ("c4 e0 78 57 c1", false),
        ("c4 e4 78 57 c1", false),
        // Without VEX the compiler has nothing of the later tables: pmulld
        ("66 0f 38 40 c1", false),
    ];
    for (text, there) in all {
        assert_eq!(takes(text), there, "{text}");
    }
}

/// `f(x) = x`, for all processors and for some only. The first one begins with `asks`, whose jump is the last six bytes if
/// `jump` is its opcode, and the byte that it reads is 0x80 behind the start.
fn twice(asks: &str, jump: Option<&str>, change: impl Fn(&mut Vec<Compiled>)) -> Result<Report, Fault> {
    let own = "48 89 f8 c3";
    let to = jump.map_or(String::new(), |jump| format!("{jump} 04 00 00 00"));
    let mut bytes = hex(&format!("{asks} {to} {own} {own}"));
    let start = bytes.len() as u64 - 8;
    let one = |begin: u64, start: u64| {
        let point = Point { block: 0, first: 0, count: 1, from: start + 3, to: start + 4, args: List::default(), results: List::default() };
        let source =
            Function { name: "f".into(), words: vec![1], params: vec![0], blocks: vec![block(vec![], End::Ret(vec![Arg::Value(0)]))] };
        let (params, results) = (reg(&[RDI]), Some(reg(&[RAX])));
        Compiled { number: 0, start: begin, params, results, blocks: vec![Some(start)], points: vec![point], source }
    };
    let mut functions = vec![one(ORIGIN, ORIGIN + start), one(ORIGIN + start + 4, ORIGIN + start + 4)];
    change(&mut functions);
    bytes.resize(0x90, 0);
    let mut image = image(Arch::X86_64, &bytes, functions);
    image.runtime.processor = vec![Hop { from: From::Nothing, disp: ORIGIN as i64 + 0x80, bytes: 1, segment: None }];
    check(&image)
}

#[test]
fn the_code_for_some_processors_runs_on_those() {
    const WRONG: &str = "for some processors only, and not because this is one of them";
    // cmp byte [0x400080], 0; jne
    let (asks, jne) = ("80 3c 25 80 00 40 00 00", Some("0f 85"));
    let same = |_: &mut Vec<Compiled>| {};
    twice(asks, jne, same).unwrap();
    // je, jb, jno
    for other in ["0f 84", "0f 82", "0f 81"] {
        fails(twice(asks, Some(other), same), WRONG);
    }
    fails(twice(asks, None, same), "nothing asks whether this is a processor");
    // Compared with 1; `test` with 0, which is always 0; and the byte behind it.
    fails(twice("80 3c 25 80 00 40 00 01", jne, same), WRONG);
    fails(twice("f6 04 25 80 00 40 00 00", jne, same), WRONG);
    twice("80 3c 25 81 00 40 00 00", jne, same).unwrap_err();
    // Another comparison behind that one: cmp rdi, 0
    fails(twice(&format!("{asks} 48 83 ff 00"), jne, same), WRONG);
    // A move between them changes nothing for the flags, but no register may be another one.
    twice(&format!("{asks} 90"), jne, same).unwrap();
    // The one that asks is not the first one, so others call the one that does not.
    fails(twice(asks, jne, |f| f.reverse()), "nothing asks whether this is a processor");
    // There is only one.
    fails(twice(asks, jne, |f| f.truncate(1)), "it jumps to something else");
}
