//! What each step computes with: constants that are the same on one way, tables, words of the runtime, addresses, and
//! numbers that are narrower than a word.

use super::*;
use crate::machine::{Kind, Tokens};
use crate::question::{same, Numbers};

const NOT_THE_CONDITION: &str = "not the condition of the graph";
const ALL: [Is; 10] =
    [Is::Same, Is::Different, Is::Less, Is::LessOrSame, Is::More, Is::MoreOrSame, Is::Below, Is::BelowOrSame, Is::Above, Is::AboveOrSame];

/// One instruction of the graph from the first two registers to the third one, in an image that `change` completes.
fn one(arch: Arch, i: Inst, text: &str, change: impl Fn(&mut Image)) -> Result<Report, Fault> {
    let (at, back) = if arch == Arch::Arm64 { ([0, 1, 0], "c0 03 5f d6") } else { ([RDI, RSI, RAX], "c3") };
    // What is behind the return: a jump to the routine that ends the program, 0x100 bytes behind the start.
    let to = 0x100 - hex(text).len() as u32 - hex(back).len() as u32;
    let bytes =
        if arch == Arch::Arm64 { (0x1400_0000 + to / 4).to_le_bytes().to_vec() } else { [&[0xE9], &(to - 5).to_le_bytes()[..]].concat() };
    let stub = bytes.iter().map(|b| format!("{b:02x} ")).collect::<String>();
    let c = code(ORIGIN, &[(text, true), (back, true), (&stub, false)]);
    let end = End::Ret(i.results.iter().map(|v| Arg::Value(*v)).collect());
    let results = if i.results.is_empty() { vec![] } else { reg(&at[2..]) };
    let args = reg(&at[..i.args.len()]);
    let source = Function { name: "one".into(), words: vec![1; 3], params: vec![0, 1], blocks: vec![block(vec![i], end)] };
    let f = simple(0, ORIGIN, &c, source, [reg(&at[..2]), results.clone()], vec![[args, results], [vec![], vec![]]]);
    let mut image = image(arch, &c.bytes, vec![f]);
    image.ends = vec![ORIGIN + 0x100];
    change(&mut image);
    check(&image)
}

/// Two constants that are the same number on one way: `define` gave the comparison to the wrong one of them. The block is
/// `b(x, y): c = x < 9; z = y + 2; d = x < 9`, with 3 and 1 for `x` and `y` the first time, so `z` is 3 as `x` is.
#[test]
fn a_constant_does_not_take_the_comparison_of_another_one() {
    let goes = |arch, enter: &str, body: [&str; 3], back: &str, r: [u8; 5]| {
        let c = code(ORIGIN, &[(enter, true), (body[0], true), (body[1], true), (body[2], true), (back, true)]);
        let test = Some(Test { and: false, is: Is::Less, made: false });
        let less = |to| Inst { args: vec![Arg::Value(0), Arg::Const(9)].into(), compares: true, test, ..inst(Does::Compute, &[], &[to]) };
        let sum = Inst { args: vec![Arg::Value(1), Arg::Const(2)].into(), ..inst(Does::Compute, &[], &[3]) };
        let first = block(vec![], End::Jump(Edge { to: 1, args: vec![Arg::Const(3), Arg::Const(1)] }));
        let body = Block { params: vec![0, 1], insts: vec![less(2), sum, less(4)], end: End::Ret([2, 3, 4].map(Arg::Value).to_vec()) };
        let source = Function { name: "same".into(), words: vec![1; 5], params: vec![], blocks: vec![first, body] };
        let k = |k| Place::Const([k, 0]);
        let [x, y, c2, z, c4] = r.map(Place::Reg);
        let places =
            [(vec![], vec![x, y]), (vec![x, k(9)], vec![c2]), (vec![y, k(2)], vec![z]), (vec![x, k(9)], vec![c4]), (vec![], vec![])];
        let points = c.parts.iter().zip(places).zip([(0, 0), (1, 0), (1, 1), (1, 2), (1, 3)]);
        let points = points.map(|(((from, to), (args, results)), (block, first))| Point {
            block,
            first,
            count: 1,
            from: *from,
            to: *to,
            args: List::from(args),
            results: if block == 0 { List::default() } else { List::from(results) },
        });
        let blocks = vec![Some(ORIGIN), Some(c.parts[1].0)];
        let results = Some(vec![c2, z, c4]);
        let f = Compiled { number: 0, start: ORIGIN, params: vec![], results, blocks, points: points.collect(), source };
        check(&image(arch, &c.bytes, vec![f]))
    };
    // mov x0, 3; mov x1, 1; cmp x0, 9; cset x2, lt; add x3, x1, 2; cset x4, lt
    let arm =
        |sum, last| goes(Arch::Arm64, "60 00 80 d2 21 00 80 d2", ["1f 24 00 f1 e2 a7 9f 9a", sum, last], "c0 03 5f d6", [0, 1, 2, 3, 4]);
    arm("23 08 00 91", "e4 a7 9f 9a").unwrap();
    // The other number is compared before the second question: cmp x1, 9; and cset x4, ge.
    fails(arm("23 08 00 91", "e4 b7 9f 9a"), "the wrong one of two values");
    // mov edi, 3; mov esi, 1; cmp rdi, 9; setl al; movzx eax, al; lea rcx, [rsi + 2]; setl dl; movzx edx, dl
    let x86 = |sum, last| {
        let enter = "bf 03 00 00 00 be 01 00 00 00";
        goes(Arch::X86_64, enter, ["48 83 ff 09 0f 9c c0 0f b6 c0", sum, last], "c3", [RDI, RSI, RAX, RCX, 2])
    };
    x86("48 8d 4e 02", "0f 9c c2 0f b6 d2").unwrap();
    fails(x86("48 8d 4e 02", "0f 9d c2 0f b6 d2"), "the wrong one of two values");
}

/// Every question about two numbers against every other one: `same` never says something about two questions that is wrong
/// for the numbers, and always something if both are constants on this way.
#[test]
fn questions_are_the_same_only_with_the_same_answer() {
    let numbers = [0, 1, 3, (1 << 63) - 1, 1 << 63, u64::MAX];
    let mut found = 0;
    for (x, y) in numbers.iter().flat_map(|x| numbers.iter().map(move |y| (*x, *y))) {
        for known in 0..4 {
            let mut tokens = Tokens::default();
            let mut token = |k, constant: bool| if constant { tokens.of(Kind::Const(k)) } else { tokens.fresh() };
            let (a, b) = (token(x, known & 1 == 1), token(y, known & 2 == 2));
            let asked: Vec<_> = ALL
                .into_iter()
                .flat_map(|is| [(false, a, b, is), (false, b, a, is), (true, a, b, is), (true, a, a, is)])
                .map(|q| {
                    let value = |t| if t == a { x } else { y };
                    (q, answer((q.0, value(q.1), value(q.2), q.3)))
                })
                .collect();
            for (have, yes) in &asked {
                for (want, is) in &asked {
                    let says = same(&mut tokens, *have, *want);
                    assert!(says.is_none_or(|s| s == (yes == is)), "{have:?} {want:?} {x:#x} {y:#x}: {says:?}");
                    assert!(known != 3 || says.is_some(), "{have:?} {want:?} {x:#x} {y:#x}");
                    found += u32::from(says.is_some());
                }
            }
        }
    }
    assert!(found > 50_000, "{found}");
}

#[test]
fn ranges_of_numbers_have_the_numbers_of_the_question() {
    let top = 1 << 63;
    let edges = [0, 1, 2, 7, top - 2, top - 1, top, top + 1, u64::MAX - 1, u64::MAX];
    let has = |n: &Numbers, k| n.any(k, k);
    for (i, k) in ALL.into_iter().flat_map(|i| edges.map(|k| (i, k))) {
        let one = Numbers::that(i, k);
        for (j, l) in ALL.into_iter().flat_map(|j| edges.map(|l| (j, l))) {
            let other = Numbers::that(j, l);
            let mut either = one.clone();
            either.or(other.clone());
            for n in edges {
                assert_eq!(has(&one, n), other_answer(n, k, i), "{n:#x} {i:?} {k:#x}");
                assert_eq!(has(&one.and(&other), n), other_answer(n, k, i) && other_answer(n, l, j));
                assert_eq!(has(&either, n), other_answer(n, k, i) || other_answer(n, l, j));
            }
        }
    }
    assert!(!Numbers::that(Is::Different, 5).any(5, 5));
    assert!(Numbers::between(0, 3).any(3, 9) && !Numbers::between(0, 3).any(4, 9));
}

/// `f(x) = x` with a block for 0, one for 1 and one for the others, by a table behind the code.
fn sorted(arch: Arch, jump: &str, exact: bool) -> Result<Report, Fault> {
    let mut bytes = hex(jump);
    let (back, end) = if arch == Arch::Arm64 { ("c0 03 5f d6", 0) } else { ("48 89 f8 c3", 3) };
    let blocks = [0, 4, 8].map(|k| bytes.len() as u64 + k);
    bytes.extend(hex(&[back; 3].join(" ")));
    let table = bytes.len() as i64;
    // The last one has an entry if the program says that there are no other numbers.
    for to in &blocks[..if exact { 3 } else { 2 }] {
        let far = *to as i64 - table;
        if arch == Arch::Arm64 {
            bytes.extend((far as i32).to_le_bytes());
        } else {
            bytes.extend(far.to_le_bytes());
        }
    }
    let edges = (1..4).map(|to| Edge { to, args: vec![] }).collect();
    let switch = block(vec![], End::Switch { arg: Arg::Value(0), edges, exact });
    let ret = || block(vec![], End::Ret(vec![Arg::Value(0)]));
    let source = Function { name: "sorted".into(), words: vec![1], params: vec![0], blocks: vec![switch, ret(), ret(), ret()] };
    let point = |block, from, to, args| Point { block, first: 0, count: 1, from, to, args: List::from(args), results: List::default() };
    let starts = blocks.map(|k| ORIGIN + k);
    let (x, result) = if arch == Arch::Arm64 { (0, 0) } else { (RDI, RAX) };
    let mut points = vec![point(0, ORIGIN, starts[0], reg(&[x]))];
    points.extend(starts.iter().zip(1..).map(|(s, b)| point(b, s + end, s + 4, vec![])));
    let blocks = [ORIGIN].iter().chain(&starts).map(|s| Some(*s)).collect();
    let f = Compiled { number: 0, start: ORIGIN, params: reg(&[x]), results: Some(reg(&[result])), blocks, points, source };
    check(&image(arch, &bytes, vec![f]))
}

/// Each step of a jump by a table: whether the number has an entry, which entry is read, and what it is added to.
#[test]
fn a_jump_by_a_table_takes_the_entry_of_the_number() {
    // cmp rdi, 2; jae the last one; lea rcx, [rip + table]; add rcx, [rcx + 8 * rdi]; jmp rcx
    let x86 = |bound: &str, entry: &str| sorted(Arch::X86_64, &format!("{bound} 48 8d 0d 12 00 00 00 {entry} ff e1"), false);
    let (bound, entry) = ("48 83 ff 02 73 15", "48 03 0c f9");
    x86(bound, entry).unwrap();
    // The same asked in another way: cmp rdi, 1; ja.
    x86("48 83 ff 01 77 15", entry).unwrap();
    // Nobody asks; jb; jge, for which -1 has an entry; one number too many, and one too few.
    fails(x86("90 90 90 90 90 90", entry), "also for numbers that are not in it");
    fails(x86("48 83 ff 02 72 15", entry), "where no block begins");
    fails(x86("48 83 ff 02 7d 15", entry), "also for numbers that are not in it");
    fails(x86("48 83 ff 03 73 15", entry), "no table of jumps");
    fails(x86("48 83 ff 01 73 15", entry), "where no block begins");
    // Of another register: cmp rsi, 2. And of half of it: cmp edi, 2.
    fails(x86("48 83 fe 02 73 15", entry), "");
    fails(x86("83 ff 02 90 73 14", entry), "");
    // Four times the number, the number, another number, four bytes of the entry, and the distance taken away.
    for wrong in ["48 03 0c b9", "48 03 0c 39", "48 03 0c f1", "03 0c f9 90", "48 2b 0c f9"] {
        fails(x86(bound, wrong), "");
    }
    // The program says that there are no other numbers.
    sorted(Arch::X86_64, "48 8d 0d 18 00 00 00 48 03 0c f9 ff e1", true).unwrap_err();
    sorted(Arch::X86_64, "48 8d 0d 12 00 00 00 48 03 0c f9 ff e1", true).unwrap();

    // cmp x0, 2; b.hs the last one; adr x17, table; ldrsw x16, [x17, x0, lsl 2]; add x16, x17, x16; br x16
    let arm = |bound: &str, load: &str, add: &str| sorted(Arch::Arm64, &format!("{bound} f1 00 00 10 {load} {add} 00 02 1f d6"), false);
    let (bound, load, add) = ("1f 08 00 f1 e2 00 00 54", "30 7a a0 b8", "30 02 10 8b");
    arm(bound, load, add).unwrap();
    // cmp x0, 1; b.hi
    arm("1f 04 00 f1 e8 00 00 54", load, add).unwrap();
    // Nobody asks; b.lo; b.ge; cmp with 3 and with 1.
    fails(arm("1f 20 03 d5 1f 20 03 d5", load, add), "also for numbers that are not in it");
    fails(arm("1f 08 00 f1 e3 00 00 54", load, add), "where no block begins");
    fails(arm("1f 08 00 f1 ea 00 00 54", load, add), "also for numbers that are not in it");
    fails(arm("1f 0c 00 f1 e2 00 00 54", load, add), "no table of jumps");
    fails(arm("1f 04 00 f1 e2 00 00 54", load, add), "where no block begins");
    // ldr w16, without the sign; without lsl 2; and by x1.
    for wrong in ["30 7a 60 b8", "30 6a a0 b8", "30 7a a1 b8"] {
        fails(arm(bound, wrong, add), "");
    }
    // add x16, x16, x16, and no sum at all.
    fails(arm(bound, load, "10 02 10 8b"), "something else than an entry");
    fails(arm(bound, load, "1f 20 03 d5"), "something else than an entry");
}

/// The code of an instruction may have a loop, which is followed as one. Any other way back is refused: else the check would
/// not end.
#[test]
fn the_code_of_an_instruction_does_not_go_back() {
    let sum = |arch, text: &str| one(arch, inst(Does::Compute, &[0, 1], &[2]), text, |_| {});
    let refused = |r: Result<Report, Fault>| {
        let e = r.unwrap_err().to_string();
        assert!(["goes back", "it never ends"].iter().any(|why| e.contains(why)), "{e}");
    };
    // lea rax, [rdi + rsi], and then jmp to the start, to itself, and to the start in five bytes. And jne to the start.
    sum(Arch::X86_64, "48 8d 04 37").unwrap();
    for jump in ["eb fa", "eb fe", "e9 f7 ff ff ff"] {
        refused(sum(Arch::X86_64, &format!("48 8d 04 37 {jump}")));
    }
    // add x0, x0, x1, and then b to the start and to itself. And b.ne.
    for jump in ["ff ff ff 17", "00 00 00 14"] {
        refused(sum(Arch::Arm64, &format!("00 00 01 8b {jump}")));
    }
    sum(Arch::X86_64, "48 8d 04 37 75 fa").unwrap();
    sum(Arch::Arm64, "00 00 01 8b e1 ff ff 54").unwrap();
    // jno to the start: the way that ends the program is behind the sum, and the other one goes back. And the same for the
    // end of the memory: cmp rdi, [0x2010]; jb to the start.
    refused(stopping(Arch::X86_64, false, "48 89 f8 48 01 f0 71 f8 bf 34 12 00 00 e9 ee 00 00 00", ""));
    let below = Inst { memory: Memory::Below(Word::Size), ..inst(Does::Effect, &[0], &[]) };
    refused(one(Arch::X86_64, below, "48 3b 3c 25 10 20 00 00 72 f6 eb 01", words));
}

/// A load of less than a word, whose upper bits are zeros or the sign.
#[test]
fn a_narrow_number_is_extended_as_the_graph_says() {
    let load = |bytes, extend, text| {
        let at = Access {
            base: Arg::Value(0),
            index: Arg::Const(0),
            shift: 0,
            disp: 0,
            bytes,
            extend,
            load: true,
            store: false,
            value: None,
            shared: false,
        };
        one(Arch::X86_64, Inst { memory: Memory::Access(Box::new(at)), ..inst(Does::Compute, &[0], &[1]) }, text, |_| {})
    };
    // movzx eax, word [rdi]; movsx rax, word [rdi]; movsx eax, word [rdi], which leaves zeros above 32 bits.
    let [zero, sign, half] = ["0f b7 07", "48 0f bf 07", "0f bf 07"];
    load(2, Extend::Zero, zero).unwrap();
    load(2, Extend::Sign, sign).unwrap();
    for (extend, wrong) in [(Extend::Zero, sign), (Extend::Sign, zero), (Extend::Zero, half), (Extend::Sign, half)] {
        fails(load(2, extend, wrong), "not extended as in the graph");
    }
    // mov eax, [rdi]; movsxd rax, [rdi]
    load(4, Extend::Zero, "8b 07").unwrap();
    load(4, Extend::Sign, "48 63 07").unwrap();
    fails(load(4, Extend::Sign, "8b 07"), "not extended as in the graph");
    fails(load(4, Extend::Zero, "48 63 07"), "not extended as in the graph");
    // movzx eax, byte [rdi]; movsx rax, byte [rdi]
    load(1, Extend::Zero, "0f b6 07").unwrap();
    load(1, Extend::Sign, "48 0f be 07").unwrap();
    fails(load(1, Extend::Sign, "0f b6 07"), "not extended as in the graph");
    fails(load(1, Extend::Zero, "48 0f be 07"), "not extended as in the graph");
    // One, two or four bytes where the graph has another width.
    for (bytes, text) in [(1, "0f b7 07"), (1, "8b 07"), (2, "0f b6 07"), (2, "8b 07"), (4, "0f b7 07"), (4, "48 8b 07")] {
        assert!(load(bytes, Extend::Zero, text).is_err(), "{bytes} bytes, {text}");
    }
}

/// A load gives what is in the memory, and a store writes the value, also of a number that is narrower than a word: with all
/// operands and the right address, code can still do more than that.
#[test]
fn what_is_loaded_or_stored_is_not_changed_on_the_way() {
    let access = |bytes, load, value| {
        let extend = if bytes == 8 { Extend::Whole } else { Extend::Zero };
        let at = Access {
            base: Arg::Value(0),
            index: Arg::Const(0),
            shift: 0,
            disp: 0,
            bytes,
            extend,
            load,
            store: !load,
            value,
            shared: false,
        };
        Memory::Access(Box::new(at))
    };
    let load =
        |bytes, text: &str| one(Arch::X86_64, Inst { memory: access(bytes, true, None), ..inst(Does::Compute, &[0], &[1]) }, text, |_| {});
    // mov rax, [rdi]; movzx eax, byte [rdi]; and the same with add rax, rax
    for (bytes, text) in [(8, "48 8b 07"), (1, "0f b6 07")] {
        load(bytes, text).unwrap();
        fails(load(bytes, &format!("{text} 48 01 c0")), "its result is not what it loads");
    }
    let store = |text: &str| {
        let i = Inst { memory: access(1, false, Some(Arg::Value(1))), ..inst(Does::Effect, &[0, 1], &[]) };
        one(Arch::X86_64, i, text, |_| {})
    };
    // mov [rdi], sil; mov rax, rsi; add rax, rsi; mov [rdi], al
    store("40 88 37").unwrap();
    fails(store("48 89 f0 48 01 f0 88 07"), "it does not write v1 to memory");
}

/// The upper half of what is divided is the sign of the lower one.
#[test]
fn a_division_has_both_halves() {
    let divides = |text| one(Arch::X86_64, inst(Does::Compute, &[0, 1], &[2]), text, |_| {});
    // mov rax, rdi; cqo; idiv rsi, and then without cqo and with cdq.
    divides("48 89 f8 48 99 48 f7 fe").unwrap();
    fails(divides("48 89 f8 48 f7 fe"), "");
    fails(divides("48 89 f8 99 48 f7 fe"), "");
    // cqo before rax has the number, and mov rdx, rsi in its place.
    fails(divides("48 99 48 89 f8 48 f7 fe"), "it reads rax, where no operand is");
    fails(divides("48 89 f8 48 89 f2 48 f7 fe"), "the upper half");
}

/// The address of an operand, its scale and its distance.
#[test]
fn an_address_is_that_of_the_graph() {
    let address = |arch, disp, text| {
        let at = Access {
            base: Arg::Value(0),
            index: Arg::Value(1),
            shift: 3,
            disp,
            bytes: 8,
            extend: Extend::Whole,
            load: false,
            store: false,
            value: None,
            shared: false,
        };
        one(arch, Inst { memory: Memory::Address(Box::new(at)), ..inst(Does::Compute, &[0, 1], &[2]) }, text, |_| {})
    };
    // lea rax, [rdi + 8 * rsi + 16]; and then 4 * rsi, 17, and rsi + 8 * rdi.
    address(Arch::X86_64, 16, "48 8d 44 f7 10").unwrap();
    for wrong in ["48 8d 44 b7 10", "48 8d 44 f7 11", "48 8d 44 fe 10"] {
        fails(address(Arch::X86_64, 16, wrong), "another address");
    }
    // add x0, x0, x1, lsl 3; and lsl 2.
    address(Arch::Arm64, 0, "00 0c 01 8b").unwrap();
    fails(address(Arch::Arm64, 0, "00 08 01 8b"), "another address");
}

/// The words of the runtime: how large the memory is, and where the thread has its own.
fn words(image: &mut Image) {
    let hop = |from, disp, segment| Hop { from, disp, bytes: 8, segment };
    let arm = image.arch == Arch::Arm64;
    let from = if arm { From::Reg(28) } else { From::Nothing };
    image.runtime = Runtime {
        size: vec![hop(from, if arm { 16 } else { 0x2010 }, None)],
        size_7: vec![hop(from, if arm { 24 } else { 0x2018 }, None)],
        own: vec![hop(From::Nothing, 0x30, Some(Segment::Gs)), hop(From::Last, 8, None)],
        processor: vec![],
    };
}

#[test]
fn a_word_of_the_runtime_is_read_from_its_place() {
    let read = |word, text| one(Arch::X86_64, Inst { memory: Memory::Runtime(word), ..inst(Does::Compute, &[], &[2]) }, text, words);
    // mov rax, [0x2010], and [0x2018].
    let [size, size_7] = ["48 8b 04 25 10 20 00 00", "48 8b 04 25 18 20 00 00"];
    read(Word::Size, size).unwrap();
    read(Word::Size7, size_7).unwrap();
    fails(read(Word::Size, size_7), "in memory where the graph does not");
    fails(read(Word::Size7, size), "in memory where the graph does not");
    fails(read(Word::Size, ""), "");
    // mov rax, gs:[0x30]; mov rax, [rax + 8]. Then without the segment, with the other one, 8 bytes further, and only half
    // of the way.
    read(Word::Own, "65 48 8b 04 25 30 00 00 00 48 8b 40 08").unwrap();
    for wrong in [
        "48 8b 04 25 30 00 00 00 48 8b 40 08",
        "64 48 8b 04 25 30 00 00 00 48 8b 40 08",
        "65 48 8b 04 25 30 00 00 00 48 8b 40 10",
        "65 48 8b 04 25 30 00 00 00",
    ] {
        fails(read(Word::Own, wrong), "");
    }
}

#[test]
fn an_address_outside_of_the_memory_ends_the_program() {
    let bounded = |arch, text| one(arch, Inst { memory: Memory::Below(Word::Size), ..inst(Does::Effect, &[0], &[]) }, text, words);
    // cmp rdi, [0x2010]; jae behind the return, where a jump to the end of the program is.
    let x86 = |text| bounded(Arch::X86_64, text);
    x86("48 3b 3c 25 10 20 00 00 73 01").unwrap();
    // Nobody asks; ja, jge and jb; the word next to it; another register; and a jump to the return.
    fails(x86(""), "");
    fails(x86("48 3b 3c 25 10 20 00 00"), "");
    fails(x86("48 3b 3c 25 10 20 00 00 77 01"), NOT_THE_CONDITION);
    fails(x86("48 3b 3c 25 10 20 00 00 7d 01"), NOT_THE_CONDITION);
    fails(x86("48 3b 3c 25 10 20 00 00 72 01"), "does not end the program where the address is outside");
    fails(x86("48 3b 3c 25 18 20 00 00 73 01"), "in memory where the graph does not");
    fails(x86("48 3b 34 25 10 20 00 00 73 01"), "");
    fails(x86("48 3b 3c 25 10 20 00 00 73 00"), "");
    // ldr x16, [x28, 16]; cmp x0, x16; b.hs behind the return. Then b.hi, b.lo, and the word next to it.
    let arm = |text| bounded(Arch::Arm64, text);
    arm("90 0b 40 f9 1f 00 10 eb 42 00 00 54").unwrap();
    fails(arm("90 0b 40 f9 1f 00 10 eb 48 00 00 54"), NOT_THE_CONDITION);
    fails(arm("90 0b 40 f9 1f 00 10 eb 43 00 00 54"), "does not end the program where the address is outside");
    fails(arm("90 0f 40 f9 1f 00 10 eb 42 00 00 54"), "in memory where the graph does not");
}

/// A condition on constants has one answer, and the code may have that one only.
#[test]
fn what_is_known_already_is_that() {
    let known = |k, text| one(Arch::X86_64, Inst { is: Some(Arg::Const(k)), ..inst(Does::Compute, &[], &[2]) }, text, |_| {});
    // mov eax, 1; xor eax, eax
    let [yes, no] = ["b8 01 00 00 00", "31 c0"];
    known(1, yes).unwrap();
    known(0, no).unwrap();
    fails(known(1, no), "the result, whose condition is known,");
    fails(known(0, yes), "the result, whose condition is known,");
    // A branch: jmp over the first block, or not.
    let goes = |side, jump: &str| branch(side, side, jump);
    goes(true, "").unwrap();
    goes(false, "eb 04").unwrap();
    fails(goes(false, ""), "where no block begins");
    fails(goes(true, "eb 04"), "where no block begins");
    // The compiler is wrong about the condition, and the code fits what it says.
    fails(branch(true, false, "eb 04"), "has the other answer");
    fails(branch(false, true, ""), "has the other answer");
    // The same for `if 3 is 3 { 1 } else { 0 }`: mov eax, 1
    let set = |is, k| {
        let test = Some(Test { and: false, is, made: false });
        let args = vec![Arg::Const(3), Arg::Const(3)].into();
        let i = Inst { is: Some(Arg::Const(k)), test, args, loose: 0b11, ..inst(Does::Compute, &[], &[1]) };
        let c = code(ORIGIN, &[(yes, true), ("c3", true)]);
        let source = Function {
            name: "set".into(),
            words: vec![1; 2],
            params: vec![0],
            blocks: vec![block(vec![i], End::Ret(vec![Arg::Value(1)]))],
        };
        let places = vec![[vec![Place::Const([3, 0]); 2], reg(&[RAX])], [vec![], vec![]]];
        let f = simple(0, ORIGIN, &c, source, [reg(&[RDI]), reg(&[RAX])], places);
        check(&image(Arch::X86_64, &c.bytes, vec![f]))
    };
    set(Is::Same, 1).unwrap();
    fails(set(Is::Different, 1), "has the other answer");
}

/// A branch for `3 is 3` if `holds`, else for `3 is not 3`, of which the compiler says that it goes to the first block if
/// `side`.
fn branch(holds: bool, side: bool, jump: &str) -> Result<Report, Fault> {
    let bytes = hex(&format!("{jump} 48 89 f8 c3 48 89 f8 c3"));
    let starts = [bytes.len() as u64 - 8, bytes.len() as u64 - 4].map(|k| ORIGIN + k);
    let edges = [1, 2].map(|to| Edge { to, args: vec![] });
    let test = Some(Test { and: false, is: if holds { Is::Same } else { Is::Different }, made: false });
    let end = End::Branch { args: vec![Arg::Const(3), Arg::Const(3)], edges, known: Some(side), test, real: None };
    let ret = || block(vec![], End::Ret(vec![Arg::Value(0)]));
    let source = Function { name: "known".into(), words: vec![1], params: vec![0], blocks: vec![block(vec![], end), ret(), ret()] };
    let point = |block, from, to, args| Point { block, first: 0, count: 1, from, to, args: List::from(args), results: List::default() };
    let mut points = vec![point(0, ORIGIN, starts[0], vec![Place::Const([3, 0]); 2])];
    points.extend(starts.iter().zip(1..).map(|(s, b)| point(b, s + 3, s + 4, vec![])));
    let blocks = [ORIGIN].iter().chain(&starts).map(|s| Some(*s)).collect();
    let f = Compiled { number: 0, start: ORIGIN, params: reg(&[RDI]), results: Some(reg(&[RAX])), blocks, points, source };
    check(&image(Arch::X86_64, &bytes, vec![f]))
}

/// Words that no processor knows as an instruction, and instructions that read memory in another way than `ldr`.
#[test]
fn instructions_for_arm64_are_those_that_there_are() {
    use crate::machine::Step;
    let decode = |word: u32| {
        let bytes = word.to_le_bytes();
        let mut step = Step::default();
        crate::arm64::decode(&bytes, ORIGIN, &mut step).map(|_| step)
    };
    // ldar, ldxr, ldadd, swp and cas; ld1 to one lane of 4, 8 and 1 bytes: all read memory, and ldr as a measure.
    let loads = [0xF940_0020, 0xC8DF_FC20, 0xC85F_7C20, 0xF822_0020, 0xF822_8020, 0xC8A2_7C20, 0x0D40_9020, 0x4D40_8420, 0x4D40_0420];
    for word in loads {
        assert!(decode(word).unwrap().load.is_some(), "{word:#x} reads memory");
    }
    // stlr does not.
    let store = decode(0xC89F_FC20).unwrap();
    assert!(store.load.is_none() && store.writes.iter().any(|w| matches!(w.to, crate::machine::Slot::At(_))));
    // add w0, w0, w1, lsl 32; movz w0, 1, lsl 32; movz with opc 01; and w0 by a mask of 64 bits; sbfm w0 with N; add with
    // shift ror; ldr q with opc 1 and size 1; fadd with type 10.
    for word in [0x0B01_8000, 0x52C0_0020, 0x3280_0020, 0x1240_0000, 0x1340_0000, 0x0BC1_0000, 0x7DC0_0000, 0x1EA0_2800] {
        assert!(decode(word).is_err(), "{word:#x} is no instruction");
    }
}
