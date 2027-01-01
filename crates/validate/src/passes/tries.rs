//! Small graphs, and what may become of them.
//!
//! A graph is written as text: `N ARGS:` begins a block, and what is behind it is one instruction in each part up to `;`. `v = OP a b` computes,
//! `v = load a DISP` and `store a DISP v` are 8 bytes, `v = call F a b` calls and may write, `fits a b` ends the program unless the sum fits.
//! `jump N a b`, `if a < b N a : M b`, `switch a N M`, `exact a N M`, `ret a` and `exit a` end a block. Values are names of one letter.

use super::shape::Shape;
use super::{compare, direct, settle, Claim, Promise, Said, Was};
use crate::meaning::{Meaning, Whole};
use crate::{Access, Arg, Block, Does, Edge, End, Extend, Function, Inst, Is, Memory, Stop, Test, Touches, Value, Word};
use vow_core::workers::Workers;

fn check(old: &Function, new: &Function, said: &Said) -> Result<(), super::Difference> {
    super::check(old, new, said, false).map(|_| ())
}

fn value(name: &str) -> Value {
    name.bytes().next().map_or(0, |b| u32::from(b - b'a'))
}

fn arg(text: &str) -> Arg {
    text.parse::<i64>().map_or_else(|_| Arg::Value(value(text)), |k| Arg::Const(k as u64))
}

fn inst(does: Does, args: &[&str], results: &[&str]) -> Inst {
    Inst {
        does,
        args: args.iter().map(|a| arg(a)).collect(),
        results: results.iter().map(|v| value(v)).collect(),
        compares: false,
        test: None,
        memory: Memory::Nothing,
        is: None,
        loose: 0,
        count: None,
        word: None,
        same: None,
        beside: 0,
        stops: None,
        steps: &[],
        words: &[],
        meaning: Meaning::Elsewhere,
        touches: Touches::default(),
    }
}

fn access(base: &str, disp: &str, stored: Option<&str>) -> Memory {
    Memory::Access(Box::new(Access {
        base: arg(base),
        index: Arg::Const(0),
        shift: 0,
        disp: disp.parse().expect("a number"),
        bytes: 8,
        extend: Extend::Whole,
        load: stored.is_none(),
        store: stored.is_some(),
        value: stored.map(arg),
        shared: false,
    }))
}

fn one(text: &str) -> Inst {
    let words: Vec<&str> = text.split_whitespace().collect();
    let (results, rest) = if words.get(1) == Some(&"=") { (&words[..1], &words[2..]) } else { (&[][..], &words[..]) };
    let whole = |op, args: &[&str]| Inst { meaning: Meaning::Whole(op), ..inst(Does::Compute, args, results) };
    match rest {
        ["add", args @ ..] => whole(Whole::Add, args),
        ["sub", args @ ..] => whole(Whole::Sub, args),
        ["mul", args @ ..] => whole(Whole::Mul, args),
        ["shl", args @ ..] => whole(Whole::Shl, args),
        ["and", args @ ..] => whole(Whole::And, args),
        ["or", args @ ..] => whole(Whole::Or, args),
        ["xor", args @ ..] => whole(Whole::Xor, args),
        ["fits", args @ ..] => {
            Inst { stops: Some(Stop { text: 7, differs: false, steps: &[] }), does: Does::Effect, ..whole(Whole::Add, args) }
        }
        ["div", args @ ..] => {
            Inst { meaning: Meaning::Divide { rest: false, small: false, zero: false }, ..inst(Does::Compute, args, results) }
        }
        ["short", args @ ..] => Inst { meaning: Meaning::Shorten, ..inst(Does::Compute, args, results) },
        ["long", args @ ..] => Inst { meaning: Meaning::Lengthen, ..inst(Does::Compute, args, results) },
        ["copy", args @ ..] => inst(Does::Copy, args, results),
        ["load", base, disp] => Inst { memory: access(base, disp, None), ..inst(Does::Compute, &[base], results) },
        ["store", base, disp, v] => Inst { memory: access(base, disp, Some(v)), ..inst(Does::Effect, &[base, v], results) },
        ["size"] => Inst { memory: Memory::Runtime(Word::Size), ..inst(Does::Compute, &[], results) },
        ["own"] => Inst { memory: Memory::Runtime(Word::Own), ..inst(Does::Compute, &[], results) },
        // `grow` may also make the memory larger.
        [how @ ("call" | "grow"), f, args @ ..] => {
            let touches = Touches { memory: true, size: *how == "grow" };
            Inst { touches, ..inst(Does::Call(f.parse().expect("a number")), args, results) }
        }
        _ => panic!("{text}"),
    }
}

fn graph(text: &str) -> Function {
    let mut f = Function { name: String::new(), words: vec![1; 26], params: vec![0, 1], blocks: Vec::new() };
    for line in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
        let (head, rest) = line.split_once(':').expect("a block");
        let params = head.split_whitespace().skip(1).map(value).collect();
        let mut parts: Vec<&str> = rest.split(';').map(str::trim).collect();
        let last: Vec<&str> = parts.pop().expect("the end").split_whitespace().collect();
        let edge = |all: &[&str]| Edge { to: all[0].parse().expect("a block"), args: all[1..].iter().map(|a| arg(a)).collect() };
        let end = match &last[..] {
            ["jump", to @ ..] => End::Jump(edge(to)),
            ["if", a, is, b, ways @ ..] => {
                let is = match *is {
                    "<" => Is::Less,
                    "=" => Is::Same,
                    "!=" => Is::Different,
                    other => panic!("{other}"),
                };
                let at = ways.iter().position(|w| *w == ":").expect("two ways");
                let edges = [edge(&ways[..at]), edge(&ways[at + 1..])];
                End::Branch { args: vec![arg(a), arg(b)], edges, known: None, test: Some(Test { and: false, is, made: false }), real: None }
            }
            ["ret", all @ ..] => End::Ret(all.iter().map(|a| arg(a)).collect()),
            ["exit", a] => End::Exit(arg(a)),
            ["tail", f, args @ ..] => End::Tail(f.parse().expect("a number"), args.iter().map(|a| arg(a)).collect()),
            [how @ ("switch" | "exact"), a, ways @ ..] => {
                let edges = ways.iter().map(|w| edge(std::slice::from_ref(w))).collect();
                End::Switch { arg: arg(a), edges, exact: *how == "exact" }
            }
            _ => panic!("{line}"),
        };
        f.blocks.push(Block { params, insts: parts.into_iter().filter(|p| !p.is_empty()).map(one).collect(), end });
    }
    f
}

fn said(was: &[u32]) -> Said {
    Said { was: was.iter().map(|b| if *b == 99 { Was::Nothing } else { Was::Block(*b) }).collect(), ..Said::default() }
}

fn same(old: &str, new: &str, was: &[u32]) {
    let (old, new) = (graph(old), graph(new));
    if let Err(d) = check(&old, &new, &said(was)) {
        panic!("{:?}: {}", d.at, d.message);
    }
}

/// Neither way of comparing takes it, whatever is said of where the blocks were.
fn other(old: &str, new: &str, was: &[u32], why: &str) {
    let (old, new) = (graph(old), graph(new));
    let found = check(&old, &new, &said(was)).expect_err("the graphs do not do the same");
    assert!(found.message.contains(why), "{}", found.message);
    let n = old.blocks.len() as u32 + 1;
    for seed in 0..60u32 {
        let was: Vec<u32> =
            (0..new.blocks.len() as u32).map(|b| (seed * (b + 1) + seed / 7) % n).map(|b| if b + 1 == n { 99 } else { b }).collect();
        assert!(check(&old, &new, &said(&was)).is_err(), "with {was:?}");
    }
    direct::check(&old, &new, &Said::default(), [&Shape::of(&old), &Shape::of(&new)], u64::MAX).expect_err("the graphs do not do the same");
}

/// Adds up `b` numbers from `a` on, and looks each time at a word that says whether to stop.
const LOOP: &str = "
    0: jump 1 0 0
    1 i s: if i < b 2 : 3
    2: o = shl i 3; p = add a o; x = load p 8; t = add s x; j = add i 1; jump 1 j t
    3: ret s";

#[test]
fn what_the_passes_do_is_the_same() {
    same(LOOP, LOOP, &[0, 1, 2, 3]);
    // The test is at the end of the loop, and an address is counted along.
    same(
        LOOP,
        "0: if 0 < b 1 0 0 : 2 0
         1 i s: o = shl i 3; p = add a o; x = load p 8; t = add s x; j = add i 1; if j < b 1 j t : 2 t
         2 r: ret r",
        &[0, 2, 3],
    );
    // A store is read again, and a branch is known.
    same(
        "0: store a 8 b; if b < 5 1 : 2
         1: x = load a 8; if x < 6 3 1 : 3 2
         2: jump 3 4
         3 r: ret r",
        "0: store a 8 b; if b < 5 1 : 2
         1: jump 3 1
         2: jump 3 4
         3 r: ret r",
        &[0, 1, 2, 3],
    );
    // A load in front of a loop that reads it in any case.
    same(
        "0: c = load a 0; jump 1 0
         1 i: x = load a 0; j = add i x; if j < b 1 j : 2
         2: ret j",
        "0: c = load a 0; jump 1 0
         1 i: j = add i c; if j < b 1 j : 2
         2: ret j",
        &[0, 1, 2],
    );
    // One that nothing needs.
    same("0: x = load a 0; ret b", "0: ret b", &[0]);
    // A sum that has been looked at fits.
    same("0: fits a b; x = add a b; fits a b; ret x", "0: fits a b; x = add a b; ret x", &[0]);
}

#[test]
fn events_keep_their_order_and_number() {
    let old = "0: x = call 3 a b; y = call 4 b; ret x";
    other(old, "0: y = call 4 b; x = call 3 a b; ret x", &[0], "comes before");
    other(old, "0: x = call 3 b a; y = call 4 b; ret x", &[0], "is given");
    other(old, "0: x = call 3 a b; ret x", &[0], "");
    other(old, "0: x = call 3 a b; z = call 3 a b; y = call 4 b; ret x", &[0], "comes before");
    other(old, "0: x = call 3 a b; y = call 4 b; ret y", &[0], "it returns");
    other("0: ret a", "0: exit a", &[0], "");
    other("0: exit a", "0: exit b", &[0], "status");
    // The sum has to fit on both ways.
    let old = "0: if a < b 1 : 2
               1: jump 3
               2: jump 3
               3: fits a b; ret a";
    other(
        old,
        "0: if a < b 1 : 2
                1: fits a b; jump 3
                2: jump 3
                3: ret a",
        &[0, 1, 2, 3],
        "",
    );
    other(old, "0: ret a", &[0], "");
    // And it does not end the program where it did not before.
    other(
        "0: if a < b 1 : 2
           1: fits a b; ret a
           2: ret b",
        "0: fits a b; if a < b 1 : 2
           1: ret a
           2: ret b",
        &[0, 1, 2],
        "",
    );
}

#[test]
fn memory_is_read_and_written_where_it_was() {
    let guarded = "0: if a < b 1 : 2
                   1: x = load a 8; ret x
                   2: ret 0";
    other(
        guarded,
        "0: x = load a 8; if a < b 1 : 2
                    1: ret x
                    2: ret 0",
        &[0, 1, 2],
        "not read there before",
    );
    other(
        guarded,
        "0: if a < b 1 : 2
                    1: x = load a 16; ret x
                    2: ret 0",
        &[0, 1, 2],
        "not read there before",
    );
    let two = "0: store a 0 b; store b 4 a; x = load a 0; ret x";
    other(two, "0: store a 0 b; x = load a 0; ret x", &[0], "it returns");
    other(two, "0: store b 4 a; store a 0 b; x = load a 0; ret x", &[0], "");
    other(two, "0: x = load a 0; store a 0 b; store b 4 a; ret x", &[0], "it returns");
    other(two, "0: store a 0 b; store b 4 a; ret b", &[0], "it returns");
    other("0: ret a", "0: store a 0 b; ret a", &[0], "writes where nothing was written");
    other("0: store a 0 b; ret a", "0: ret a", &[0], "in the memory");
    // Not even what is there already.
    other(
        "0: if a < b 1 : 2
           1: x = load a 0; ret 0
           2: ret 0",
        "0: if a < b 1 : 2
           1: x = load a 0; ret 0
           2: x = load a 0; store a 0 x; ret 0",
        &[0, 1, 2],
        "",
    );
    // A call may have written.
    other("0: x = load a 0; y = call 3 a; z = load a 0; ret z", "0: x = load a 0; y = call 3 a; ret x", &[0], "it returns");
    // In a loop that goes on only for some numbers, and reads behind the test.
    other(
        LOOP,
        "0: q = load a 8; jump 1 0 0
                 1 i s: if i < b 2 : 3
                 2: o = shl i 3; p = add a o; x = load p 8; t = add s x; j = add i 1; jump 1 j t
                 3: ret s",
        &[0, 1, 2, 3],
        "not read there before",
    );
    // A division.
    other(
        "0: if b = 0 2 : 1
           1: x = div a b; ret x
           2: ret 0",
        "0: x = div a b; if b = 0 2 : 1
           1: ret x
           2: ret 0",
        &[0, 1, 2],
        "",
    );
}

#[test]
fn loops_have_as_many_turns() {
    // One less, one more, no end, another step, and what goes around is exchanged.
    let with = |from: &str, to: &str| {
        assert!(LOOP.contains(from));
        LOOP.replace(from, to)
    };
    for new in [
        with("jump 1 0 0", "jump 1 1 0"),
        with("if i < b", "if b < i"),
        with("2 : 3", "3 : 2"),
        with("if i < b 2 : 3", "jump 2"),
        with("add i 1", "add i 2"),
        with("jump 1 j t", "jump 1 t j"),
        with("jump 1 j t", "jump 1 j s"),
        with("jump 1 j t", "jump 3"),
        with("add s x", "sub s x"),
        with("ret s", "ret i"),
    ] {
        other(LOOP, &new, &[0, 1, 2, 3], "");
    }
    // A loop that does nothing that can be seen still ends, or does not.
    let ends = "0: jump 1 0
                1 i: j = add i 1; if j < b 1 j : 2
                2: ret a";
    other(
        ends,
        "0: jump 1 0
                 1 i: jump 1 i
                 2: ret a",
        &[0, 1, 2],
        "",
    );
    other(
        "0: jump 1
           1: jump 1",
        "0: ret a",
        &[0],
        "",
    );
}

#[test]
fn a_wrong_hint_does_not_make_it_right() {
    let old = graph(LOOP);
    let wrong = graph(
        "0: q = shl b 3; jump 1 0 0 a
         1 i s r: if i < b 2 : 3
         2: x = load r 8; t = add s x; j = add i 1; u = add r 16; jump 1 j t u
         3: ret s",
    );
    let right = graph(
        "0: q = shl b 3; jump 1 0 0 a
         1 i s r: if i < b 2 : 3
         2: x = load r 8; t = add s x; j = add i 1; u = add r 8; jump 1 j t u
         3: ret s",
    );
    // `r` is `a + i * 8`.
    let sum = |k: u64| (value("r"), Claim::Sum(vec![(super::Part::Old(value("a")), 1), (super::Part::Old(value("i")), k)], 0));
    let with = |claims| Said { claims, ..said(&[0, 1, 2, 3]) };
    check(&old, &right, &with(vec![sum(8)])).expect("the same");
    for claims in
        [vec![sum(8)], vec![sum(16)], vec![(value("r"), Claim::Same(value("a")))], vec![(value("r"), Claim::Same(value("s")))], vec![]]
    {
        check(&old, &wrong, &with(claims)).expect_err("it reads other words");
    }
    // What is said of a number is looked at on every way to it.
    let ranges = Said { ranges: vec![(value("i"), (0, 5))], ..said(&[0, 1, 2, 3]) };
    let shorter = graph(&LOOP.replace("if i < b 2 : 3", "if i < 6 4 : 3").replace("3: ret s", "3: ret s\n 4: if i < b 2 : 3"));
    check(&old, &shorter, &Said { was: vec![Was::Block(0), Was::Block(1), Was::Block(2), Was::Block(3), Was::Nothing], ..ranges.clone() })
        .expect_err("it stops after six turns");
}

/// That a number stays below something is wrong, and that it is not negative is right all the same.
#[test]
fn an_end_of_a_range_holds_without_the_other() {
    let old = graph(
        "0: jump 1 0 0
         1 i s: if i < b 2 : 3
         2: if i < 0 3 : 4
         3: ret s
         4: t = add s 2; j = add i 1; jump 1 j t",
    );
    let new = graph(
        "0: jump 1 0 0
         1 i s: if i < b 2 : 3
         2: t = add s 2; j = add i 1; jump 1 j t
         3: ret s",
    );
    let with = |ends| check(&old, &new, &Said { ranges: vec![(value("i"), ends)], ..said(&[0, 1, 2, 3]) });
    with((0, 5)).expect("it is never negative");
    with((i64::MIN, 5)).expect_err("nobody says that it is not negative");
}

#[test]
fn a_promise_that_is_broken_holds_for_nobody() {
    let main = || (graph("0: x = call 1 a b; ret x"), graph("0: x = call 1 a b; ret x"));
    // Function 1 takes for granted that `a` is no less than 0.
    let half = || (graph("0: if a < 0 1 : 2\n 1: ret 1\n 2: ret 2"), graph("0: ret 2"));
    let ends = vec![(0, i64::MAX), (i64::MIN, i64::MAX)];
    let told = |own| Said {
        own,
        was: vec![Was::Block(0)],
        params: if own == 1 { ends.clone() } else { vec![] },
        calls: if own == 0 { vec![(1, ends.clone(), vec![])] } else { vec![] },
        ..Said::default()
    };
    let (old, new) = main();
    let first = compare(old, new, told(0)).expect("the same");
    assert_eq!(first.broken, [Promise::Param(1, 0, super::End::Least)]);
    let (old, new) = half();
    let second = compare(old, new, told(1)).expect("the same for what it is told");
    let failed = settle(&mut [first, second.clone()], &[0], Workers(1)).expect_err("nobody keeps to it");
    assert_eq!(failed.iter().map(|f| f.0).collect::<Vec<_>>(), [1]);
    // One that does.
    let (old, new) = (graph("0: x = call 1 5 b; ret x"), graph("0: x = call 1 5 b; ret x"));
    let first = compare(old, new, told(0)).expect("the same");
    let sum = settle(&mut [first.clone(), second.clone()], &[0], Workers(1)).expect("all of them do");
    assert_eq!(sum.functions, 2);
    // Unless it is called from outside, too.
    settle(&mut [first, second], &[0, 1], Workers(1)).expect_err("others do not know of it");
}

/// Function 0 takes for granted that function 1 gives no number below 0, and function 1 was not asked whether that is so.
#[test]
fn a_promise_that_somebody_was_not_asked_for_holds_for_nobody() {
    let ends = vec![(0, i64::MAX)];
    let (old, new) = (graph("0: x = call 1 a; if x < 0 1 : 2\n 1: ret 1\n 2: ret 2"), graph("0: x = call 1 a; ret 2"));
    let told = Said { was: vec![Was::Block(0)], calls: vec![(1, vec![], ends.clone())], ..Said::default() };
    let first = compare(old, new, told).expect("the same for what it is told");
    let second = |gives: &str, results: &[super::Ends]| {
        let g = || graph(&format!("0: ret {gives}"));
        let told = Said { own: 1, was: vec![Was::Block(0)], results: results.to_vec(), ..Said::default() };
        compare(g(), g(), told).expect("the same")
    };
    settle(&mut [second("7", &ends), first.clone()], &[0], Workers(1)).expect("it gives a 7");
    settle(&mut [second("a", &ends), first.clone()], &[0], Workers(1)).expect_err("it gives anything");
    let mut all = [second("7", &[]), first.clone()];
    let failed = settle(&mut all, &[0], Workers(1)).expect_err("nobody has asked it");
    assert_eq!(failed.iter().map(|f| f.0).collect::<Vec<_>>(), [0]);
    // Function 0 is made again without that, and function 1 stays as it is.
    let again = || graph("0: x = call 1 a; if x < 0 1 : 2\n 1: ret 1\n 2: ret 2");
    all[1] = compare(again(), again(), said(&[0, 1, 2])).expect("the same");
    settle(&mut all, &[0], Workers(1)).expect("nobody takes anything for granted");
}

/// Function 1 is told something wrong of `b`, and gives to function 2 what it was rightly told of `a`: function 2 still knows that.
#[test]
fn a_promise_that_is_broken_takes_no_other_one_with_it() {
    let (both, first) = (vec![(0, i64::MAX), (0, i64::MAX)], vec![(0, i64::MAX)]);
    let calls = "0: if b < 0 1 : 2\n 1: ret 1\n 2: x = call 2 a; ret x";
    let all = [
        (0, "0: x = call 1 5 b; ret x", vec![], vec![(1, both.clone(), vec![])], &[0][..]),
        (1, calls, both, vec![(2, first.clone(), vec![])], &[0, 1, 2]),
        (2, "0: if a < 0 1 : 2\n 1: ret 1\n 2: ret 2", first, vec![], &[]),
    ];
    let mut all = all.map(|(own, text, params, calls, was)| {
        let new = if own == 2 { "0: ret 2" } else { text };
        let was = if own == 2 { said(&[0]) } else { said(was) };
        compare(graph(text), graph(new), Said { own, params, calls, ..was }).expect("the same for what it is told")
    });
    settle(&mut all, &[0], Workers(1)).expect("function 2 is only called with a 5");
}

/// Function 1 gives back what it gets, so it keeps its promise only if function 0 does. That is known at once. If what it gives back comes from
/// two ways, it is looked at once more with what it was told, but only if function 0 needs it.
#[test]
fn only_what_somebody_needs_is_looked_at_again() {
    let ends = vec![(0, i64::MAX)];
    let again = |given: &str, new: &str, one: bool| {
        let told = Said { calls: vec![(1, ends.clone(), ends.clone())], ..said(&[0]) };
        let old = format!("0: x = call 1 {given}; if x < 0 1 : 2\n 1: ret 1\n 2: ret 2");
        let first = if new.is_empty() {
            compare(graph(&old), graph(&old), Said { was: said(&[0, 1, 2]).was, ..told })
        } else {
            compare(graph(&old), graph(&format!("0: x = call 1 {given}; {new}")), told)
        };
        let ranges = if one { vec![] } else { vec![(value("p"), ends[0])] };
        let own = Said { own: 1, params: ends.clone(), results: ends.clone(), ranges, ..said(if one { &[0] } else { &[0, 1] }) };
        let gives = || graph(if one { "0: ret a" } else { "0: if a < b 1 a : 1 5\n 1 p: ret p" });
        let second = compare(gives(), gives(), own).expect("the same");
        settle(&mut [second, first.expect("the same for what it is told")], &[0], Workers(1)).map(|sum| sum.again)
    };
    for (one, more) in [(true, 0), (false, 1)] {
        assert_eq!(again("5", "", one).expect("nobody needs anything"), 0);
        assert_eq!(again("5", "ret 2", one).expect("it gives back a 5"), more);
        again("a", "ret 2", one).expect_err("it gives back anything");
    }
}

/// Of a function whose passes were told nothing it is said at once that it is another one: later, when what it was told turns out to be void, it
/// would be made again in the same way.
#[test]
fn passes_that_are_told_nothing_need_nothing() {
    let told = |untold| Said { params: vec![(0, i64::MAX)], untold, ..said(&[0]) };
    let with = |new: &str, untold| compare(graph("0: if a < 0 1 : 2\n 1: ret 1\n 2: ret 2"), graph(new), told(untold));
    with("0: ret 2", false).expect("the same for what it is told");
    with("0: ret 2", true).expect_err("the pass cannot know that");
    let same = "0: if a < 0 1 : 2\n 1: ret 1\n 2: ret 2";
    let was = |untold| Said { was: said(&[0, 1, 2]).was, ..told(untold) };
    compare(graph(same), graph(same), was(true)).expect("the same");
}

#[test]
fn a_call_that_was_said_to_write_nothing_writes_nothing() {
    let quiet = |text: &str| {
        let mut f = graph(text);
        f.blocks.iter_mut().flat_map(|b| &mut b.insts).for_each(|i| i.touches = Touches::default());
        f
    };
    // What was read in front of it is still there.
    let old = quiet("0: x = load a 0; y = call 1 a b; z = load a 0; ret z");
    let new = quiet("0: x = load a 0; y = call 1 a b; ret x");
    let first = compare(old, new, Said { was: vec![Was::Block(0)], ..Said::default() }).expect("the same if it is so");
    let of =
        |text: &str| compare(graph(text), graph(text), Said { own: 1, was: vec![Was::Block(0)], ..Said::default() }).expect("the same");
    settle(&mut [first.clone(), of("0: ret a")], &[0], Workers(1)).expect("it writes nothing");
    settle(&mut [first.clone(), of("0: store a 0 b; ret a")], &[0], Workers(1)).expect_err("it writes");
    settle(&mut [first], &[0], Workers(1)).expect_err("nobody knows what it does");
}

#[test]
fn the_same_blocks_are_compared_one_by_one() {
    let direct = |old: &str, new: &str| {
        let (old, new) = (graph(old), graph(new));
        direct::check(&old, &new, &Said::default(), [&Shape::of(&old), &Shape::of(&new)], u64::MAX)
    };
    assert_eq!(direct(LOOP, LOOP), Ok(direct::Kept::default()));
    // A constant in a register, a block on an edge, other numbers for the blocks.
    let made = "0: jump 2 0 0
                1: ret s
                2 i s: if i < b 3 : 4
                3: k = copy 8; o = shl i 3; p = add a o; x = load p 8; t = add s x; j = add i 1; jump 2 j t
                4: jump 1";
    assert_eq!(direct(LOOP, made), Ok(direct::Kept::default()));
    // The block on an edge has what the edge gave, also if another block of the old graph does as little.
    let choice = "0: if a < b 1 : 2 a
                  1: jump 2 b
                  2 x: ret x";
    let (old, new) = (graph(choice), graph("0: if a < b 1 : 3\n 1: jump 2 b\n 2 x: ret x\n 3: jump 2 a"));
    let was = |last| Said { was: vec![Was::Block(0), Was::Block(1), Was::Block(2), last], ..Said::default() };
    let shapes = [&Shape::of(&old), &Shape::of(&new)];
    for said in [was(Was::Before(2)), was(Was::Nothing), Said::default()] {
        assert_eq!(direct::check(&old, &new, &said, shapes, u64::MAX), Ok(direct::Kept::default()));
    }
    direct(choice, "0: if a < b 1 : 3\n 1: jump 2 b\n 2 x: ret x\n 3: jump 2 b").expect_err("the edge gives something else");
    direct(choice, "0: if a < b 1 : 3\n 1: jump 2 b\n 2 x: ret x\n 3: store a 0 b; jump 2 a").expect_err("it writes");
    direct(choice, "0: if a < b 1 : 3\n 1: jump 2 b\n 2 x: ret x\n 3: jump 3").expect_err("it never ends");
    // A sum that ends the program if it does not fit, and is needed.
    let sum = "0: x = fits a b; jump 1\n 1: ret x";
    assert_eq!(direct(sum, sum), Ok(direct::Kept::default()));
    direct(sum, "0: x = add a b; jump 1\n 1: ret x").expect_err("it has to fit");
    direct(sum, "0: x = fits a a; jump 1\n 1: ret x").expect_err("another sum");
    // A value of another block that has the same name, and is not the same.
    direct(LOOP, &made.replace("0: jump 2 0 0", "0: s = add a 1; jump 2 0 0")).expect_err("two values have a name");
    let two = "0: x = add a b; jump 1\n 1: ret x";
    direct(two, "0: x = add a 1; jump 1\n 1: ret x").expect_err("another sum");
    direct(two, "0: jump 1\n 1: x = add a b; ret x").expect_err("it is made in another block");
    direct(two, "0: x = add a b; jump 1\n 1: y = load a 0; ret x").expect_err("it reads");
    direct(two, "0: x = add a b; jump 1\n 1: jump 1").expect_err("it never ends");
    direct("0: jump 1\n 1: jump 1", "0: jump 1\n 1: ret a").expect_err("it ends");
}

/// The inner loop has two turns, and is gone.
#[test]
fn a_loop_whose_turns_are_all_written_out() {
    let old = graph(
        "0: jump 1 0 0
         1 i s: if i < b 2 0 s : 4
         2 k t: if k < 2 3 : 5
         3: u = add t a; l = add k 1; jump 2 l u
         4: ret s
         5: j = add i 1; jump 1 j t",
    );
    let new = |last: &str| {
        graph(&format!(
            "0: if 0 < b 1 : 4 0
             1: jump 2 0 0
             2 i s: u = add s a; v = add u a; j = add i 1; if j < b 3 : 4 {last}
             3: jump 2 j {last}
             4 z: ret z"
        ))
    };
    let said = |was: Was| Said {
        was: vec![Was::Block(0), was, was, Was::Nothing, Was::Block(4)],
        claims: ["i", "s"].map(|v| (value(v), Claim::Same(value(v)))).into_iter().chain([(value("z"), Claim::Same(value("s")))]).collect(),
        ..said(&[])
    };
    check(&old, &new("v"), &said(Was::Entry(2))).expect("the same");
    // One turn less, whatever is said.
    for was in [Was::Entry(2), Was::Before(2), Was::Block(2), Was::Block(1), Was::Nothing] {
        check(&old, &new("u"), &said(was)).expect_err("the inner loop has two turns");
    }
}

/// The last word that is not 0. The first one never is, so the way on which there is none is never taken.
#[test]
fn a_way_that_no_run_takes() {
    let old = "0: store a 8 5; store a 16 0; jump 1 2
               1 i: if 0 < i 2 : 3 0
               2: o = shl i 3; p = add a o; x = load p 0; j = add i -1; if x = 0 1 j : 3 i
               3 z: ret z";
    let new = |first: &str| {
        old.replace("store a 8 5", first).replace(
            "1 i: if 0 < i 2 : 3 0
               2: o = shl i 3; p = add a o; x = load p 0; j = add i -1; if x = 0 1 j : 3 i",
            "1 i: o = shl i 3; p = add a o; x = load p 0; if x = 0 2 : 3 i
               2: j = add i -1; if 0 < j 1 j : 3 0",
        )
    };
    let was = Said { was: vec![Was::Block(0), Was::Block(2), Was::Block(1), Was::Block(3)], ..said(&[]) };
    let was = Said { claims: vec![(value("i"), Claim::Same(value("i")))], ..was };
    check(&graph(old), &graph(&new("store a 8 5")), &was).expect("the same");
    check(&graph(old), &graph(&new("store a 8 5").replace("3 0", "3 7")), &was).expect("nobody sees the 7");
    let zero = old.replace("store a 8 5", "store a 8 b");
    check(&graph(&zero), &graph(&new("store a 8 b").replace("3 0", "3 7")), &was).expect_err("it is seen if that word is 0");
}

/// A parameter that has 32 bits instead of 64: made longer again it is what it was only if nothing was lost on any way.
#[test]
fn a_short_parameter_has_all_of_its_value() {
    let old = |other: &str| {
        graph(&format!(
            "0 a b: c = short a; d = long c; e = short b; f = long e; if a < b 1 d : 1 {other}
             1 p: q = add p 1; if a < q 1 d : 2
             2: ret p"
        ))
    };
    let new = graph(
        "0 a b: c = short a; e = short b; if a < b 1 c : 1 e
         1 x: y = long x; q = add y 1; if a < q 1 c : 2
         2: ret y",
    );
    let said = Said { claims: vec![(value("x"), Claim::Short(value("p")))], ..said(&[0, 1, 2]) };
    assert!(check(&old("f"), &new, &said).is_ok());
    assert!(check(&old("b"), &new, &said).is_err());
    // And if it is not said, it is not known.
    let nothing = Said { claims: Vec::new(), ..said.clone() };
    assert!(check(&old("b"), &new, &nothing).is_err());
}

/// The same if it stands for a value that each turn of the loop computes in front of the place where the new one begins: that it has 32 bits is known
/// of its name, and not of how it is made.
#[test]
fn a_short_parameter_for_what_a_loop_computes() {
    let old = |other: &str| {
        graph(&format!(
            "0 a b: c = short a; d = long c; e = short b; f = long e; if a < b 1 d : 1 {other}
             1 p: v = copy p; jump 2
             2: q = add v 1; if a < q 1 d : 3
             3: ret v"
        ))
    };
    let new = graph(
        "0 a b: c = short a; e = short b; if a < b 1 c : 1 e
         1 x: y = long x; q = add y 1; if a < q 1 c : 2
         2: ret y",
    );
    let said = Said { claims: vec![(value("x"), Claim::Short(value("v")))], ..said(&[0, 2, 3]) };
    check(&old("f"), &new, &said).expect("it is the same");
    check(&old("b"), &new, &said).expect_err("something is lost on one way");
    check(&old("d"), &new, &said).expect_err("it is another one on one way");
}

#[test]
fn a_loop_with_two_entrances_has_as_many_turns() {
    let old = "0: jump 1 0
               1 i: if i < b 2 : 3
               2: if a < b 4 : 5
               3: ret a
               4: jump 6
               5: jump 6
               6: j = add i 1; jump 1 j";
    other(old, &old.replace("6: j = add i 1; jump 1 j", "6: j = add i 1; jump 5"), &[0, 1, 2, 3, 4, 5, 6], "");
    other(old, &old.replace("6: j = add i 1; jump 1 j", "6: j = add i 1; jump 4"), &[0, 1, 2, 3, 4, 5, 6], "");
}

/// A loop whose turns begin in either of two blocks is followed if it stays as it is.
#[test]
fn a_loop_with_two_entrances_that_stays_is_followed() {
    let old = "0: if a < b 1 a : 2 b
               1 i: x = call 3 i b; j = add i 1; if j < b 2 j : 3
               2 k: y = call 4 k b; l = add k 2; if l < b 1 l : 3
               3: ret a";
    let all = [0, 1, 2, 3];
    same(old, old, &all);
    same(old, &old.replace("l = add k 2", "m = add k 1; l = add m 1"), &all);
    // It is entered in the other block, a turn has one call less, and it goes on from the wrong one.
    other(old, &old.replace("if a < b 1 a : 2 b", "if a < b 2 a : 1 b"), &all, "");
    other(old, &old.replace("y = call 4 k b; l", "l"), &all, "");
    other(old, &old.replace("if l < b 1 l", "if l < b 2 l"), &all, "");
    other(old, &old.replace("if j < b 2 j", "if j < b 1 j"), &all, "");
}

/// One that says of itself that it goes on behind a value of the old graph stays there for ever, while the old one went on.
#[test]
fn a_block_that_goes_on_within_another_one_has_no_turns_of_its_own() {
    let (old, new) = (graph("0: x = add a 1; ret x"), graph("0: x = add a 1; jump 1\n 1: jump 1"));
    check(&old, &new, &Said { was: vec![Was::Block(0), Was::Behind(value("x"))], ..Said::default() }).expect_err("it has no end");
    // Nor with something in it that the old one did once, or not at all.
    for i in ["y = add a 2", "y = load a 0", "y = call 3 a"] {
        let new = graph(&format!("0: x = add a 1; jump 1\n 1: {i}; jump 1"));
        check(&old, &new, &Said { was: vec![Was::Block(0), Was::Behind(value("x"))], ..Said::default() }).expect_err("it has no end");
    }
    // One that is left, and that goes around as often as it did.
    let new = graph("0: x = add a 1; jump 1\n 1: ret x");
    check(&old, &new, &Said { was: vec![Was::Block(0), Was::Behind(value("x"))], ..Said::default() }).expect("the same");
}

/// What a store needs so that its place is there is looked at before it in the new graph, too.
#[test]
fn a_store_stays_behind_what_was_asked_for_it() {
    let asked = "0: if a < b 1 : 2
                 1: store a 0 b; ret a
                 2: exit b";
    same(asked, asked, &[0, 1, 2]);
    other(
        asked,
        "0: store a 0 b; if a < b 1 : 2
         1: ret a
         2: exit b",
        &[0, 1, 2],
        "",
    );
    let fits = "0: fits a b; store a 0 b; ret a";
    same(fits, fits, &[0]);
    other(fits, "0: store a 0 b; fits a b; ret a", &[0], "");
    // The second of two to one place may go in front.
    same("0: store a 0 7; fits a b; store a 0 b; ret a", "0: store a 0 b; fits a b; ret a", &[0]);
    other("0: store a 0 7; fits a b; store a 8 b; ret a", "0: store a 8 b; fits a b; store a 0 7; ret a", &[0], "");
    // A call may not come back.
    other("0: x = call 3 a; store a 0 b; ret a", "0: store a 0 b; x = call 3 a; ret a", &[0], "");
}

/// What the numbers in a loop are at its end is not what they were at its start.
#[test]
fn the_values_behind_a_loop_are_those_of_its_last_turn() {
    let old = "0: jump 1 a
               1 i: j = add i 1; if j < b 1 j : 2
               2: if i < 5 3 : 4
               3: jump 5 i
               4: jump 5 7
               5 x: ret x";
    same(old, old, &[0, 1, 2, 3, 4, 5]);
    for new in ["0: if a < 5 1 : 2\n 1: ret a\n 2: ret 7", "0: ret a"] {
        for was in [[0, 3, 4], [0, 99, 99], [0, 2, 5]] {
            other(old, new, &was[..graph(new).blocks.len()], "");
        }
    }
}

/// A way out of a loop from its first turn, and one from its second, which leads through the start of the loop again.
#[test]
fn a_way_out_that_goes_around_once_more_has_other_values() {
    let old = "0: jump 1 0
               1 i: if i < 1 2 : 3
               2: if a < b 3 : 4
               3: ret i
               4: j = add i 1; jump 1 j";
    same(old, old, &[0, 1, 2, 3, 4]);
    same(old, "0: if a < b 1 : 2\n 1: ret 0\n 2: ret 1", &[0, 3, 3]);
    for (new, was) in
        [("0: ret 0", [0].as_slice()), ("0: jump 1\n 1: ret 0", &[0, 3]), ("0: if a < b 1 : 2\n 1: ret 0\n 2: ret 0", &[0, 3, 3])]
    {
        other(old, new, was, "");
    }
}

/// The remainder of a length is asked for, and after that the length turns out not to be negative: then the answer says which half is read.
#[test]
fn what_was_loaded_meanwhile_says_which_way_it_goes() {
    let old = "0: m = load a 0; x = call 3 m; n = load a 0; h = div n 2; d = mul h -2; r = add n d; if r = 1 1 : 2
               1: o = shl h 3; p = add a o; v = load p 16; jump 3 v
               2: jump 3 0
               3 w: if w = 7 4 : 5
               4: ret 1
               5: ret w";
    let new = "0: m = load a 0; x = call 3 m; n = load a 0; h = div n 2; d = mul h -2; r = add n d; if r = 1 1 : 2
               1: o = shl h 3; p = add a o; v = load p 16; if v = 7 3 : 4 v
               2: jump 4 0
               3: ret 1
               4 w: ret w";
    let was = Said { loads: vec![(value("n"), (0, 1 << 40))], ..said(&[0, 1, 2, 4, 5]) };
    let was = Said { claims: vec![(value("w"), Claim::Same(value("w")))], ..was };
    check(&graph(old), &graph(new), &was).expect("the same");
    check(&graph(old), &graph(&new.replace("load p 16", "load p 24")), &was).expect_err("another element");
}

/// What is no graph, or uses what was never computed, is refused here and not followed for ever.
#[test]
fn a_graph_that_is_none_is_refused() {
    let fine = graph("0: ret a");
    for (text, why) in [
        ("0: x = add a 1; jump 0", "its first block"),
        ("0: ret x", "not there on all ways"),
        ("0: x = add y 1; y = add a 1; ret x", "not there on all ways"),
        ("0: if a < b 1 : 2\n 1: x = add a 1; jump 3\n 2: jump 3\n 3: ret x", "not there on all ways"),
        ("0: x = add a 1; x = add a 2; ret x", "defined twice"),
        ("0: jump 1 a\n 1: ret a", "another number of values"),
        ("0: jump 7", "no graph"),
        ("0 x: ret 0", "to its first block"),
        ("0 x: store a 0 x; ret 0", "to its first block"),
    ] {
        let wrong = graph(text);
        for (old, new) in [(&wrong, &wrong), (&fine, &wrong), (&wrong, &fine)] {
            let d = compare(old.clone(), new.clone(), said(&[0])).expect_err(text);
            assert!(d.message.contains(why), "{text}: {}", d.message);
            assert!(!d.unfinished);
        }
    }
}

/// A division of 128 bits traps, or gives anything, unless the upper half is below the divisor.
#[test]
fn a_wide_division_stays_behind_its_question() {
    let divide = |f: &mut Function, b: usize| {
        let args = ["a", "a", "b"];
        f.blocks[b].insts.push(Inst { meaning: Meaning::DivideWide, ..inst(Does::Compute, &args, &["x"]) });
    };
    let (mut old, mut new) = (graph("0: if a < b 1 : 2\n 1: ret x\n 2: ret 0"), graph("0: if a < b 1 : 2\n 1: ret x\n 2: ret 0"));
    for f in [&mut old, &mut new] {
        let End::Branch { test: Some(test), .. } = &mut f.blocks[0].end else { panic!("a branch") };
        test.is = Is::Below;
    }
    let mut early = new.clone();
    [(&mut old, 1), (&mut new, 1), (&mut early, 0)].into_iter().for_each(|(f, b)| divide(f, b));
    check(&old, &new, &said(&[0, 1, 2])).expect("the same");
    check(&old, &early, &said(&[0, 1, 2])).expect_err("the upper half may be too large");
}

/// A shift to the left by `k` and one to the right by `-k` are a rotation only if they are put together bit by bit: for 0 their sum is `2 * x`.
#[test]
fn a_rotation_by_a_variable_is_no_sum() {
    let two = |op: Whole, k: &str| {
        let shift = |op, by: &str, to: &str| Inst { meaning: Meaning::Whole(op), ..inst(Does::Compute, &["a", by], &[to]) };
        let mut f = graph("0: ret z");
        let less = Inst { meaning: Meaning::Whole(Whole::Sub), ..inst(Does::Compute, &["0", k], &["d"]) };
        let sum = Inst { meaning: Meaning::Whole(op), ..inst(Does::Compute, &["x", "y"], &["z"]) };
        f.blocks[0].insts = vec![less, shift(Whole::Shl, k, "x"), shift(Whole::ShrU, "d", "y"), sum];
        f
    };
    let turn = |k: &str| {
        let mut f = graph("0: ret z");
        f.blocks[0].insts = vec![Inst { meaning: Meaning::Whole(Whole::Rotate), ..inst(Does::Compute, &["a", k], &["z"]) }];
        f
    };
    check(&two(Whole::Or, "b"), &turn("b"), &said(&[0])).expect("the same");
    check(&two(Whole::Add, "b"), &turn("b"), &said(&[0])).expect_err("not for 0");
    check(&two(Whole::Add, "5"), &turn("5"), &said(&[0])).expect("the same");
}

/// A fault of the checker ends no build where it is used. Where it is tested it does.
#[test]
fn a_checker_that_stops_has_not_finished() {
    let found = super::always_caught(|| -> Result<(), super::Difference> { panic!("this is what the test is for") });
    assert!(found.expect_err("it stopped").unfinished);
    assert!(super::always_caught(|| Ok(5)) == Ok(5));
}

/// A function of which nothing is known keeps nothing, and the others may take nothing of it for granted.
#[test]
fn what_is_not_compared_keeps_no_promise() {
    let ends = vec![(0, i64::MAX)];
    let told = |own: u32| Said {
        own,
        was: vec![Was::Block(0)],
        results: if own == 1 { ends.clone() } else { vec![] },
        calls: if own == 0 { vec![(1, vec![], ends.clone())] } else { vec![] },
        ..Said::default()
    };
    let (old, new) = (graph("0: x = call 1 a; if x < 0 1 : 2\n 1: ret 1\n 2: ret 2"), graph("0: x = call 1 a; ret 2"));
    let first = compare(old, new, told(0)).expect("the same for what it is told");
    let one = graph("0: ret 7");
    let known = compare(one.clone(), one.clone(), told(1)).expect("the same");
    settle(&mut [first.clone(), known], &[0], Workers(1)).expect("it gives 7");
    let failed = settle(&mut [first.clone(), super::unknown(&one, &told(1))], &[0], Workers(1)).expect_err("nobody knows what it gives");
    assert_eq!(failed.iter().map(|f| f.0).collect::<Vec<_>>(), [0]);
    let same = graph("0: x = call 1 a; if x < 0 1 : 2\n 1: ret 1\n 2: ret 2");
    let needs_nothing =
        compare(same.clone(), same, Said { was: vec![Was::Block(0), Was::Block(1), Was::Block(2)], ..told(0) }).expect("the same");
    let sum = settle(&mut [needs_nothing, super::unknown(&one, &told(1))], &[0], Workers(1)).expect("it does not matter");
    assert_eq!((sum.functions, sum.unknown), (1, 1));
}

/// All numbers go on by the last edge that have none, so with one edge there is one way.
#[test]
fn a_switch_with_one_edge_is_a_jump() {
    let to = |n| format!("0: switch a 1\n 1: ret {n}");
    same(&to(1), &to(1), &[0, 1]);
    same("0: jump 1\n 1: ret 1", &to(1), &[0, 1]);
    same(&to(1), "0: jump 1\n 1: ret 1", &[0, 1]);
    for old in ["0: ret 1", "0: jump 1\n 1: ret 1", &to(1)] {
        other(old, &to(2), &[0, 1], "");
        other(old, "0: switch a 1\n 1: store a 0 b; ret 1", &[0, 1], "");
        other(old, "0: switch a 1\n 1: jump 1", &[0, 1], "");
    }
    // Each of several edges is a way, too.
    let many = |x, y, z| format!("0: switch a 1 2 3\n 1: ret {x}\n 2: ret {y}\n 3: ret {z}");
    same(&many(7, 8, 9), &many(7, 8, 9), &[0, 1, 2, 3]);
    for new in [many(6, 8, 9), many(7, 6, 9), many(7, 8, 6)] {
        other(&many(7, 8, 9), &new, &[0, 1, 2, 3], "");
    }
}

/// Values of the same name that have another number of words are not the same.
#[test]
fn what_both_have_has_the_same_size() {
    for (text, v) in [("0: ret a", "a"), ("0: x = call 3 a; ret x", "x"), ("0: x = call 3 a; jump 1 x\n 1 y: ret y", "x")] {
        let (old, mut new) = (graph(text), graph(text));
        same(text, text, &[0, 1][..old.blocks.len()]);
        new.words[value(v) as usize] = 2;
        for (old, new) in [(&old, &new), (&new, &old)] {
            check(old, new, &said(&[0, 1][..old.blocks.len()])).expect_err("one of them is larger");
            direct::check(old, new, &Said::default(), [&Shape::of(old), &Shape::of(new)], u64::MAX).expect_err("one of them is larger");
        }
    }
    let (old, mut new) = (graph("0: x = call 3 a; ret a"), graph("0: x = call 3 a; ret a"));
    new.blocks[0].insts[0].results = [value("x"), value("y")].into_iter().collect();
    check(&old, &new, &said(&[0])).expect_err("it gives two results");
}

/// A check may be in front of a branch if each way that needs it has it next.
#[test]
fn a_check_goes_in_front_of_a_branch() {
    let old = |one: &str, other: &str| format!("0: c = add b 0; if c = 0 1 : 2\n 1: {one}; jump 3\n 2: {other}; jump 3\n 3: ret a");
    let new = "0: c = add b 0; fits a b; if c = 0 1 : 2\n 1: jump 3\n 2: jump 3\n 3: ret a";
    let was = [0, 1, 2, 3];
    // `a + 0` always fits.
    same(&old("d = add a 1", "fits a b"), new, &was);
    same(&old("fits a b", "fits a b"), new, &was);
    same(&old("d = call 3 a", "fits a b"), &new.replace("1: jump", "1: d = call 3 a; jump"), &was);
    // Nobody asked, or asked for something else, or something came before that.
    for (one, two) in [("d = add a 1", "d = add a 1"), ("d = add a 1", "fits a 1"), ("d = add a 1", "d = call 3 a; fits a b")] {
        other(&old(one, two), new, &was, "");
    }
    other(&old("d = add a 1", "d = call 3 a; fits a b"), &new.replace("2: jump", "2: d = call 3 a; jump"), &was, "");
    // The way that does not ask does not say that it fits.
    other(&old("d = add a 1", "fits a b").replace("c = 0", "c = 1"), &new.replace("c = 0", "c = 1"), &was, "");
    // The one that asks goes around for ever first.
    other(
        "0: if b = 0 1 : 2\n 1: ret a\n 2: if a < b 2 : 3\n 3: fits a b; ret a",
        "0: fits a b; if b = 0 1 : 2\n 1: ret a\n 2: if a < b 2 : 3\n 3: ret a",
        &was,
        "",
    );
}

/// What cannot be equal behind a comparison.
#[test]
fn of_two_that_are_less_the_difference_is_not_zero() {
    let old = |c| format!("0: if a < b 1 : 2\n 1: c = {c}; if c = 0 2 : 3\n 2: ret 0\n 3: ret 1");
    let new = "0: if a < b 1 : 2\n 1: ret 1\n 2: ret 0";
    same(&old("sub b a"), new, &[0, 3, 2]);
    same(&old("sub a b"), new, &[0, 3, 2]);
    // Where both lie says how far the one is above the other one, and only that it is above says that it is not the same.
    let old = "0: if 0 < a 1 : 3\n 1: if a < b 2 : 3\n 2: c = sub b a; if c = 0 3 : 4\n 3: ret 0\n 4: ret 1";
    let new = "0: if 0 < a 1 : 3\n 1: if a < b 2 : 3\n 2: ret 1\n 3: ret 0";
    same(old, new, &[0, 1, 4, 3]);
    other(&old.replace("a < b", "a < 9"), &new.replace("a < b", "a < 9"), &[0, 1, 4, 3], "");
    let old = |c| format!("0: if a < b 1 : 2\n 1: c = {c}; if c = 0 2 : 3\n 2: ret 0\n 3: ret 1");
    let new = "0: if a < b 1 : 2\n 1: ret 1\n 2: ret 0";
    other(&old("add a b"), new, &[0, 3, 2], "");
    other(&old("sub b a").replace("c = 0", "c = 1"), new, &[0, 3, 2], "");
}

/// A table of ways without a question whether the number has one: only where the graph as it was had none either, or where it is known.
#[test]
fn a_table_may_take_for_granted_only_what_is_known() {
    let ways = "1: ret 1\n 2: ret 2\n 3: ret 3";
    let all = |first: &str| format!("0: {first}\n {ways}");
    let was = [0, 1, 2, 3];
    same(&all("exact a 1 2 3"), &all("exact a 1 2 3"), &was);
    same(&all("exact a 1 2 3"), &all("switch a 1 2 3"), &was);
    other(&all("switch a 1 2 3"), &all("exact a 1 2 3"), &was, "takes for granted");
    // With fewer ways, and of another number.
    other(&all("exact a 1 2 3 3"), &all("exact a 1 2 3"), &was, "takes for granted");
    other(&all("exact a 1 1 1"), &all("exact b 1 1 1"), &was, "takes for granted");
    other("0: switch a 1\n 1: ret 1", "0: exact a 1\n 1: ret 1", &[0, 1], "takes for granted");
    // The same number in other words, and a call may not come back.
    same(&all("c = add a 0; exact c 1 2 3"), &all("exact a 1 2 3"), &was);
    let called = |end: &str| format!("0: {end}\n 1: x = call 3 a; exact a 2 3\n 2: ret 1\n 3: ret 2");
    same(&called("jump 1"), &called("jump 1"), &[0, 1, 2, 3]);
    other(&called("jump 1"), "0: exact a 1 1\n 1: x = call 3 a; switch a 2 3\n 2: ret 1\n 3: ret 2", &[0, 1, 2, 3], "takes for granted");
    // Only one of two ways says it.
    let one = "0: if b < 0 1 : 2\n 1: exact a 3 3\n 2: jump 3\n 3: switch a 4 5\n 4: ret 1\n 5: ret 2";
    other(one, &one.replace("3: switch", "3: exact"), &[0, 1, 2, 3, 4, 5], "takes for granted");
    // A question in front of it says it.
    let asked = |n: i32, how: &str| format!("0: if a < 0 5 : 1\n 1: if a < {n} 2 : 5\n 2: {how} a 3 4\n 3: ret 1\n 4: ret 2\n 5: ret 3");
    let was = [0, 1, 2, 3, 4, 5];
    same(&asked(2, "switch"), &asked(2, "exact"), &was);
    other(&asked(3, "switch"), &asked(3, "exact"), &was, "takes for granted");
}

/// What a branch says of its own outcome is so.
#[test]
fn what_is_known_of_a_branch_is_so() {
    let with = |a: &str, says: Option<bool>| {
        let mut f = graph(&format!("0: if {a} < 5 1 : 2\n 1: ret 1\n 2: ret 2"));
        let End::Branch { known, .. } = &mut f.blocks[0].end else { panic!("it ends in a branch") };
        *known = says;
        f
    };
    for (a, holds) in [("3", Some(true)), ("7", Some(false)), ("a", None)] {
        let old = with(a, holds);
        for says in [None, Some(true), Some(false)] {
            let new = with(a, says);
            let good = says.is_none() || says == holds;
            assert_eq!(check(&old, &new, &said(&[0, 1, 2])).is_ok(), good, "{a} {says:?}");
            let direct = direct::check(&old, &new, &Said::default(), [&Shape::of(&old), &Shape::of(&new)], u64::MAX);
            assert_eq!(direct.is_ok(), good, "{a} {says:?}");
        }
    }
}

fn claimed(old: &str, new: &str, claims: &[(&str, &str)]) -> Result<(), super::Difference> {
    let (old, new) = (graph(old), graph(new));
    let claims = claims.iter().map(|(q, v)| (value(q), Claim::Same(value(v)))).collect();
    let was = (0..new.blocks.len() as u32).map(Was::Block).collect();
    check(&old, &new, &Said { was, claims, ..Said::default() })
}

/// A parameter that is said to be a value from in front of a loop is that value on the ways that come later, too, and not what the first way had.
#[test]
fn a_loop_with_two_entrances_is_told_what_is_passed_to_it() {
    // The graph as it was calls with 5 each time, and the new one with `a`, which is 5 only on the way from block 0.
    let old = "0: if a = 5 1 : 2
               1: x = call 3 5; if x < b 2 : 3
               2: z = call 4 a; if z < b 1 : 3
               3: ret a";
    let new = "0: if a = 5 1 5 : 2
               1 q: x = call 3 q; if x < b 2 : 3
               2: z = call 4 a; if z < b 1 a : 3
               3: ret a";
    claimed(old, new, &[("q", "a")]).expect_err("it calls with something else");
    claimed(&old.replace("call 3 5", "call 3 a"), new, &[("q", "a")]).expect("it is the same");
    // The one counts `w`, and the other has what it was at first.
    let old = "0: if a < b 1 : 4
               1: if a = 5 2 : 3
               2: jump 5 5
               3: jump 5 a
               4: jump 6 0
               5 w: x = call 3 w; c = add w 1; if x < b 6 c : 7
               6 v: z = call 4 v; if z < b 5 v : 7
               7: ret a";
    let new = "0: if a < b 1 : 4
               1: if a = 5 2 : 3
               2: jump 5 5 5
               3: jump 5 a a
               4: jump 6 0
               5 w q: x = call 3 q; c = add w 1; if x < b 6 c : 7
               6 v: z = call 4 v; if z < b 5 v a : 7
               7: ret a";
    claimed(old, new, &[("q", "a")]).expect_err("it calls with something else");
    claimed(&old.replace("call 3 w", "call 3 a"), new, &[("q", "a")]).expect("it is the same");
}

/// What a block gives is another value if it is there twice, and the blocks behind the second one may not take that of the first one.
#[test]
fn a_block_that_is_there_twice_gives_two_values() {
    let old = "0: jump 1
               1: x = call 3 a; jump 2
               2: if x < b 1 : 3
               3: ret x";
    let new = |last: &str| {
        format!(
            "0: jump 1
             1: x = call 3 a; jump 2
             2: if x < b 4 : 3
             3: ret x
             4: w = call 3 a; jump 5
             5: if {last} < b 4 : 6
             6: ret {last}"
        )
    };
    let was = [0, 1, 2, 3, 1, 2, 3];
    other(old, &new("x"), &was, "");
    same(old, &new("w"), &was);
}

/// What was seen to be wrong is so, whoever has seen it, if only one of both comes to an end.
#[test]
fn what_was_seen_to_be_wrong_is_never_unknown() {
    let (one, two) = (graph("0: ret 1"), graph("0: ret 2"));
    let by = |new, of: fn(&super::Both, super::Compared, u64) -> Result<super::Found, super::Difference>| {
        super::compared_by(&one, new, &said(&[0]), false, of).map(|_| ()).map_err(|d| d.unfinished)
    };
    // The first one did not finish, or stopped with a fault.
    assert_eq!(by(&two, |_, _, _| Err(super::Difference::unfinished("it takes too long"))), Err(false));
    assert_eq!(by(&two, |_, _, _| super::always_caught(|| panic!("this is what the test is for"))), Err(false));
    assert_eq!(by(&one, |_, _, _| super::always_caught(|| panic!("this is what the test is for"))), Ok(()));
    // None of both finished.
    let shapes = [&Shape::of(&one), &Shape::of(&two)];
    let tired = direct::check(&graph("0: c = add a b; ret c"), &graph("0: c = add a b; ret a"), &Said::default(), shapes, 0);
    assert_eq!(tired.map(|_| ()).map_err(|d| d.unfinished), Err(true));
}

/// A pass may say of a parameter what the way back gives it, in a value that is not there on the first way: then it is meant of the parameter that
/// gets this value.
#[test]
fn a_claim_about_what_the_way_back_passes_is_one_about_a_parameter() {
    let old = "0: jump 1 a
               1 i: x = load i 8; store b 0 x; j = add i 16; if x < b 1 j : 2
               2: ret a";
    let new = "0: y = load a 8; jump 1 a y
               1 i q: store b 0 q; j = add i 16; if q < b 3 : 2
               2: ret a
               3: z = load j 8; jump 1 j z";
    let with = |new: &str, v: &str, k: u64| {
        let claims = vec![(value("q"), Claim::Load(vec![(super::Part::Old(value(v)), 1)], k, 8))];
        let was = vec![Was::Block(0), Was::Block(1), Was::Block(2), Was::Nothing];
        check(&graph(old), &graph(new), &Said { was, claims, ..Said::default() })
    };
    with(new, "i", 8).expect("it is the same");
    with(new, "j", 8).expect("it is the same in other words");
    for (from, to) in [("load a 8", "load a 16"), ("load j 8", "load j 16"), ("load j 8", "load i 8")] {
        for v in ["i", "j", "a", "b"] {
            with(&new.replace(from, to), v, 8).expect_err("it loads something else");
        }
    }
}

/// Where two ways meet, a word of the memory that both have left the same is known, also if each has it somewhere else.
#[test]
fn a_word_that_both_ways_have_written_is_known_behind_them() {
    let old = |stored: &str, one: &str| {
        format!(
            "0: if a < b 1 : 2
             1: store a 8 {one}; jump 3 a
             2: x = call 3 b; store x 8 {stored}; jump 3 x
             3 p: y = load p 8; store b 16 y; ret p"
        )
    };
    let new = |stored: &str, one: &str, what: &str| old(stored, one).replace("y = load p 8; store b 16 y", &format!("store b 16 {what}"));
    let was = [0, 1, 2, 3];
    same(&old("7", "7"), &new("7", "7", "7"), &was);
    same(&old("b", "b"), &new("b", "b", "b"), &was);
    // The parameter itself.
    same(&old("x", "a"), &new("x", "a", "p"), &was);
    for (one, two, what) in [("7", "8", "7"), ("7", "8", "8"), ("x", "b", "p"), ("b", "a", "p"), ("b", "a", "b")] {
        other(&old(one, two), &new(one, two, what), &was, "");
    }
    // Somewhere else on one of the ways, or written again behind it.
    let old = old("7", "7");
    for (from, to) in [("store a 8", "store a 16"), ("store x 8 7;", "store x 8 7; store b 8 9;"), ("3 p: ", "3 p: store b 0 9; ")] {
        let old = old.replace(from, to);
        other(&old, &old.replace("y = load p 8; store b 16 y", "store b 16 7"), &was, "");
    }
}

/// A parameter with the name of a value that the old graph has made in its block is that value, on ways that pass it in other words.
#[test]
fn what_is_passed_on_within_a_block_is_what_was_made_there() {
    let old = "0: x = add a 1; store b 0 x; ret x";
    let new = "0: if a = 5 1 : 2\n 1: jump 3 6\n 2: c = add a 1; jump 3 c\n 3 x: store b 0 x; ret x";
    let with = |new: &str| {
        let was = vec![Was::Block(0), Was::Nothing, Was::Nothing, Was::Behind(value("x"))];
        check(&graph(old), &graph(new), &Said { was, ..Said::default() })
    };
    with(new).expect("it is the same");
    for (from, to) in [("jump 3 6", "jump 3 5"), ("a = 5", "a = 6"), ("add a 1; jump", "add a 2; jump"), ("jump 3 c", "jump 3 a")] {
        with(&new.replace(from, to)).expect_err("it stores something else");
    }
}

/// A word that was read in front of two ways, of which one writes somewhere else, is not read again behind them.
#[test]
fn a_word_that_no_way_has_written_is_known_behind_them() {
    let old = "0: x = load a 8; store a 32 x; if b < 9 1 : 2\n 1: store a 16 b; jump 3\n 2: jump 3\n 3: y = load a 8; store a 24 y; ret y";
    let new = |what: &str| old.replace("y = load a 8; store a 24 y; ret y", &format!("store a 24 {what}; ret {what}"));
    let was = [0, 1, 2, 3];
    same(old, &new("x"), &was);
    other(old, &new("b"), &was, "");
    // One way writes there, or over a part of it, or nobody knows where.
    for at in ["a 8", "a 12", "a 4", "b 0"] {
        let (old, new) =
            (old.replace("store a 16 b", &format!("store {at} b")), new("x").replace("store a 16 b", &format!("store {at} b")));
        other(&old, &new, &was, "");
    }
    // It is written behind them.
    other(&old.replace("3: ", "3: store a 8 b; "), &new("x").replace("3: ", "3: store a 8 b; "), &was, "");
}

/// What a loop asks in each turn is asked once in front of it.
#[test]
fn a_check_goes_in_front_of_a_loop() {
    let old = "0: jump 1 0\n 1 i: fits a b; n = add a b; if i < n 2 : 3\n 2: store a 0 i; j = add i 1; jump 1 j\n 3: ret i";
    let new = "0: fits a b; n = add a b; jump 1 0\n 1 i: if i < n 2 : 3\n 2: store a 0 i; j = add i 1; jump 1 j\n 3: ret i";
    let was = [0, 1, 2, 3];
    same(old, new, &was);
    other(old, &new.replace("fits a b; n = add a b", "n = add a b"), &was, "");
    other(old, &new.replace("fits a b;", "fits a 1;"), &was, "");
    other(old, &new.replace("n = add a b", "n = add a 1"), &was, "");
    // It writes or calls behind the check: that is not done twice, or not as often.
    for what in ["y = load b 0; z = add y 1; store b 0 z", "x = call 3 a"] {
        let with = |text: &str| text.replace("fits a b;", &format!("fits a b; {what};"));
        let inside = new.replace("1 i: ", &format!("1 i: {what}; "));
        same(&with(old), &inside, &was);
        other(&with(old), &with(new), &was, "");
        other(
            &with(old),
            &with(new).replace("1 i: ", &format!("1 i: {}; ", what.replace("y", "v").replace("z", "w").replace("x", "u"))),
            &was,
            "",
        );
    }
    // The old one is in the loop already where the new one asks, as its first test is made in front of it.
    let old =
        "0: jump 1 0\n 1 i: m = load a 8; if i < m 2 : 3 i\n 2: fits a b; n = add a b; store a 0 n; store b 0 i; j = add i 1; jump 1 j\n 3 l: ret l";
    let new = "0: jump 4\n 1: fits a b; n = add a b; jump 2 0\n 2 i: store a 0 n; store b 0 i; j = add i 1; k = load a 8; if j < k 2 j : 3 j\n 3 l: ret l\n 4: m = load a 8; if 0 < m 1 : 3 0";
    let with = |old: &str, new: &str| {
        let was = vec![Was::Block(0), Was::Before(2), Was::Block(2), Was::Block(3), Was::Block(1)];
        check(&graph(old), &graph(new), &Said { was, claims: vec![(value("i"), Claim::Same(value("i")))], ..Said::default() })
    };
    with(old, new).expect("it is the same");
    for (from, to) in [
        ("fits a b; ", ""),
        ("fits a b", "fits a 1"),
        ("jump 2 0", "jump 2 1"),
        ("add a b; jump", "add a 1; jump"),
        ("if j < k 2 j", "if j < m 2 j"),
    ] {
        with(old, &new.replace(from, to)).expect_err("it is another one");
    }
    // What it does behind the check is not done twice.
    for what in ["y = load b 0; z = add y 1; store b 0 z;", "x = call 3 a;"] {
        let old = old.replace("fits a b;", &format!("fits a b; {what}"));
        let other = what.replace('y', "v").replace('z', "w").replace("x =", "u =");
        with(&old, &new.replace("2 i:", &format!("2 i: {what}"))).expect("it is the same");
        with(&old, &new.replace("2 i:", &format!("2 i: {what}")).replace("fits a b;", &format!("fits a b; {other}")))
            .expect_err("once more");
        with(&old, &new.replace("fits a b;", &format!("fits a b; {other}"))).expect_err("less often");
    }
    // The old one goes around for ever without that it asks.
    let old = "0: jump 1 0\n 1 i: fits a b; if a < b 1 i : 2\n 2: ret i";
    other(old, "0: fits a b; jump 1 0\n 1 i: jump 1 i\n 2: ret i", &[0, 1, 2], "");
}

/// A parameter that is always as far away from one of the old graph is known by that, though nobody says it.
#[test]
fn how_far_a_parameter_is_from_another_is_found() {
    let old = "0: m = add b 1; jump 1 a m\n 1 i n: if i = 0 3 : 2\n 2: store b 0 n; j = add i -1; k = add n 1; jump 1 j k\n 3: ret n";
    let new = "0: jump 1 a b\n 1 i p: if i = 0 3 : 2\n 2: n = add p 1; store b 0 n; j = add i -1; jump 1 j n\n 3: u = add p 1; ret u";
    let was = [0, 1, 2, 3];
    same(old, new, &was);
    same(old, "0: jump 1 a b\n 1 i p: n = add p 1; if i = 0 3 : 2\n 2: store b 0 n; j = add i -1; jump 1 j n\n 3: ret n", &was);
    // It is that far away in the first turn only, or never.
    other(old, &new.replace("jump 1 j n", "jump 1 j p"), &was, "");
    other(old, &new.replace("jump 1 j n", "jump 1 j i"), &was, "");
    other(old, &new.replace("jump 1 a b", "jump 1 a a"), &was, "");
    other(old, &new.replace("add p 1", "add p 2"), &was, "");
    other(&old.replace("add n 1", "add n 2"), new, &was, "");
}

/// Both ask for a word that they read behind a store of the same value in other words, and behind that the new graph has written already.
#[test]
fn a_branch_by_a_word_read_behind_a_store_in_other_words() {
    let old = "0: y = xor a b; store a 0 y; x = load b 0; if x = 0 1 : 2\n 1: z = call 3 a; jump 3 z\n 2: w = load x 0; store b 0 w; jump 3 x\n 3 p: ret p";
    let new = "0: u = or a b; v = and a b; y = sub u v; store a 0 y; x = load b 0; if x = 0 1 : 2\n 1: z = call 3 a; jump 3 z\n 2: w = load x 0; store b 0 w; jump 3 x\n 3 p: ret p";
    let was = [0, 1, 2, 3];
    same(old, new, &was);
    other(old, &new.replace("sub u v", "sub v u"), &was, "");
    other(old, &new.replace("x = 0 1 : 2", "x = 0 2 : 1"), &was, "");
    other(old, &new.replace("x = load b 0", "x = load b 8"), &was, "");
}

/// A parameter of a loop that stands for a difference is that difference in each turn, and no number of its own.
#[test]
fn what_a_parameter_of_a_loop_stands_for_is_made_again() {
    let old = "0: jump 1 0\n 1 i: d = sub b i; store a 0 d; store a 8 d; j = add i 1; if j < b 1 j : 2\n 2: ret i";
    let new = "0: jump 1 0 b\n 1 i d: store a 0 d; x = sub b i; store a 8 x; j = add i 1; e = sub b j; if j < b 1 j e : 2\n 2: ret i";
    let with = |new: &str| {
        let was = vec![Was::Block(0), Was::Behind(value("d")), Was::Block(2)];
        let claims = vec![(value("i"), Claim::Same(value("i"))), (value("d"), Claim::Same(value("d")))];
        check(&graph(old), &graph(new), &Said { was, claims, ..Said::default() })
    };
    with(new).expect("it is the same");
    for (from, to) in [
        ("sub b j", "sub b i"),
        ("sub b j", "add d 1"),
        ("jump 1 0 b", "jump 1 0 a"),
        ("x = sub b i", "x = sub b j"),
        ("x = sub b i", "x = sub b a"),
    ] {
        with(&new.replace(from, to)).expect_err("it is another one");
    }
}

/// Of a `match` in a loop one way goes on with the next turn, and two others meet. There the number is not the one of the way back.
#[test]
fn the_way_back_is_not_the_one_to_the_next_block() {
    for how in ["switch", "exact"] {
        let inner = format!("0: jump 1\n 1: x = call 3 a; {how} x 1 2 3\n 2: jump 4\n 3: jump 4\n 4: y = call 4 x; ret x");
        // Here it leads to the start of a loop further out.
        let outer = format!(
            "0: jump 1\n 1: z = call 5 a; if z < b 2 : 6\n 2: x = call 3 a; {how} x 1 3 4\n 3: jump 5\n 4: jump 5\n 5: y = call 4 x; ret x\n 6: ret 0"
        );
        for (old, was) in [(&inner, &[0, 1, 2, 3, 4][..]), (&outer, &[0, 1, 2, 3, 4, 5, 6])] {
            same(old, old, was);
            other(old, &old.replace("call 4 x; ret x", "call 4 0; ret 0"), was, "");
        }
    }
    let old = "0: jump 1\n 1: x = call 3 a; if x = 0 1 : 2\n 2: y = call 4 x; ret y";
    other(old, &old.replace("call 4 x", "call 4 0"), &[0, 1, 2], "");
}

/// A parameter is said to be `p`, and the block makes `p` itself of another one. What it makes is tested, whether that is true or not.
#[test]
fn what_a_block_makes_is_tested_whatever_is_said() {
    let old = graph("0: if b < 5 1 : 2\n 1: jump 3 a\n 2: jump 3 a\n 3 p: x = call 3 p; ret p");
    let new = |r: &str, k: u32| {
        graph(&format!("0: q = add a {k}; if b < 5 1 : 2\n 1: jump 3 q a\n 2: jump 3 q {r}\n 3 s r: p = sub s 1; x = call 3 p; ret p"))
    };
    let counts = graph("0: jump 1 a\n 1 i: x = call 3 i; j = add i 1; if x < b 1 j : 2\n 2: ret a");
    let other_step = |first: &str, k: u32, by: u32| {
        graph(&format!(
            "0: m = add a {k}; jump 1 m {first}\n 1 k r: i = sub k 8; x = call 3 i; l = add k {by}; if x < b 1 l r : 2\n 2: ret a"
        ))
    };
    for claimed in [true, false] {
        let with = |old: &Function, new: &Function, v: &str, n: u32| {
            let claims = if claimed { vec![(value("r"), Claim::Same(value(v)))] } else { vec![] };
            check(old, new, &Said { was: (0..n).map(Was::Block).collect(), claims, ..Said::default() })
        };
        with(&old, &new("a", 1), "p", 4).expect("it is the same");
        with(&old, &new("b", 1), "p", 4).expect("nothing needs what was said");
        for r in ["a", "b"] {
            with(&old, &new(r, 2), "p", 4).expect_err("it is one more");
        }
        // Something wrong that is said may make it fail.
        assert!(claimed || with(&counts, &other_step("a", 8, 1), "i", 3).is_ok());
        for new in [other_step("a", 8, 2), other_step("b", 9, 1), other_step("a", 9, 1)] {
            with(&counts, &new, "i", 3).expect_err("it counts something else");
        }
    }
}

/// What a function keeps only as long as others do is broken with that, through all of them, and also if it would take too long to compare it
/// with what it was told.
#[test]
fn a_breach_goes_through_functions_that_are_not_compared_again() {
    let ends = vec![(0, i64::MAX)];
    for long in [0, 10_000] {
        // They make sums that nobody asks for, and one less after the passes: then the walk compares them.
        let with = |text: &str, n: usize| {
            let (mut f, mut sum) = (graph(text), graph("0: c = add b 1; ret b").blocks.remove(0).insts.remove(0));
            for _ in 0..n {
                sum.results = vec![f.words.len() as u32].into();
                f.words.push(1);
                f.blocks[0].insts.push(sum.clone());
            }
            f
        };
        let first = Said { calls: vec![(1, ends.clone(), ends.clone())], ..said(&[0]) };
        let second =
            Said { own: 1, params: ends.clone(), results: ends.clone(), calls: vec![(2, ends.clone(), ends.clone())], ..said(&[0]) };
        let third = Said { own: 2, params: ends.clone(), results: ends.clone(), ..said(&[0]) };
        let (calls, gives) = ("0: x = call 2 a; ret x", "0: ret a");
        let all = [
            compare(graph("0: x = call 1 5; if x < 0 1 : 2\n 1: ret 1\n 2: ret 2"), graph("0: x = call 1 5; ret 2"), first),
            compare(with(calls, long + 1), with(calls, long), second),
            compare(with(gives, long + 1), with(gives, long), third),
        ];
        let all = all.map(|p| p.expect("the same for what it is told"));
        assert!(all[1..].iter().all(|p| (p.compared.steps > settle::MOST_STEPS) == (long > 0)));
        for order in [[0, 1, 2], [2, 1, 0], [1, 0, 2]] {
            let those = order.map(|k: usize| all[k].clone());
            settle(&mut those.clone(), &[0], Workers(1)).expect("all of them keep to it");
            for from_outside in [1, 2] {
                let failed = settle(&mut those.clone(), &[0, from_outside], Workers(1)).expect_err("function 2 gives anything");
                assert_eq!(failed.iter().map(|f| f.0).collect::<Vec<_>>(), [0], "{long} {order:?}");
            }
        }
    }
}

/// What the old graph asks behind its last call it asks of what that has left.
#[test]
fn the_last_call_changes_what_the_runtime_knows() {
    let old = |call: &str, what: &str, then: &str| format!("0: s = {what}; x = {call} 3 a; t = {what}; d = sub t s; {then}ret x");
    let new = |what: &str| format!("0: s = {what}; tail 3 a");
    let asks = format!("fits d {}; ", i64::MAX);
    for what in ["size", "own"] {
        for call in ["call", "grow"] {
            same(&old(call, what, ""), &new(what), &[0]);
            other(&old(call, what, &asks), &new(what), &[0], "");
        }
    }
    same("0: x = call 3 a; fits 1 2; ret x", "0: tail 3 a", &[0]);
}

/// Each value has as many words as what makes it gives.
#[test]
fn a_value_has_the_size_of_what_makes_it() {
    let copies = |words: [u8; 2]| {
        let insts = vec![inst(Does::Copy, &["a"], &["b"])];
        let blocks = vec![Block { params: vec![], insts, end: End::Ret(vec![arg("b")]) }];
        Function { name: String::new(), words: words.to_vec(), params: vec![0], blocks }
    };
    for n in [1, 2, 4] {
        check(&copies([n, n]), &copies([n, n]), &said(&[0])).expect("the same");
        for m in [1, 2, 4].into_iter().filter(|m| *m != n) {
            check(&copies([n, n]), &copies([n, m]), &said(&[0])).expect_err("it gives back less, or more");
            check(&copies([n, m]), &copies([n, m]), &said(&[0])).expect_err("both are no graphs");
        }
    }
    // All operations that there are, and what moves words to and from the memory.
    let mut all: Vec<(Inst, Vec<u8>, u8)> = Vec::new();
    for (meaning, sizes, words) in super::every::meanings() {
        let names = ["a", "b", "c", "d", "e"];
        let i = Inst { meaning, ..inst(Does::Compute, &names[..sizes.len()], &["r"]) };
        all.push((i, sizes.iter().map(|n| *n as u8).collect(), words as u8));
    }
    for (bytes, n) in [(1, 1), (4, 1), (8, 1), (16, 2), (32, 4)] {
        let Memory::Access(mut a) = access("a", "0", None) else { panic!("an access") };
        a.bytes = bytes;
        all.push((Inst { memory: Memory::Access(a), ..inst(Does::Compute, &["a"], &["r"]) }, vec![1], n));
        let Memory::Access(mut a) = access("a", "0", Some("b")) else { panic!("an access") };
        a.bytes = bytes;
        let store = Inst { memory: Memory::Access(a), ..inst(Does::Effect, &["a", "b"], &[]) };
        let with = |n: u8| Function { name: String::new(), words: vec![1, n], params: vec![0, 1], blocks: vec![] };
        for m in [1, 2, 4] {
            assert_eq!(super::wide::fits(&with(m), &store), m == n, "{bytes} bytes of {m} words");
            // The number that is stored is made of the operand first.
            let mut single = Inst { meaning: Meaning::StoreSingle, ..store.clone() };
            if let Memory::Access(a) = &mut single.memory {
                a.value = None;
            }
            assert_eq!(super::wide::fits(&with(m), &single), m == n, "{bytes} bytes of {m} words");
        }
    }
    // An address is made of numbers of one word, and so is a word that is taken out of a value: of four words a term only knows the halves.
    let sized = |sizes: &[u8]| Function { name: String::new(), words: sizes.to_vec(), params: vec![], blocks: vec![] };
    let Memory::Access(mut at) = access("a", "0", None) else { panic!("an access") };
    at.index = arg("b");
    let address = Inst { memory: Memory::Address(at), ..inst(Does::Compute, &["a", "b"], &["c"]) };
    let word = |k: u8| Inst { words: &[[(0, 0)], [(0, 1)]][usize::from(k)], ..inst(Does::Compute, &["a"], &["b"]) };
    assert!(super::wide::fits(&sized(&[1, 1, 1]), &address));
    assert!(super::wide::fits(&sized(&[2, 1]), &word(0)) && super::wide::fits(&sized(&[2, 1]), &word(1)));
    for n in [2, 4] {
        assert!(!super::wide::fits(&sized(&[n, 1, 1]), &address), "a base of {n} words");
        assert!(!super::wide::fits(&sized(&[1, n, 1]), &address), "an index of {n} words");
    }
    for k in [0, 1] {
        assert!(!super::wide::fits(&sized(&[4, 1]), &word(k)), "word {k} of four");
        assert!(!super::wide::fits(&sized(&[4, 2]), &word(k)), "word {k} of four, and nothing");
    }
    assert!(all.len() > 100, "{}", all.len());
    for (i, sizes, words) in all {
        let fits = |to: u8| {
            let mut all = vec![0; 26];
            all[..sizes.len()].copy_from_slice(&sizes);
            all[value("r") as usize] = to;
            super::wide::fits(&Function { name: String::new(), words: all, params: vec![], blocks: vec![] }, &i)
        };
        assert!(fits(words), "{:?} of {sizes:?} gives {words}", i.meaning);
        for other in [1, 2, 4].into_iter().filter(|n| *n != words) {
            assert!(!fits(other), "{:?} of {sizes:?} gives {words} and not {other}", i.meaning);
        }
    }
}
