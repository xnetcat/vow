//! Small graphs, and what may become of them.
//!
//! A graph is written as text: `N ARGS:` begins a block, and what is behind it is one instruction in each part up to `;`. `v = OP a b` computes,
//! `v = load a DISP` and `store a DISP v` are 8 bytes, `v = call F a b` calls and may write, `fits a b` ends the program unless the sum fits.
//! `jump N a b`, `if a < b N a : M b`, `ret a` and `exit a` end a block. Values are names of one letter.

use super::shape::Shape;
use super::{check, compare, direct, settle, Claim, Promise, Said, Was};
use crate::meaning::{Meaning, Whole};
use crate::{Access, Arg, Block, Does, Edge, End, Extend, Function, Inst, Is, Memory, Stop, Test, Touches, Value};
use vow_core::workers::Workers;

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
        ["fits", args @ ..] => Inst { stops: Some(Stop { text: 7, differs: false, steps: &[] }), ..whole(Whole::Add, args) },
        ["div", args @ ..] => {
            Inst { meaning: Meaning::Divide { rest: false, small: false, zero: false }, ..inst(Does::Compute, args, results) }
        }
        ["short", args @ ..] => Inst { meaning: Meaning::Shorten, ..inst(Does::Compute, args, results) },
        ["long", args @ ..] => Inst { meaning: Meaning::Lengthen, ..inst(Does::Compute, args, results) },
        ["copy", args @ ..] => inst(Does::Copy, args, results),
        ["load", base, disp] => Inst { memory: access(base, disp, None), ..inst(Does::Compute, &[base], results) },
        ["store", base, disp, v] => Inst { memory: access(base, disp, Some(v)), ..inst(Does::Effect, &[base, v], results) },
        ["call", f, args @ ..] => {
            let touches = Touches { memory: true, size: false };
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
    direct::check(&old, &new, &Said::default(), [&Shape::of(&old), &Shape::of(&new)]).expect_err("the graphs do not do the same");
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
    other("0: ret a", "0: store a 0 b; ret a", &[0], "in the memory");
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

/// Function 1 gives back what it gets, so it keeps its promise only if function 0 does. That is looked at only if function 0 needs it.
#[test]
fn only_what_somebody_needs_is_looked_at_again() {
    let ends = vec![(0, i64::MAX)];
    let again = |given: &str, new: &str| {
        let told = Said { calls: vec![(1, ends.clone(), ends.clone())], ..said(&[0]) };
        let old = format!("0: x = call 1 {given}; if x < 0 1 : 2\n 1: ret 1\n 2: ret 2");
        let first = if new.is_empty() {
            compare(graph(&old), graph(&old), Said { was: said(&[0, 1, 2]).was, ..told })
        } else {
            compare(graph(&old), graph(&format!("0: x = call 1 {given}; {new}")), told)
        };
        let own = Said { own: 1, params: ends.clone(), results: ends.clone(), ..said(&[0]) };
        let second = compare(graph("0: ret a"), graph("0: ret a"), own).expect("the same");
        settle(&mut [second, first.expect("the same for what it is told")], &[0], Workers(1)).map(|sum| sum.again)
    };
    assert_eq!(again("5", "").expect("nobody needs anything"), 0);
    assert_eq!(again("5", "ret 2").expect("it gives back a 5"), 1);
    again("a", "ret 2").expect_err("it gives back anything");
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
        direct::check(&old, &new, &Said::default(), [&Shape::of(&old), &Shape::of(&new)])
    };
    assert_eq!(direct(LOOP, LOOP), Ok(vec![]));
    // A constant in a register, a block on an edge, other numbers for the blocks.
    let made = "0: jump 2 0 0
                1: ret s
                2 i s: if i < b 3 : 4
                3: k = copy 8; o = shl i 3; p = add a o; x = load p 8; t = add s x; j = add i 1; jump 2 j t
                4: jump 1";
    assert_eq!(direct(LOOP, made), Ok(vec![]));
    // A sum that ends the program if it does not fit, and is needed.
    let sum = "0: x = fits a b; jump 1\n 1: ret x";
    assert_eq!(direct(sum, sum), Ok(vec![]));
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
