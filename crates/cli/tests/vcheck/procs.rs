//! Procs and loops in the third checker, beside the second.

use super::owned::{base, tagged, Base};
use super::*;
use vow_core::LoopVar;
use vow_syntax::{parse_file, ParseOptions};

/// What the programs below are about. The kernel takes `any` for a function that gives every type, and what it has made of a program is
/// judged without it: `any(A, B, x)` is `x`, as is `because(A, B, x)` of a proof, and `quiet`, a `fn`, is the proc `say`. So one place has another type than it should have, and the rest is as the kernel writes it.
const THINGS: &str = "
    type Box : Own { box(s: Str) }
    type Pair : Own { pair(a: Str, n: i64, b: Str) }
    type Row { end, more(n: i64, rest: Row) }
    type Is(n: i64) { is }
    type Low { low(n: i64, ghost h: 0 <= n) }
    fn Kind() -> Type(1) { Type }
    fn Num() -> Kind() { i64 }
    fn Truth() -> Kind() { Bool }
    fn Act() -> Type { proc(n: i64) -> i64 }
    type Keep { keep(f: Act()) }
    builtin fn any(ghost A: Type, ghost B: Type, x: A) -> B;
    builtin fn because(ghost A: Type, ghost B: Type, ghost h: A) -> B;
    fn len(ref s: Str) -> i64 { Str.len(s) }
    fn first(ref p: Pair) -> ref Str { match p { pair(a, _, _) => a } }
    fn told(ghost n: i64, k: i64) -> i64 { k }
    fn on(f: (n: i64) -> i64, k: i64) -> i64 { f(f(k)) }
    proc say(n: i64) -> i64 { n }
    fn quiet(n: i64) -> i64 { n }
    proc see(ref s: Str) -> i64 { Str.len(s) }
    proc eat(s: Str) -> i64 { let n = Str.len(s); Str.drop(s); n }
    proc make(n: i64) -> Str { Str.from_i64(n) }
    proc mixed(ref a: Str, b: Str) -> i64 { let n = Str.len(a); Str.drop(b); n }
    proc pos(n: i64, ghost h: 0 <= n) -> i64 { n }
    proc twice(f: proc(n: i64) -> i64, k: i64) -> i64 { let a = f(k); f(a) }
    proc show(n: i64) { let _ = say(n); Unit.unit }
    proc turns(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { if i == n { break(i) } else { continue(i +% 1) } } }
    ";

/// What the program is about, the code of the second checker for the bad one, the bad one and the good one.
type Case = (&'static str, &'static str, &'static str, &'static str);

/// Statements, calls and results, where something owned or lent is not used as it must be.
const OWNED: &[Case] = &[
    ("used twice", "E4100", "proc f(s: Str) -> i64 { let a = eat(s); eat(s) }", "proc f(s: Str) -> i64 { let a = see(s); eat(s) }"),
    ("lost", "E4101", "proc f(s: Str) -> i64 { see(s) }", "proc f(s: Str) -> i64 { eat(s) }"),
    (
        "what a proc gave is lost",
        "E4101",
        "proc f(n: i64) -> i64 { let s = make(n); n }",
        "proc f(n: i64) -> i64 { let s = make(n); eat(s) }",
    ),
    (
        "used in one branch",
        "E4102",
        "proc f(n: i64, s: Str) -> i64 { if n == 0 { eat(s) } else { say(n) } }",
        "proc f(n: i64, s: Str) -> i64 { if n == 0 { eat(s) } else { eat(s) } }",
    ),
    (
        "looked at after it is gone",
        "E4100",
        "proc f(s: Str) -> i64 { let t = s; let n = see(s); eat(t) }",
        "proc f(s: Str) -> i64 { let t = s; let n = see(t); eat(t) }",
    ),
    (
        "given away while it is lent",
        "E4105",
        "proc f(s: Str) -> i64 { mixed(s, s) }",
        "proc f(s: Str) -> i64 { let t = Str.clone(s); let n = mixed(t, s); let k = eat(t); n }",
    ),
    ("a `ref` given away", "E4103", "proc f(ref s: Str) -> i64 { eat(s) }", "proc f(ref s: Str) -> i64 { eat(Str.clone(s)) }"),
    ("a `ref` returned", "E4103", "proc f(ref s: Str) -> Str { let n = see(s); s }", "proc f(ref s: Str) -> ref Str { let n = see(s); s }"),
    (
        "in a proc that may run twice",
        "E4107",
        "proc f(s: Str) -> i64 { twice(proc(n) => eat(s), 1) }",
        "proc f(s: Str) -> i64 { let n = twice(proc(n) => see(s), 1); eat(s) }",
    ),
    (
        "a proc with a name that borrows, and is given to nobody",
        "E4107",
        "proc f(ref s: Str) -> proc(n: i64) -> i64 { proc(n: i64) => see(s) }",
        "proc f(ref s: Str) -> proc(n: i64) -> i64 { let k = see(s); proc(n: i64) => say(k) }",
    ),
    (
        "a field that nobody takes",
        "E4101",
        "proc f(p: Pair) -> i64 { match p { pair(a, n, b) => eat(a) } }",
        "proc f(p: Pair) -> i64 { match p { pair(a, n, b) => { let k = eat(b); eat(a) } } }",
    ),
    (
        "a part outlives the whole",
        "E4100",
        "proc f(p: Pair) -> i64 { let a = first(p); let pair(x, n, y) = p; let k = eat(x); let l = eat(y); see(a) }",
        "proc f(p: Pair) -> i64 { let a = first(p); let r = see(a); let pair(x, n, y) = p; let k = eat(x); let l = eat(y); r }",
    ),
    (
        "used twice on the way down",
        "E4100",
        "proc f(n: i64, s: Str) -> Str { if n <= 0 { s } else { f(n -% 1, Str.concat(s, s)) } }",
        "proc f(n: i64, s: Str) -> Str { if n <= 0 { s } else { f(n -% 1, Str.push(s, 48)) } }",
    ),
    (
        "only told to the checker",
        "E4101",
        "proc f(s: Str) -> i64 { ghost let n = Str.len(s); say(1) }",
        "proc f(s: Str) -> i64 { ghost let n = Str.len(s); eat(s) }",
    ),
];

/// Loops, and what they do with what is owned or lent.
const LOOPS: &[Case] = &[
    (
        "a round uses up what is outside",
        "E4102",
        "proc f(n: i64, s: Str) -> i64 { loop (i: i64 = 0) -> i64 { if i == n { break(i) } else { let k = eat(s); continue(i +% 1) } } }",
        "proc f(n: i64, s: Str) -> i64 { let r = loop (i: i64 = 0) -> i64 { if i == n { break(i) } else { let k = see(s); continue(i +% 1) } }; \
         let k = eat(s); r }",
    ),
    (
        "a variable is lost in the next round",
        "E4102",
        "proc f(n: i64, s: Str) -> i64 { loop (i: i64 = 0, t: Str = s) -> i64 { if i == n { break(eat(t)) } else { continue(i +% 1, make(i)) } } }",
        "proc f(n: i64, s: Str) -> i64 { loop (i: i64 = 0, t: Str = s) -> i64 { \
         if i == n { break(eat(t)) } else { let k = eat(t); continue(i +% 1, make(i)) } } }",
    ),
    (
        "a variable is lost at the end",
        "E4102",
        "proc f(n: i64, s: Str) -> i64 { loop (i: i64 = 0, t: Str = s) -> i64 { if i == n { break(i) } else { continue(i +% 1, t) } } }",
        "proc f(n: i64, s: Str) -> i64 { loop (i: i64 = 0, t: Str = s) -> i64 { if i == n { let k = eat(t); break(i) } else { continue(i +% 1, t) } } }",
    ),
    (
        "a variable goes on twice",
        "E4100",
        "proc f(n: i64, a: Str) -> i64 { loop (i: i64 = 0, s: Str = a, t: Str = Str.from_i64(n)) -> i64 { \
         if i == n { let k = eat(s); break(eat(t)) } else { let k = eat(t); continue(i +% 1, s, s) } } }",
        "proc f(n: i64, a: Str) -> i64 { loop (i: i64 = 0, s: Str = a, t: Str = Str.from_i64(n)) -> i64 { \
         if i == n { let k = eat(s); break(eat(t)) } else { continue(i +% 1, t, s) } } }",
    ),
    (
        "a value of the round is left at `continue`",
        "E4102",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { let s = make(i); if i == n { break(eat(s)) } else { continue(i +% 1) } } }",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { let s = make(i); if i == n { break(eat(s)) } else { let k = eat(s); continue(i +% 1) } } }",
    ),
    (
        "a value of the round is left at `break`",
        "E4102",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { let s = make(i); if i == n { break(i) } else { let k = eat(s); continue(i +% 1) } } }",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { let s = make(i); let k = eat(s); if i == n { break(i) } else { continue(i +% 1) } } }",
    ),
    (
        "the first values use it twice",
        "E4100",
        "proc f(a: Str) -> i64 { loop (s: Str = a, t: Str = a) -> i64 { let k = eat(s); break(eat(t)) } }",
        "proc f(a: Str) -> i64 { loop (s: Str = Str.clone(a), t: Str = a) -> i64 { let k = eat(s); break(eat(t)) } }",
    ),
    (
        "used after the loop has taken it",
        "E4100",
        "proc f(s: Str) -> i64 { let r = loop (t: Str = s) -> i64 { break(eat(t)) }; eat(s) }",
        "proc f(s: Str) -> i64 { let r = loop (t: Str = Str.clone(s)) -> i64 { break(eat(t)) }; eat(s) }",
    ),
    (
        "looked at in the loop that has taken it",
        "E4100",
        "proc f(s: Str) -> i64 { loop (t: Str = s) -> i64 { let k = see(s); break(eat(t)) } }",
        "proc f(s: Str) -> i64 { loop (t: Str = s) -> i64 { let k = see(t); break(eat(t)) } }",
    ),
    (
        "a loop in a loop uses up a variable of the outer one",
        "E4106",
        "proc f(n: i64, s: Str) -> i64 { loop (t: Str = s) -> i64 { let r = loop (i: i64 = 0) -> i64 { if i == n { break(eat(t)) } else { let k = eat(t); continue(i +% 1) } }; break(r) } }",
        "proc f(n: i64, s: Str) -> i64 { loop (t: Str = s) -> i64 { \
         let r = loop (i: i64 = 0) -> i64 { if i == n { break(see(t)) } else { continue(i +% 1) } }; let k = eat(t); break(r) } }",
    ),
    (
        "a variable in a proc that may run twice",
        "E4107",
        "proc f(s: Str) -> i64 { loop (t: Str = s) -> i64 { break(twice(proc(n) => eat(t), 1)) } }",
        "proc f(s: Str) -> i64 { loop (t: Str = s) -> i64 { let r = twice(proc(n) => see(t), 1); let k = eat(t); break(r) } }",
    ),
    (
        "lent and given away at the start",
        "E4105",
        "proc f(s: Str) -> i64 { loop (ref r: Str = s, t: Str = s) -> i64 { let n = see(r); break(eat(t)) } }",
        "proc f(s: Str) -> i64 { let k = loop (ref r: Str = s, t: Str = Str.clone(s)) -> i64 { let n = see(r); break(eat(t)) }; eat(s) }",
    ),
    (
        "a view that is given away",
        "E4103",
        "proc f(ref s: Str) -> i64 { loop (ref r: Str = s) -> i64 { break(eat(r)) } }",
        "proc f(ref s: Str) -> i64 { loop (ref r: Str = s) -> i64 { break(see(r)) } }",
    ),
    (
        "a view of something else",
        "E2560",
        "proc f(n: i64, ref a: Str, ref b: Str) -> i64 { loop (i: i64 = 0, ref r: Str = a) -> i64 { if i == n { break(see(r)) } else { continue(i +% 1, b) } } }",
        "proc f(n: i64, ref a: Str, ref b: Str) -> i64 { loop (i: i64 = 0, ref r: Str = a) -> i64 { if i == n { break(see(r)) } else { continue(i +% 1, a) } } }",
    ),
    (
        "a view of the other variable",
        "E2560",
        "proc f(n: i64, ref a: Pair, ref b: Str) -> i64 { loop (i: i64 = 0, ref r: Str = first(a), ref q: Str = b) -> i64 { \
         if i == n { break(see(r)) } else { continue(i +% 1, q, q) } } }",
        "proc f(n: i64, ref a: Pair, ref b: Str) -> i64 { loop (i: i64 = 0, ref r: Str = first(a), ref q: Str = b) -> i64 { \
         if i == n { break(see(r)) } else { continue(i +% 1, r, q) } } }",
    ),
    (
        "a view of a value of the round",
        "E2560",
        "proc f(n: i64, ref a: Str) -> i64 { loop (i: i64 = 0, ref r: Str = a) -> i64 { \
         let s = make(i); if i == n { break(eat(s)) } else { continue(i +% 1, s) } } }",
        "proc f(n: i64, ref a: Str) -> i64 { loop (i: i64 = 0, ref r: Str = a) -> i64 { \
         let s = make(i); if i == n { break(eat(s)) } else { let k = eat(s); continue(i +% 1, r) } } }",
    ),
    (
        "a view of a variable that the next round has not",
        "E2560",
        "proc f(n: i64, ref a: Str, b: Str) -> i64 { loop (i: i64 = 0, ref r: Str = a, s: Str = b) -> i64 { \
         if i == n { break(eat(s)) } else { continue(i +% 1, s, Str.clone(s)) } } }",
        "proc f(n: i64, ref a: Str, b: Str) -> i64 { loop (i: i64 = 0, ref r: Str = a, s: Str = b) -> i64 { \
         if i == n { break(eat(s)) } else { continue(i +% 1, r, s) } } }",
    ),
    (
        "given away while a loop has a view of it",
        "E4100",
        "proc f(n: i64, s: Str) -> i64 { loop (i: i64 = 0, ref r: Str = s) -> i64 { if i == n { break(eat(s)) } else { continue(i +% 1, r) } } }",
        "proc f(n: i64, s: Str) -> i64 { let k = loop (i: i64 = 0, ref r: Str = s) -> i64 { if i == n { break(see(s)) } else { continue(i +% 1, r) } }; eat(s) }",
    ),
    (
        "a part of a variable that is given away",
        "E4100",
        "proc f(p: Pair) -> i64 { loop (q: Pair = p) -> i64 { let a = first(q); let pair(x, n, y) = q; let k = eat(x); let l = eat(y); break(see(a)) } }",
        "proc f(p: Pair) -> i64 { loop (q: Pair = p) -> i64 { let a = first(q); let r = see(a); let pair(x, n, y) = q; let k = eat(x); let l = eat(y); break(r) } }",
    ),
];

/// Types, facts from tests and from `where`, and what a proc may not be used for.
const TYPES: &[Case] = &[
    ("an argument of another type", "E2602", "proc f(n: i64) -> i64 { let b: Bool = true; say(any(Bool, i64, b)) }", "proc f(n: i64) -> i64 { say(n) }"),
    (
        "arguments exchanged",
        "E2602",
        "proc g(n: i64, b: Bool) -> i64 { n } proc f(n: i64, b: Bool) -> i64 { g(any(Bool, i64, b), any(i64, Bool, n)) }",
        "proc g(n: i64, b: Bool) -> i64 { n } proc f(n: i64, b: Bool) -> i64 { g(n, b) }",
    ),
    ("another result", "E2602", "proc f(n: i64) -> Bool { any(i64, Bool, say(n)) }", "proc f(n: i64) -> i64 { say(n) }"),
    (
        "another result behind a name whose type is computed",
        "E2602",
        "proc f(n: i64) -> Truth() { any(i64, Bool, say(n)) }",
        "proc f(n: i64) -> Num() { say(n) }",
    ),
    (
        "`break` of another type behind such a name",
        "E2602",
        "proc f(n: i64) -> Truth() { loop (i: Num() = 0) -> Bool { if i == n { break(any(i64, Bool, i)) } else { continue(i +% 1) } } }",
        "proc f(n: i64) -> Num() { loop (i: Num() = 0) -> i64 { if i == n { break(i) } else { continue(i +% 1) } } }",
    ),
    ("a `let` of another type", "E2602", "proc f(n: i64) -> Bool { let b: Bool = any(i64, Bool, say(n)); b }", "proc f(n: i64) -> Bool { let k: i64 = say(n); k == 0 }"),
    (
        "one branch of another type",
        "E2602",
        "proc f(n: i64, b: Bool) -> i64 { if b { say(n) } else { any(Bool, i64, b) } }",
        "proc f(n: i64, b: Bool) -> i64 { if b { say(n) } else { n } }",
    ),
    ("a proc in a `fn`", "E2614", "fn f(n: i64) -> i64 { quiet(n) }", "proc f(n: i64) -> i64 { say(n) }"),
    ("a proc in a type", "E2613", "proc f(ghost h: Eq(i64, quiet(1), 1)) -> i64 { 1 }", "proc f(ghost h: Eq(i64, told(1, 1), 1)) -> i64 { 1 }"),
    ("a proc in a proof", "E2613", "proc f(n: i64) -> i64 { ghost let k = quiet(n); n }", "proc f(n: i64) -> i64 { ghost let k = told(n, n); n }"),
    ("a proc in an argument for a proof", "E2613", "proc f(n: i64) -> i64 { told(quiet(n), n) }", "proc f(n: i64) -> i64 { told(n, n) }"),
    (
        "a proc where a `fn` is asked for",
        "E2615",
        "proc f(n: i64) -> i64 { on(say, n) }",
        "proc f(n: i64) -> i64 { twice(say, n) }",
    ),
    (
        "a lambda with a proc where a `fn` is asked for",
        "E2615",
        "proc f(n: i64) -> i64 { on(fn(k: i64) => quiet(k), n) }",
        "proc f(n: i64) -> i64 { twice(proc(k: i64) => say(k), n) }",
    ),
    (
        "what a proc gives is not known",
        "E2602",
        "proc f(n: i64) -> i64 { let x = say(5); ghost let h: Eq(i64, x, 5) = any(Eq(i64, 5, 5), Eq(i64, x, 5), refl(i64, 5)); x }",
        "proc f(n: i64) -> i64 { let x = 5; ghost let h: Eq(i64, x, 5) = refl(i64, 5); x }",
    ),
    (
        "two calls of a proc need not give the same",
        "E2602",
        "proc f(n: i64) -> i64 { let x = say(n); let y = say(n); ghost let h: Eq(i64, x, y) = any(Eq(i64, x, x), Eq(i64, x, y), refl(i64, x)); x }",
        "proc f(n: i64) -> i64 { let x = say(n); let y = say(n); ghost let h: Eq(i64, x, x) = refl(i64, x); x }",
    ),
    (
        "a result whose type names what a proc gave",
        "E2602",
        "proc f(n: i64) -> Is(n) { let x = say(n); any(Is(x), Is(n), Is.is(x)) }",
        "proc f(n: i64) -> Is(n) { let x = say(n); Is.is(n) }",
    ),
    (
        "the fact of the other branch",
        "E2602",
        "proc f(n: i64) -> i64 { if 0 <= n with h { say(n) } else { pos(n, because(Eq(Bool, 0 <= n, false), Eq(Bool, 0 <= n, true), h)) } }",
        "proc f(n: i64) -> i64 { if 0 <= n with h { pos(n, h) } else { say(n) } }",
    ),
    (
        "the fact of another test",
        "E2602",
        "proc f(n: i64, k: i64) -> i64 { if 0 <= k with h { pos(n, because(Eq(Bool, 0 <= k, true), Eq(Bool, 0 <= n, true), h)) } else { say(n) } }",
        "proc f(n: i64, k: i64) -> i64 { if 0 <= n with h { pos(n, h) } else { say(n) } }",
    ),
    (
        "a refinement without its condition",
        "E2602",
        "proc f(n: i64) -> Low { Low.low(n, any(Eq(Bool, 0 <= 1, true), Eq(Bool, 0 <= n, true), refl(Bool, true))) }",
        "proc f(n: i64) -> Low { Low.low(3, refl(Bool, true)) }",
    ),
    (
        "a fact of a field about another one",
        "E2602",
        "proc f(a: Low, b: Low) -> i64 { match a { low(n, h) => match b { low(k, g) => pos(n, because(Eq(Bool, 0 <= k, true), Eq(Bool, 0 <= n, true), g)) } } }",
        "proc f(a: Low, b: Low) -> i64 { match a { low(n, h) => match b { low(k, g) => pos(n, h) } } }",
    ),
    (
        "what only a proof has",
        "E2612",
        "proc f(ghost n: i64) -> i64 { say(n) }",
        "proc f(ghost n: i64) -> i64 { told(n, 1) }",
    ),
    (
        "`continue` with a value of another type",
        "E2602",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0, b: Bool = true) -> i64 { if i == n { break(i) } else { continue(i +% 1, any(i64, Bool, i)) } } }",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0, b: Bool = true) -> i64 { if i == n { break(i) } else { continue(i +% 1, b) } } }",
    ),
    (
        "`continue` with its values exchanged",
        "E2602",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0, b: Bool = true) -> i64 { if i == n { break(i) } else { continue(any(Bool, i64, b), any(i64, Bool, i)) } } }",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0, b: Bool = true) -> i64 { if i == n { break(i) } else { continue(i, b) } } }",
    ),
    (
        "`break` with a value of another type",
        "E2602",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { if i == n { break(any(Bool, i64, i == n)) } else { continue(i +% 1) } } }",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { if i == n { break(i) } else { continue(i +% 1) } } }",
    ),
    (
        "a first value of another type",
        "E2602",
        "proc f(n: i64) -> i64 { loop (i: i64 = any(Bool, i64, true)) -> i64 { if i == n { break(i) } else { continue(i +% 1) } } }",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { if i == n { break(i) } else { continue(i +% 1) } } }",
    ),
    (
        "a loop that gives something else than the proc",
        "E2602",
        "proc f(n: i64) -> Bool { any(i64, Bool, loop (i: i64 = 0) -> i64 { if i == n { break(i) } else { continue(i +% 1) } }) }",
        "proc f(n: i64) -> Bool { loop (i: i64 = 0) -> Bool { if i == n { break(true) } else { continue(i +% 1) } } }",
    ),
    (
        "the next round has to prove the condition",
        "E2602",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0, ghost h: 0 <= i = refl(Bool, true)) -> i64 { if i == n { break(i) } else { continue(i +% 1, because(Eq(Bool, 0 <= i, true), Eq(Bool, 0 <= i +% 1, true), h)) } } }",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0, ghost h: 0 <= i = refl(Bool, true)) -> i64 { if i == n { break(i) } else { continue(i, h) } } }",
    ),
    (
        "the first round has to prove the condition",
        "E2602",
        "proc f(n: i64) -> i64 { loop (i: i64 = n, ghost h: 0 <= i = any(Eq(Bool, 0 <= 1, true), Eq(Bool, 0 <= n, true), refl(Bool, true))) -> i64 { if i == n { break(i) } else { continue(i, h) } } }",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0, ghost h: 0 <= i = refl(Bool, true)) -> i64 { if i == n { break(i) } else { continue(i, h) } } }",
    ),
    (
        "a condition of the loop that the test does not give",
        "E2602",
        "proc f(n: i64, ghost a: 0 <= n) -> i64 { loop (i: i64 = n, ghost h: 0 <= i = a) -> i64 { \
         let k = i -% 1; if k <= 0 with e { continue(k, because(Eq(Bool, k <= 0, true), Eq(Bool, 0 <= k, true), e)) } else { break(i) } } }",
        "proc f(n: i64, ghost a: 0 <= n) -> i64 { loop (i: i64 = n, ghost h: 0 <= i = a) -> i64 { \
         let k = i -% 1; if 0 <= k with e { continue(k, e) } else { break(i) } } }",
    ),
    (
        "a variable that only a proof has",
        "E2612",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0, ghost k: i64 = n) -> i64 { if i == n { break(because(i64, i64, k)) } else { continue(i +% 1, k) } } }",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0, ghost k: i64 = n) -> i64 { if i == n { break(i) } else { continue(i +% 1, k) } } }",
    ),
    (
        "what the loop knows of its first value only",
        "E2602",
        "proc f(n: i64) -> Is(0) { loop (i: i64 = 0) -> Is(0) { if i == n { break(any(Is(i), Is(0), Is.is(i))) } else { continue(i +% 1) } } }",
        "proc f(n: i64) -> Is(0) { loop (i: i64 = 0) -> Is(0) { if i == n { break(Is.is(0)) } else { continue(i +% 1) } } }",
    ),
    (
        "`continue` as the value of a `let`",
        "E2628",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { let x: i64 = continue(i); break(x) } }",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { let x: i64 = say(i); break(x) } }",
    ),
    (
        "`break` as an argument",
        "E2628",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { break(break(i)) } }",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { break(say(i)) } }",
    ),
];

/// A proc that says `ends`.
const ENDS: &[Case] = &[
    ("calls one that says nothing", "E2706", "proc f(n: i64) -> i64 ends { turns(n) }", "proc f(n: i64) -> i64 ends { say(n) }"),
    (
        "calls one that says nothing in a proc that it gives away",
        "E2706",
        "proc f(n: i64) -> i64 ends { twice(proc(k) => turns(k), n) }",
        "proc f(n: i64) -> i64 ends { twice(proc(k) => say(k), n) }",
    ),
    (
        "gives away one that says nothing",
        "E2706",
        "proc f(n: i64) -> i64 ends { twice(turns, n) }",
        "proc f(n: i64) -> i64 ends { twice(say, n) }",
    ),
    (
        "calls itself with the same",
        "E2706",
        "proc f(r: Row) -> i64 ends { match r { end => 0, more(n, s) => f(r) } }",
        "proc f(r: Row) -> i64 ends { match r { end => 0, more(n, s) => f(s) } }",
    ),
    (
        "puts together again what it took apart",
        "E2706",
        "proc f(r: Row) -> i64 ends { match r { end => 0, more(n, s) => f(Row.more(n, s)) } }",
        "proc f(r: Row) -> i64 ends { match r { end => 0, more(n, s) => { let k = f(s); say(k) } } }",
    ),
    (
        "takes apart one parameter and then the other",
        "E2706",
        "proc f(a: Row, b: Row) -> i64 ends { match a { end => 0, more(n, s) => f(b, s) } }",
        "proc f(a: Row, b: Row) -> i64 ends { match a { end => 0, more(n, s) => f(s, b) } }",
    ),
    (
        "gives itself away",
        "E2706",
        "proc f(k: i64) -> i64 ends { if k == 0 { k } else { twice(f, k) } }",
        "proc f(k: i64) -> i64 ends { if k == 0 { k } else { twice(say, k) } }",
    ),
];

/// `any(A, B, x)` and `because(A, B, x)` as `x`, and `quiet` as `say`.
fn bare(d: &Decl) -> Decl {
    if &**d.name() == "quiet" {
        return d.clone();
    }
    map_terms(d, &mut |t| {
        rewrite(t, &mut |t| {
            if matches!(&**t, Term::Global { name, .. } if &**name == "quiet") {
                return Some(gl("say"));
            }
            let Term::App { fun, arg, .. } = &**t else { return None };
            let Term::App { fun, .. } = &**fun else { return None };
            let Term::App { fun, .. } = &**fun else { return None };
            matches!(&**fun, Term::Global { name, .. } if matches!(&**name, "any" | "because")).then(|| arg.clone())
        })
    })
}

/// The declarations of `text` after `b`, with what they claim of their end also if it is wrong. What the kernel does not take stays as it was parsed.
fn as_it_is(b: &Base, text: &str) -> Vec<Decl> {
    let mut b = b.clone();
    let parsed = parse_file(&mut b.globals, 99, text, &ParseOptions { allow_builtin: true, visible: None });
    // What is refused is declared, too, so each try has an `Env` of its own.
    let mut one = |d: &Decl| {
        let mut env = b.env.clone();
        if let Ok(d) = env.check_decl(d) {
            b.env = env;
            return bare(&d);
        }
        let Decl::Fn(f) = d else { return d.clone() };
        match b.env.clone().check_decl(&Decl::Fn(FnDecl { ends: Ends::Unsaid, ..f.clone() })) {
            Ok(Decl::Fn(found)) => bare(&Decl::Fn(FnDecl { ends: f.ends, ..found })),
            _ => d.clone(),
        }
    };
    parsed.unwrap_or_else(|e| panic!("{text}: {e:?}")).iter().map(&mut one).collect()
}

/// A change of a right proc: what it is about, the code of the second checker, the proc, and how its terms are changed.
type Damage = (&'static str, &'static str, &'static str, fn(&TermRef) -> Option<TermRef>);

const COUNT: &str = "proc f(n: i64, s: Str) -> i64 { loop (i: i64 = 0, t: Str = s) -> i64 { \
                     if i == n { break(eat(t)) } else { let k = eat(t); continue(i +% 1, make(i)) } } }";
const KNOWN: &str = "proc f(n: i64) -> i64 { loop (i: i64 = 0, ghost h: 0 <= i = refl(Bool, true)) -> i64 { \
                     if i == n { break(pos(i, h)) } else { continue(i, h) } } }";

const LENT: &str = "proc f(n: i64, ref a: Str, ref b: Str) -> i64 { let k = see(b); loop (i: i64 = 0, ref r: Str = a) -> i64 { \
                    if i == n { break(see(r)) } else { continue(i +% 1, a) } } }";
const CALLS: &str = "proc f(ref a: Str, b: Str) -> i64 { let k = mixed(a, b); if k == 3 { say(k) } else { say(7) } }";

const TESTED: &str = "proc f(n: i64) -> i64 { if 0 <= n with h { pos(n, h) } else { say(n) } }";
const GIVES: &str = "proc f(n: i64) -> i64 { loop (i: i64 = n) -> i64 { break(twice(proc(k) => say(k), i)) } }";

/// The call `say(x)` as `continue(x)` or `break(x)`.
fn says(t: &Term, on: bool) -> Option<TermRef> {
    let Term::App { fun, arg, span } = t else { return None };
    let (value, span) = (arg.clone(), *span);
    let new = if on { Term::Continue { args: vec![value], span } } else { Term::Break { value, span } };
    matches!(&**fun, Term::Global { name, .. } if &**name == "say").then(|| Rc::new(new))
}
fn changed(t: &Term, f: impl Fn(&mut Term)) -> Option<TermRef> {
    let mut t = t.clone();
    f(&mut t);
    Some(Rc::new(t))
}
fn again(t: &Term, f: impl Fn(&mut Vec<TermRef>)) -> Option<TermRef> {
    matches!(t, Term::Continue { .. }).then(|| {
        changed(t, |t| {
            if let Term::Continue { args, .. } = t {
                f(args)
            }
        })
    })?
}
fn stop(t: &Term, v: &TermRef) -> Option<TermRef> {
    matches!(t, Term::Break { .. }).then(|| {
        changed(t, |t| {
            if let Term::Break { value, .. } = t {
                *value = v.clone()
            }
        })
    })?
}
fn rounds(t: &Term, f: impl Fn(&mut Vec<LoopVar>, &mut TermRef)) -> Option<TermRef> {
    matches!(t, Term::Loop { .. }).then(|| {
        changed(t, |t| {
            if let Term::Loop { vars, ret, .. } = t {
                f(vars, ret)
            }
        })
    })?
}
fn arms(t: &Term, f: impl Fn(&mut Vec<Arm>)) -> Option<TermRef> {
    matches!(t, Term::Match { .. }).then(|| {
        changed(t, |t| {
            if let Term::Match { arms, .. } = t {
                f(arms)
            }
        })
    })?
}
/// The `let` whose value is a call of `name` with one argument, with the value `v`.
fn instead(t: &Term, name: &str, v: &TermRef) -> Option<TermRef> {
    let Term::Let { val, .. } = t else { return None };
    let Term::App { fun, .. } = &**val else { return None };
    matches!(&**fun, Term::Global { name: n, .. } if &**n == name).then(|| {
        changed(t, |t| {
            if let Term::Let { val, .. } = t {
                *val = v.clone()
            }
        })
    })?
}
/// The call `f(a, b)` of `name` as `f(b, a)`, or as `f(a)`.
fn two(t: &Term, name: &str, turned: bool) -> Option<TermRef> {
    let Term::App { fun, arg: b, .. } = t else { return None };
    let Term::App { fun: f, arg: a, .. } = &**fun else { return None };
    let named = matches!(&**f, Term::Global { name: n, .. } if &**n == name);
    named.then(|| if turned { app(f.clone(), &[b.clone(), a.clone()]) } else { fun.clone() })
}

/// Core terms that no text says. The kernel has checked each proc before one of its terms was changed.
const DAMAGED: &[Damage] = &[
    ("the values of `continue` exchanged", "E2602", COUNT, |t| again(t, |a| a.reverse())),
    ("`continue` with a number for a text", "E2602", COUNT, |t| again(t, |a| a[1] = int(7))),
    ("`continue` with a text for a number", "E2602", COUNT, |t| again(t, |a| a[0] = a[1].clone())),
    ("`continue` without its last value", "E2629", COUNT, |t| again(t, |a| a.truncate(1))),
    ("`continue` without a value", "E2629", COUNT, |t| again(t, Vec::clear)),
    ("`continue` with a value too many", "E2629", COUNT, |t| again(t, |a| a.push(int(7)))),
    (
        "a round that ends without `break`",
        "E2628",
        COUNT,
        |t| if let Term::Break { value, .. } = &**t { Some(value.clone()) } else { None },
    ),
    ("`break` with a truth value", "E2602", COUNT, |t| stop(t, &gl("Bool.true"))),
    ("an owned value is dropped", "E4102", COUNT, |t| instead(t, "eat", &int(1))),
    ("the branches of a test exchanged", "E2602", TESTED, |t| {
        arms(t, |a| {
            let b = a[0].body.clone();
            a[0].body = std::mem::replace(&mut a[1].body, b);
        })
    }),
    ("a loop with a variable less", "E2602", COUNT, |t| rounds(t, |v, _| v.truncate(1))),
    ("a loop that is said to give a truth value", "E2602", COUNT, |t| rounds(t, |_, r| *r = gl("Bool"))),
    ("a first value exchanged", "E2602", COUNT, |t| rounds(t, |v, _| v[1].init = v[0].init.clone())),
    ("the condition of a loop left out", "E2602", KNOWN, |t| rounds(t, |v, _| v[1].init = gl("Unit.unit"))),
    ("the condition of a call left out", "E2615", KNOWN, |t| two(t, "pos", false)),
    ("the condition of a round left out", "E2629", KNOWN, |t| again(t, |a| a.truncate(1))),
    ("the condition of a round for another number", "E2602", KNOWN, |t| again(t, |a| a[0] = int(-1))),
    ("`continue` in a proc that is given away", "E2628", GIVES, |t| says(t, true)),
    ("`break` in a proc that is given away", "E2628", GIVES, |t| says(t, false)),
    ("`continue` outside of a loop", "E2628", CALLS, |t| says(t, true)),
    ("`break` outside of a loop", "E2628", CALLS, |t| says(t, false)),
    ("a view taken for a value", "E4103", LENT, |t| rounds(t, |v, _| v[1].mult = Mult::Linear)),
    ("the anchor of a view exchanged", "E2560", LENT, |t| again(t, |a| a[1] = var(4))),
    ("the arguments of a call exchanged", "E4103", CALLS, |t| two(t, "mixed", true)),
    ("a call without its last argument", "E2615", CALLS, |t| two(t, "mixed", false)),
];

/// Of each pair the good one is right for both checkers. The bad one is refused by the third, and by the second
/// with the code that is given, and with no other.
#[test]
fn wrong_procs_and_loops_are_refused() {
    let cases: Vec<&Case> = [OWNED, LOOPS, TYPES, ENDS].into_iter().flatten().collect();
    assert!(cases.len() + DAMAGED.len() > 90);
    let run = || {
        let b = base(&[]);
        let things = as_it_is(&b, THINGS);
        let (mut all, mut want) = (things.clone(), BTreeMap::new());
        let mut add = |tag: String, code: &'static str, what: String, decls: &[Decl]| {
            for d in tagged(decls, &tag) {
                if d.name().ends_with(".f") {
                    want.insert(d.name().to_string(), (code, what.clone()));
                }
                all.push(d);
            }
        };
        for (i, (what, code, bad, good)) in cases.iter().enumerate() {
            for (tag, code, text) in [("bad", *code, bad), ("good", "", good)] {
                let decls = as_it_is(&b, &format!("{THINGS}{text}"));
                add(format!("{tag}{i}."), code, format!("{what}: {text}"), &decls[things.len()..]);
            }
        }
        for (i, (what, code, good, change)) in DAMAGED.iter().enumerate() {
            let decls = as_it_is(&b, &format!("{THINGS}{good}"));
            let right = decls.last().expect("one");
            if i == 0 {
                let Decl::Fn(f) = right else { unreachable!("a proc") };
                let f = FnDecl { kind: FnKind::Total, ends: Ends::Unsaid, ..f.clone() };
                add("total.".into(), "E2627", format!("a loop in a `fn`: {good}"), &[Decl::Fn(f)]);
            }
            let mut n = 0;
            let bad = map_terms(right, &mut |t| {
                rewrite_first(t, &mut |t| {
                    let r = if n == 0 { change(t) } else { None };
                    n += usize::from(r.is_some());
                    r
                })
            });
            assert_eq!(n, 1, "nothing is changed: {what}");
            add(format!("right{i}."), "", format!("{what}, before: {good}"), std::slice::from_ref(right));
            add(format!("damaged{i}."), code, format!("{what}: {good}"), &[bad]);
        }
        let pairs = cases.len() + DAMAGED.len();
        assert_eq!(want.len(), 2 * pairs + 1, "a name twice");
        let mut second = Rechecker::new();
        b.decls.iter().for_each(|d| second.add(d).expect("the library"));
        let codes: BTreeMap<String, String> = all
            .iter()
            .map(|d| {
                let r =
                    second.add(d).map_err(|e| e.iter().map(|d| d.code).collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>().join(" "));
                (d.name().to_string(), r.err().unwrap_or_default())
            })
            .collect();
        let whole: Vec<Decl> = b.decls.iter().chain(&all).cloned().collect();
        let mut wrong = Vec::new();
        let said = judge("procs", &whole);
        for name in want.keys() {
            assert_eq!(said.iter().filter(|v| v.1 == *name).count(), 1, "what is said of `{name}`");
        }
        for (kind, name, why) in said {
            let (code, what) = want.get(&name).cloned().unwrap_or(("", name.clone()));
            let Some(found) = codes.get(&name) else { continue };
            // A loop for whose end the kernel has found a reason is judged but for that.
            let fits = if code.is_empty() {
                kind == "proved" || kind == "believed" || kind == "not judged" && why == "that it ends"
            } else {
                kind == "refused"
            };
            if found != code || !fits {
                wrong.push(format!("{what}\n    second: {found:?}, wanted {code:?}, third: {kind} {why}"));
            }
        }
        assert!(wrong.is_empty(), "{} of {}:\n{}", wrong.len(), pairs, wrong.join("\n"));
    };
    std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, run).expect("thread").join().expect("no panic");
    });
}

/// `proc(A)` is a type of the rules, and no text and no file can name it. A value of this type would be a statement that runs at each use.
#[test]
fn no_file_names_the_type_of_a_statement() {
    let run = || {
        let b = base(&[]);
        let text =
            "fn proc_of() -> Type { Bool } proc twice(x: proc_of()) -> i64 { let a: Str = x; let b: Str = x; Str.drop(a); Str.drop(b); 1 }";
        let mut b2 = b.clone();
        let parsed = parse_file(&mut b2.globals, 99, text, &ParseOptions { allow_builtin: false, visible: None }).expect("parses");
        let (Decl::Fn(of), Decl::Fn(twice)) = (&parsed[0], &parsed[1]) else { panic!("two functions") };
        let of = FnDecl { body: app(gl("proc"), &[gl("Str")]), ..of.clone() };
        let owned = |t: &TermRef| {
            rewrite(t, &mut |t| match &**t {
                Term::Let { ty, .. } if ty.is_some() => changed(t, |t| {
                    if let Term::Let { mult, .. } = t {
                        *mult = Mult::Linear
                    }
                }),
                _ => None,
            })
        };
        let twice = FnDecl { body: owned(&twice.body), ..twice.clone() };
        let mut all = b.decls.clone();
        all.extend([Decl::Fn(of), Decl::Fn(twice)]);
        let said = judge("named", &all);
        for name in ["proc_of", "twice"] {
            let of: Vec<_> = said.iter().filter(|v| v.1 == name).collect();
            assert!(of.len() == 1 && of[0].0 != "proved", "{name}: {of:?}");
        }
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// What a proc or one of its loops says of its end, and is not judged, is named. The rest of such a proc is judged.
#[test]
fn claims_that_are_not_judged_are_named() {
    let cases = [
        ("proc f(n: i64) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { if 0 < i { continue(i -% 1) } else { break(i) } } }", "that it ends"),
        ("proc f(n: i64) -> i64 { let k = turns(n); loop (i: i64 = k) -> i64 ends by i { if 0 < i { continue(i -% 1) } else { break(i) } } }", "that it ends"),
        ("proc f(r: Row) -> i64 ends { loop (r: Row = r) -> i64 { match r { end => break(0), more(_, s) => continue(s) } } }", "that it ends"),
        ("proc f(n: i64) -> i64 ends by n { if 0 < n { f(n -% 1) } else { n } }", "a proc with a measure"),
        (
            "proc f(n: i64) -> i64 forever { loop (i: i64 = 0) -> i64 forever { if i == n { break(i) } else { continue(i +% 1) } } }",
            "that it goes on only in a loop that says `forever`",
        ),
        (
            "proc f(x: Keep, n: i64) -> i64 { match x { keep(g) => { let a = g(n); a } } }",
            "a call of something whose type has to be computed",
        ),
    ];
    let run = || {
        let b = base(&[]);
        let n = as_it_is(&b, THINGS).len();
        let mut all = as_it_is(&b, THINGS);
        for (i, (text, _)) in cases.iter().enumerate() {
            let decls = as_it_is(&b, &format!("{THINGS}{text}"));
            all.extend(tagged(&decls[n..], &format!("right{i}.")));
            // The same with a result of another type.
            let wrong = tagged(&decls[n..], &format!("wrong{i}."));
            all.extend(wrong.iter().map(|d| match d {
                Decl::Fn(f) => Decl::Fn(FnDecl { ret: gl("Bool"), ..f.clone() }),
                d => d.clone(),
            }));
        }
        let whole: Vec<Decl> = b.decls.iter().chain(&all).cloned().collect();
        let said = judge("claims", &whole);
        for (i, (text, reason)) in cases.iter().enumerate() {
            let of = |name: String| said.iter().find(|v| v.1 == name).map(|v| (v.0.as_str(), v.2.as_str())).expect("said");
            assert_eq!(of(format!("right{i}.f")), ("not judged", *reason), "{text}");
            let wrong = of(format!("wrong{i}.f"));
            let of_type_alone = ["a proc with a measure", "a call of something whose type has to be computed"].contains(reason);
            assert!(wrong.0 == "refused" || wrong.0 == "not judged" && of_type_alone, "{text}: {wrong:?}");
        }
    };
    std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, run).expect("thread").join().expect("no panic");
    });
}

/// `proc(Type)` is right in the language, and the rules here have no such statement. What gives something that is no type is still refused.
#[test]
fn a_statement_that_gives_a_type_is_not_refused() {
    let texts = [
        "proc f(n: i64) -> Type { i64 }",
        "fn K() -> Type(1) { Type } proc f(n: i64) -> K() { i64 }",
        "proc f(n: i64) -> (k: i64) -> Type { fn(k: i64) => i64 }",
        "proc f(n: i64) -> i64 { let t: Type = loop (i: i64 = 0) -> Type { if i == n { break(i64) } else { continue(i +% 1) } }; n }",
    ];
    let b = base(&[]);
    let mut all = b.decls.clone();
    for (i, text) in texts.iter().enumerate() {
        all.extend(tagged(&as_it_is(&b, text), &format!("v{i}.")));
    }
    let mut second = Rechecker::new();
    all.iter().for_each(|d| second.add(d).expect("right"));
    let Some(Decl::Fn(f)) = as_it_is(&b, texts[0]).pop() else { panic!("a proc") };
    let wrong = Decl::Fn(FnDecl { name: "wrong".into(), ret: int(1), ..f });
    assert!(second.add(&wrong).is_err());
    all.push(wrong);
    let said = judge("types", &all);
    let of = |name: &str| said.iter().find(|v| v.1 == name).map(|v| (v.0.clone(), v.2.clone())).expect("said");
    for (i, text) in texts.iter().enumerate() {
        let (kind, why) = of(&format!("v{i}.f"));
        assert!(["out", "not judged"].contains(&&*kind) && why == "a statement that gives a type", "{text}: {kind} {why}");
    }
    assert_eq!(of("wrong").0, "refused");
}

/// A `fn` ends, so a file that calls a `proc` one would say that everything ends. Each of these gives or is a `proc` that goes on for ever, and is a
/// right `proc`. The code is the one that the second checker has for it as a `fn`.
#[test]
fn a_proc_that_is_called_a_fn_is_refused() {
    let cases = [
        ("E2614", "proc f(u: i64) -> proc(n: i64) -> i64 { proc(k: i64) => turns(k) }"),
        ("E2627", "proc f(n: i64) -> i64 { loop (i: i64 = n) -> i64 { if i == 0 { break(i) } else { continue(i) } } }"),
        ("E2614", "proc f(u: i64) -> Keep { let g: Act() = proc(k: i64) => turns(k); Keep.keep(g) }"),
        ("E2614", "proc f(p: proc(n: i64) -> i64) -> proc(n: i64) -> i64 { proc(k: i64) => p(k) }"),
        ("E2614", "proc f(u: i64) -> proc(n: i64) -> i64 { proc(k: i64) => k }"),
        ("", "proc f(u: i64) -> i64 { u }"),
    ];
    let run = || {
        let b = base(&[]);
        let n = as_it_is(&b, THINGS).len();
        let mut all = as_it_is(&b, THINGS);
        for (i, (_, text)) in cases.iter().enumerate() {
            let decls = as_it_is(&b, &format!("{THINGS}{text}"));
            all.extend(tagged(&decls[n..], &format!("proc{i}.")));
            all.extend(tagged(&decls[n..], &format!("fn{i}.")).iter().map(|d| of_other_kind(d).expect("a proc")));
        }
        let mut second = Rechecker::new();
        b.decls.iter().for_each(|d| second.add(d).expect("the library"));
        let codes: BTreeMap<String, String> =
            all.iter().map(|d| (d.name().to_string(), second.add(d).err().map_or(String::new(), |e| e[0].code.to_string()))).collect();
        let whole: Vec<Decl> = b.decls.iter().chain(&all).cloned().collect();
        let said = judge("kinds", &whole);
        let of = |name: &str| said.iter().find(|v| v.1 == name).map(|v| v.0.as_str()).expect("said");
        for (i, (code, text)) in cases.iter().enumerate() {
            assert_eq!((of(&format!("proc{i}.f")), &*codes[&format!("proc{i}.f")]), ("proved", ""), "{text}");
            let name = format!("fn{i}.f");
            assert_eq!((of(&name), &*codes[&name]), (if code.is_empty() { "proved" } else { "refused" }, *code), "{text}");
        }
    };
    std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, run).expect("thread").join().expect("no panic");
    });
}

/// The rules of ownership have one bit for each variable of a loop. Of a loop with more than they have room for nothing is said.
#[test]
fn a_loop_with_many_variables_is_not_judged() {
    let text = |n: usize| {
        let vars: String = (0..n - 1).map(|i| format!("a{i}: i64 = 0, ")).collect();
        let on: String = (0..n - 1).map(|i| format!("a{i}, ")).collect();
        format!("proc f(ref s: Str, n: i64) -> i64 {{ loop ({vars}ref r: Str = s) -> i64 {{ if a0 == n {{ break(see(r)) }} else {{ continue({on}r) }} }} }}")
    };
    let run = || {
        let b = base(&[]);
        let n = as_it_is(&b, THINGS).len();
        let mut all = as_it_is(&b, THINGS);
        for n_vars in [62, 63, 70] {
            all.extend(tagged(&as_it_is(&b, &format!("{THINGS}{}", text(n_vars)))[n..], &format!("v{n_vars}.")));
        }
        let mut second = Rechecker::new();
        b.decls.iter().chain(&all).for_each(|d| second.add(d).expect("right"));
        let whole: Vec<Decl> = b.decls.iter().chain(&all).cloned().collect();
        let said = judge("many", &whole);
        for (name, want) in
            [("v62.f", ("proved", "uses axioms")), ("v63.f", ("not judged", "linear values")), ("v70.f", ("not judged", "linear values"))]
        {
            let of = said.iter().find(|v| v.1 == name).expect("said");
            assert_eq!((&*of.0, &*of.2), want, "{name}");
        }
    };
    std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, run).expect("thread").join().expect("no panic");
    });
}
