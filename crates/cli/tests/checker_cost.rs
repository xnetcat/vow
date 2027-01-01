//! What small programs that are made to be large for the checkers take: the memory that a first check by both holds at most, and the
//! blocks that it asks for. Neither depends on the machine. People check the code of others, in an editor and in CI.

mod common;
use common::root;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use vow_cli::{check_loaded, load, new_checker, FIRST_USER_FILE};

struct Counting;

thread_local! {
    static BLOCKS: Cell<u64> = const { Cell::new(0) };
    static HELD: Cell<i64> = const { Cell::new(0) };
    static MOST: Cell<i64> = const { Cell::new(0) };
}

fn count(more: usize, less: usize) {
    BLOCKS.with(|b| b.set(b.get() + 1));
    let held = HELD.with(|h| {
        h.set(h.get() + more as i64 - less as i64);
        h.get()
    });
    MOST.with(|m| m.set(m.get().max(held)));
}

// SAFETY: all of it is done by `System`.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(layout.size(), 0);
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        count(0, layout.size());
        unsafe { System.dealloc(block, layout) }
    }
    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        count(size, layout.size());
        unsafe { System.realloc(block, layout, size) }
    }
}

#[global_allocator]
static MEMORY: Counting = Counting;

#[derive(Debug, Clone)]
struct Cost {
    /// The most that was held, in MB.
    megabytes: i64,
    /// Blocks taken and given back, in thousands.
    blocks: u64,
    codes: Vec<&'static str>,
}

/// The cost of a first check of the program `text`, on a thread that has done nothing yet.
fn cost(text: &str) -> Cost {
    let (root, text) = (root().join("checker_cost.vow"), text.to_string() + "\nproc main() -> i64 { 0 }\n");
    let run = move || {
        vow_kernel::with_big_stack(move || {
            BLOCKS.with(|b| b.set(0));
            HELD.with(|h| h.set(0));
            MOST.with(|m| m.set(0));
            let loaded =
                load::load(&root.to_string_lossy(), Some(text), FIRST_USER_FILE).unwrap_or_else(|_| panic!("the program is not read"));
            let checked = check_loaded(new_checker(true, true), &loaded);
            let codes = checked.diags.iter().map(|d| d.code).collect();
            Cost { megabytes: MOST.with(Cell::get) >> 20, blocks: BLOCKS.with(Cell::get) / 1000, codes }
        })
    };
    std::thread::spawn(run).join().expect("no panic")
}

/// Checks that `text` is accepted, or refused with the code `code`, within these limits.
fn within(name: &str, text: &str, code: Option<&str>, megabytes: i64, thousands: u64) {
    let c = cost(text);
    println!("{name}: {c:?}");
    assert_eq!(c.codes.first().copied(), code, "{name}: {c:?}");
    assert!(c.megabytes <= megabytes && c.blocks <= thousands, "{name}: {c:?}, and {megabytes} MB and {thousands} thousand are allowed");
}

const PAIR: &str = "type P(A: Type, B: Type) { p(a: A, b: B) }\n";

/// `let x1 = P.p(x0, x0); let x2 = P.p(x1, x1); ..`, whose types double.
fn doubling(params: &str, levels: usize) -> String {
    let lets = |i: usize| format!("  let x{i} = P.p(x{0}, x{0});\n", i - 1);
    format!("fn f({params}) -> i64 {{\n{}  7\n}}\n", (1..=levels).map(lets).collect::<String>())
}

#[test]
fn equal_types_are_kept_once() {
    // As trees the types of these have 400,000 parts together.
    within("numbers", &(PAIR.to_string() + &doubling("x0: i64", 16)), None, 30, 2_000);
    within("a type parameter", &(PAIR.to_string() + &doubling("ghost A: Type, x0: A", 16)), None, 30, 2_000);
    let instances = "interface Size(T: Type) { fn size(x: T) -> i64; }
        instance Size(i64) { fn size(x) { 1 } }
        instance Size(P(A: Type, B: Type)) where A: Size, B: Size { fn size(x) { 2 } }\n";
    let used = doubling("x0: i64", 12).replace("  7\n", "  Size.size(x12)\n");
    within("instances", &(PAIR.to_string() + instances + &used), None, 30, 2_000);
}

/// The steps that one declaration may take count each use of a type as if it was written out. So there is an end, and it does not
/// take the memory that the types would.
#[test]
fn a_declaration_has_a_bound() {
    let wide: String = (0..100).map(|i| format!("  let y{i} = P.p(x16, x{});\n", i % 16)).collect();
    let text = PAIR.to_string() + &doubling("x0: i64", 16).replace("  7\n", &(wide + "  7\n"));
    within("a hundred of them", &text, Some("E2038"), 30, 2_000);
    within("too large", &(PAIR.to_string() + &doubling("x0: i64", 40)), Some("E2025"), 30, 2_000);
}

/// Equal parts are only shared where they mean the same: `x` is another variable in each function and each arm.
#[test]
fn types_in_other_scopes_are_not_mixed_up() {
    let text = |last: &str| {
        format!(
            "{PAIR}type Q {{ q(n: i64) }}
            fn f(ghost A: Type, ghost B: Type, a: A, b: B) -> P(P(P(A, B), P(A, B)), P(P(A, B), P(A, B))) {{
              let x = P.p(a, b); let y = P.p(x, x); P.p(y, y)
            }}
            fn g(ghost B: Type, ghost A: Type, b: B, a: A) -> P(P(P({last}), P(A, B)), P(P(A, B), P(A, B))) {{
              let x = P.p(a, b); let y = P.p(x, x); P.p(y, y)
            }}"
        )
    };
    assert_eq!(cost(&text("A, B")).codes, [""; 0]);
    assert!(!cost(&text("B, A")).codes.is_empty());
}

#[test]
fn an_interface_with_many_laws_takes_memory_with_their_number() {
    let laws = |n: usize| {
        let law = |i| format!("  law l{i}(a: T, b: T) -> Eq(T, op(a, b), op(b, a));\n");
        format!("interface Many(T: Type) {{\n  fn op(a: T, b: T) -> T;\n{}}}\n", (0..n).map(law).collect::<String>())
    };
    within("300 laws", &laws(300), None, 80, 10_000);
    let functions: String = (0..300).map(|i| format!("  fn f{i}(a: T, b: T) -> T;\n")).collect();
    within("300 functions", &format!("interface Many(T: Type) {{\n{functions}}}\n"), None, 30, 4_000);
}

/// A member has the laws right before it, and those further up that it names, with what these name.
#[test]
fn a_member_has_what_it_names() {
    let text = |used: &str| {
        let many: String = (0..60).map(|i| format!("  law l{i}(a: T) -> op(a, a) || !op(a, a);\n")).collect();
        format!(
            "fn need(x: i64, ghost ok: 0 < x) -> i64 {{ x }}
            interface I(T: Type) {{
              fn size(a: T) -> i64;
              fn op(a: T, b: T) -> Bool;
              law pos(a: T) -> 0 < size(a);
            {many}
              law last(a: T) -> Eq(i64, need(size(a), {used}), size(a));
            }}
            instance I(i64) {{ fn size(a) {{ 1 }} fn op(a, b) {{ a <= b }} }}\n"
        )
    };
    assert_eq!(cost(&text("pos(a)")).codes, [""; 0]);
    // Without its name it is too far away.
    assert_eq!(cost(&text("auto")).codes.first(), Some(&"E2035"));
}

/// What is no data type applied to numbers, variables and names is not kept once. The kernel stops when it has written too much of it.
#[test]
fn what_is_not_kept_once_has_a_limit() {
    const N: &str = "type N(n: i64) { n(x: i64) }\n";
    let sum = |levels| format!("{PAIR}{N}{}", doubling("m: i64, x0: N(m +% 1)", levels));
    let function = |levels| format!("{PAIR}{}", doubling("m: i64, x0: P(i64, (h: m == 3) -> i64)", levels));
    within("a sum", &sum(12), None, 150, 5_000);
    within("a sum, too often", &sum(18), Some("E2025"), 500, 30_000);
    within("a function type", &function(12), None, 150, 5_000);
    within("a function type, too often", &function(18), Some("E2025"), 500, 30_000);
    // Types with many variables are kept.
    for (many, levels) in [(9, 16), (64, 8)] {
        let names: Vec<String> = (0..many).map(|i| format!("A{i}")).collect();
        let ghost: String = names.iter().map(|n| format!("ghost {n}: Type, ")).collect();
        let lets = doubling(&format!("{ghost}x0: Q({})", names.join(", ")), levels);
        let text = format!("{PAIR}type Q({}: Type) {{ q(n: i64) }}\n{lets}", names.join(": Type, "));
        within(&format!("{many} variables"), &text, None, 30, 3_000);
    }
}

/// A type that is kept has its variables. Behind a function that is applied, one of them is a number.
#[test]
fn a_type_that_is_kept_counts_only_where_its_variables_are_themselves() {
    let ty = |i: usize| (0..i).fold("N(3)".to_string(), |t, _| format!("P({t}, {t})"));
    let text = |last: String| {
        format!(
            "{PAIR}type N(n: i64) {{ n(x: i64) }}
             fn t(x: N(3)) -> i64 {{
               let g = fn(m: i64, x: N(m)) => {{ let a = P.p(x, x); let b = P.p(a, a); P.p(b, b) }};
               let z: {last} = g(3, x);
               7
             }}"
        )
    };
    assert_eq!(cost(&text(ty(3))).codes, [""; 0]);
    assert_ne!(cost(&text(ty(3).replace('3', "4"))).codes, [""; 0]);
}

#[test]
fn derived_equality_does_not_double() {
    let ty = |i: usize| format!("type T{i} {{ a(x: T{0}, y: T{0}), b }} derive (eq)\n", i - 1);
    let text = format!("type T0 {{ a(x: i64), b }} derive (eq)\n{}", (1..=14).map(ty).collect::<String>());
    within("14 levels", &text, None, 30, 2_000);
    // The second constructor has one field, so its arm is the call for that and no `&&` of two. Then the types took twice as much for
    // each level, and from the thirteenth and the tenth on the proofs that `derive` writes were refused.
    let one = |i: usize, a: &str| format!("type T{i} {{ a({}), b(y: T{1}) }} derive (eq)\n", a.replace('#', &format!("T{}", i - 1)), i - 1);
    for (name, a) in [("two fields and one", "x: #, y: #"), ("three fields and one", "x: #, y: #, z: #"), ("one and one", "x: #")] {
        let text = format!("type T0 {{ a(x: i64), b }} derive (eq)\n{}", (1..=20).map(|i| one(i, a)).collect::<String>());
        within(name, &text, None, 30, 2_000);
    }
}

/// What is written for a goal about calls that end in each other is equal to what stands there, for true and for false ones.
#[test]
fn a_call_that_an_arm_ends_in_is_written_as_itself() {
    let with = |goal: &str| {
        cost(&format!(
            "type A {{ a(x: i64), b }} derive (eq)
             type B {{ a(x: A, y: A), b(y: A) }} derive (eq)
             type C {{ a(x: B, y: B), b(y: B) }} derive (eq)
             fn t(p: A, q: A, r: A, h: C.eq(C.b(B.b(p)), C.b(B.b(q))), k: C.eq(C.a(B.b(p), B.b(q)), C.a(B.b(q), B.b(r)))) -> {goal} {{ auto }}"
        ))
        .codes
    };
    for goal in ["A.eq(p, q)", "B.eq(B.b(p), B.b(q))", "C.eq(C.b(B.b(p)), C.b(B.b(q)))", "A.eq(q, r)", "B.eq(B.a(p, q), B.a(q, r))"] {
        assert_eq!(with(goal), [""; 0], "{goal}");
    }
    for goal in ["Eq(Bool, A.eq(p, q), false)", "Eq(Bool, C.eq(C.b(B.b(p)), C.a(B.b(q), B.b(q))), true)", "B.eq(B.b(p), B.a(p, q))"] {
        assert_ne!(with(goal), [""; 0], "{goal}");
    }
}

/// `e18(0)` calls `e0` 2^18 times, each time with what the call before gave.
#[test]
fn both_checkers_compute_a_long_chain_of_calls() {
    let calls = |last: i64| {
        let e: String = (1..=18).map(|i| format!("fn e{i}(x: i64) -> i64 {{ e{0}(e{0}(x)) }}\n", i - 1)).collect();
        format!("fn e0(x: i64) -> i64 {{ x + 1 }}\n{e}fn t() -> Eq(i64, e18(0), {last}) {{ auto }}")
    };
    within("a chain", &calls(1 << 18), None, 250, 30_000);
    assert_eq!(cost(&calls((1 << 18) + 1)).codes, ["E2035"]);
}

/// The search for a proof writes out each call in a call. It once did so for all of them before it saw that they are too many.
#[test]
fn a_search_about_many_calls_in_each_other_stays_small() {
    let e: String = (1..=12).map(|i| format!("fn e{i}(x: i64) -> i64 {{ e{0}(e{0}(x)) }}\n", i - 1)).collect();
    let text = format!("fn e0(x: i64) -> i64 {{ x + 1 }}\n{e}fn t(x: i64) -> Eq(i64, e12(x), x + 4096) {{ auto }}");
    let c = cost(&text);
    assert!(c.megabytes <= 300, "{c:?}");
}

/// Each sum that has to fit is a goal, and the facts for it are looked for among all variables. One whose type is a data type states none.
#[test]
fn a_variable_that_states_nothing_costs_a_sum_nothing() {
    let with = |variables: usize| {
        let others: String = (0..variables).map(|i| format!(", p{i}: P(A, P(B, A))")).collect();
        let sums: String = (1..=100).map(|i| format!("  let x{i} = x{} + 1;\n", i - 1)).collect();
        cost(&format!("{PAIR}fn f(ghost A: Type, ghost B: Type, x0: i64{others}) -> i64 where 0 <= x0 && x0 <= 9 {{\n{sums}  x100\n}}\n"))
    };
    let (few, many) = (with(1), with(101));
    assert!(few.codes.is_empty() && many.codes.is_empty(), "{few:?} {many:?}");
    assert!(many.blocks <= few.blocks + 100, "{few:?} {many:?}");
}

/// What `auto` writes for an arm has both sides of the goal in every step, and in them the functions with all of their arms. Written out in
/// each place that was most of what a check held.
#[test]
fn what_proofs_have_in_common_is_kept_once() {
    let n = 14;
    let arms = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(", ");
    let text = format!(
        "type T {{ {} }}
         fn of(t: T) -> T {{ match t {{ {} }} }}
         fn says(a: T, b: T) -> i64 {{ match a {{ c0(_, _) => 1, c1(_, _) => 2, _ => match b {{ c2(_, _) => 3, c3(_, _) => 4, _ => 5 }} }} }}
         fn same(t: T, a: T, u: T, q: T, is: Eq(T, of(t), u), too: Eq(T, of(a), q)) -> Eq(i64, says(t, a), says(u, q)) {{
           match t {{ c0(_, _) => auto, c1(_, _) => auto, _ => match a {{ c2(_, _) => auto, c3(_, _) => auto, _ => auto }} }}
         }}",
        arms(&|i| if i == 5 { "c5(n: i64, m: i64)".into() } else { format!("c{i}(a: T, b: T)") }),
        arms(&|i| if i == 5 { "c5(n, m) => T.c5(n, m)".into() } else { format!("c{i}(a, b) => T.c{i}(of(a), of(b))") }),
    );
    within("equal proofs", &text, None, 20, 20_000);
}

/// A function that looks at two values of a type with many constructors has an arm for each pair. To compute one call takes the arms that are
/// chosen, and not a copy of all.
#[test]
fn arms_that_are_not_taken_are_not_written() {
    let n = 20;
    let arms = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(", ");
    let inner = |i: usize| arms(&|j| format!("c{j}(m, v) => both(u, v, x, k + m * {})", i * j));
    let value = |by: usize| (0..60).fold("T.end".to_string(), |t, i| format!("T.c{}(y, {t})", (i * by) % n));
    let text = format!(
        "type T {{ end, {} }}
         fn both(a: T, b: T, x: i64, k: i64) -> i64 {{ let z = x + k; match a {{ end => z, {} }} }}
         fn t(x: i64, y: i64, ok: y == 0) -> Eq(i64, both({}, {}, x, 0), x) {{ auto }}",
        arms(&|i| format!("c{i}(n{i}: i64, t{i}: T)")),
        arms(&|i| format!("c{i}(n, u) => match b {{ end => z, {} }}", inner(i))),
        value(3),
        value(7)
    );
    within("many arms", &text, None, 20, 3_000);
}
