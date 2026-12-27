//! `instance std.Ord(D) by derive` and the laws of `instance std.Equal(D) by derive`, as text.
//!
//! An order compares the constructors in the order in which the type has them, then the fields from
//! the left, each by the instance of its type. The proofs follow the same way, so none has to look
//! into the comparison of a field: for each field the lemma `std.order_of` or `std.same_of` says how
//! the six comparisons of three values go together, and `std.order_first` or `std.same_both` puts
//! that of a field in front of that of the fields after it. The text goes through both checkers like
//! that of a person, so a mistake here is an error and not a false law.
//!
//! A type can have a constructor with any name, `a0` and `fact_1` too. So the text calls constructor `n` `ctor_n`, and
//! [`meant`] gives each variable a name that no file can have.

use vow_core::builtins::{BOOL, REFINED_VALUE};

use crate::derive::Shape;

/// The most constructors of a type for which laws are derived whose proofs have an arm for each three of them: checking a
/// declaration takes a limited number of steps.
const CONSTRUCTORS: usize = 24;
/// The most squares of the numbers of fields, which the proof for a constructor grows with.
const SQUARES: usize = 2500;

/// The words for one of the two interfaces.
struct Words {
    member: &'static str,
    /// The comparison of a field in front of that of the others.
    both: &'static str,
    lemma: &'static str,
    one: &'static str,
    /// That one comparison follows from two others.
    step: &'static str,
}

const ORDER: Words =
    Words { member: "std.Ord.le", both: "std.order_by", lemma: "std.order_first", one: "std.order_of", step: "std.order_step" };
const SAME: Words = Words { member: "std.Equal.eq", both: "std.both", lemma: "std.same_both", one: "std.same_of", step: "std.same_step" };

/// Three values, the last of which may be the second one again.
const THREE: [&str; 3] = ["a", "b", "c"];
const TWO: [&str; 3] = ["a", "b", "b"];

/// The pairs of three values in the order of the parameters of the lemmas.
const PAIRS: [(usize, usize); 6] = [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)];

/// What the word `word` of the text stands for in the program: a constructor of `shape`, or a variable. `None` for every
/// other word, which is a word of the language or the name of something in the library.
pub(super) fn meant(word: &str, shape: &Shape) -> Option<String> {
    if let Some(n) = word.strip_prefix("ctor_") {
        return Some(shape.ctors.get(n.parse::<usize>().ok()?)?.0.clone());
    }
    let is_field = |v: &str| word.strip_prefix(v).is_some_and(|n| n.bytes().all(|b| b.is_ascii_digit()));
    (matches!(word, "p" | "fact_1" | "fact_2") || THREE.into_iter().any(is_field)).then(|| format!("%{word}"))
}

/// A field that is compared: its place, and how to get from its value to the one that is compared. A comparison of refinements
/// is one of the values in them, which `x.self` reads. A `match` would not do here: the condition of the constructor
/// mentions the field, and cannot follow it into the arm.
#[derive(Clone)]
struct Field {
    place: usize,
    inside: String,
}

impl Field {
    /// What is compared of the value whose variables start with `x`.
    fn of(&self, x: &str) -> String {
        format!("{x}{}{}", self.place, self.inside)
    }
}

/// The constructor `ctor` with variables for the fields that are compared, if `used`.
fn pattern(shape: &Shape, ctor: usize, used: bool, value: &str) -> String {
    let var = |(i, is_compared): (usize, &bool)| if used && *is_compared { format!("{value}{i}") } else { "_".into() };
    let vars: Vec<String> = shape.ctors[ctor].1.iter().enumerate().map(var).collect();
    if vars.is_empty() {
        format!("ctor_{ctor}")
    } else {
        format!("ctor_{ctor}({})", vars.join(", "))
    }
}

/// `match x { C1(..) => arm(0), .. }`, where an arm that uses no variable has none.
fn matched(shape: &Shape, value: &str, arm: impl Fn(usize) -> (bool, String)) -> String {
    let arms = (0..shape.ctors.len()).map(|i| {
        let (used, text) = arm(i);
        format!("{} => {text}", pattern(shape, i, used, value))
    });
    format!("match {value} {{ {} }}", arms.collect::<Vec<_>>().join(", "))
}

impl Words {
    fn compare(&self, field: &Field, x: &str, y: &str) -> String {
        format!("{}({}, {})", self.member, field.of(x), field.of(y))
    }

    /// The comparison of `x` and `y` in `fields`, which are not none.
    fn all(&self, fields: &[Field], x: &str, y: &str) -> String {
        let [first, rest @ ..] = fields else { return "true".into() };
        if rest.is_empty() {
            return self.compare(first, x, y);
        }
        let back = if self.both == ORDER.both { format!("{}, ", self.compare(first, y, x)) } else { String::new() };
        format!("{}({}, {back}{})", self.both, self.compare(first, x, y), self.all(rest, x, y))
    }

    fn six(&self, fields: &[Field], of: [&str; 3]) -> String {
        PAIRS.map(|(i, k)| self.all(fields, of[i], of[k])).join(", ")
    }

    /// That the six comparisons go together, for `fields`, which are not none.
    fn proof(&self, fields: &[Field], of: [&str; 3]) -> String {
        let one = |f: &Field| format!("{}({})", self.one, of.map(|x| f.of(x)).join(", "));
        match fields {
            [] => "auto".into(),
            [f] => one(f),
            [f, rest @ ..] => {
                format!(
                    "{}({}, {}, {}, {})",
                    self.lemma,
                    self.six(std::slice::from_ref(f), of),
                    self.six(rest, of),
                    one(f),
                    self.proof(rest, of)
                )
            }
        }
    }

    /// What `lemma` says for all fields, which are not none.
    fn law(&self, lemma: &str, fields: &[Field], of: [&str; 3]) -> String {
        format!("{lemma}({}, {})", self.six(fields, of), self.proof(fields, of))
    }
}

fn compared(shape: &Shape, ctor: usize) -> Vec<Field> {
    let layers = |i: usize| shape.layers.get(ctor).and_then(|l| l.get(i)).copied().unwrap_or(0);
    let field = |place: usize| Field { place, inside: format!(".{REFINED_VALUE}").repeat(layers(place)) };
    shape.ctors[ctor].1.iter().enumerate().filter(|(_, used)| **used).map(|(i, _)| field(i)).collect()
}

/// What is true by the constructors alone.
fn plain() -> (bool, String) {
    (false, format!("refl({BOOL}, true)"))
}

/// The proof of a law about two values: `lemma` where both have the same constructor.
fn of_two(shape: &Shape, words: &Words, lemma: &str) -> String {
    matched(shape, "a", |i| {
        let fields = compared(shape, i);
        let some = !fields.is_empty();
        let same = || if some { (true, words.law(lemma, &fields, TWO)) } else { plain() };
        (some, matched(shape, "b", |k| if i == k { same() } else { plain() }))
    })
}

/// The proof of `!ab || !bc || ac`, for the comparisons of three values. A comparison of two with different constructors is
/// `true` or `false`, so that most are plain. Where `ab` is false there is no `match` of `c`: that is half of the work for
/// an order, and nearly all of it for an equality.
fn of_three(shape: &Shape, words: &Words) -> String {
    let order = words.both == ORDER.both;
    let has_fields = |ctor: usize| !compared(shape, ctor).is_empty();
    matched(shape, "a", |i| {
        let fields = compared(shape, i);
        let second = matched(shape, "b", |k| {
            if if order { i > k } else { i != k } {
                return plain();
            }
            let third = matched(shape, "c", |l| match () {
                () if i == k && k == l && has_fields(k) => (true, words.law(words.step, &fields, THREE)),
                () if i == k && k != l && has_fields(k) => (true, format!("std.or_true(!{})", words.all(&fields, "a", "b"))),
                () if i != k && k == l && has_fields(k) => (true, format!("std.or_true(!{})", words.all(&compared(shape, k), "b", "c"))),
                () => plain(),
            });
            (has_fields(k), third)
        });
        (has_fields(i), second)
    })
}

/// A law with three values and two premises, or with two values and one, from the proof of its clause.
fn clause(words: &Words, (goal, x, y): (&str, &str, &str), facts: &str, proof: &str) -> String {
    let compare = |pair: &str| match pair {
        "" => "true".to_string(),
        _ => format!("{}({}, {})", words.member, &pair[..1], &pair[1..]),
    };
    let (goal, x, y) = (compare(goal), compare(x), compare(y));
    format!("ghost let p: (!{x} || !{y} || {goal}) = {proof}; std.clause({goal}, {x}, {y}, p, {facts})")
}

/// Whether the laws can be proved in the way of this module; `short` says that no proof goes through all constructors.
fn possible(shape: &Shape, short: bool) -> Result<(), String> {
    let n = shape.ctors.len();
    if shape.within {
        return Err("the type contains itself, and the proof needs induction".into());
    }
    if !short && n > CONSTRUCTORS {
        return Err(format!("{n} constructors are too many for the proof, which can have {CONSTRUCTORS}"));
    }
    if (0..n).map(|i| compared(shape, i).len().pow(2)).sum::<usize>() > SQUARES {
        return Err("it has too many fields for the proof".into());
    }
    Ok(())
}

/// The function and the laws of `std.Ord` for a type, or why there are none.
pub(super) fn order(shape: &Shape) -> Result<String, String> {
    possible(shape, shape.ctors.iter().all(|(_, fields)| !fields.contains(&true)))?;
    let n = shape.ctors.len();
    if shape.ctors.iter().all(|(_, fields)| !fields.contains(&true)) {
        // The place of the constructor.
        let place = |x: &str| matched(shape, x, |i| (false, i.to_string()));
        let le = if n < 2 { "true".to_string() } else { format!("({}) <= ({})", place("a"), place("b")) };
        return Ok(format!("fn le(a, b) {{ {le} }}"));
    }
    let steps = |fields: &[Field]| {
        let Some((last, before)) = fields.split_last() else { return "true".to_string() };
        before.iter().rev().fold(ORDER.compare(last, "a", "b"), |rest, f| {
            format!(
                "if {} {{ if {} {{ {rest} }} else {{ true }} }} else {{ false }}",
                ORDER.compare(f, "a", "b"),
                ORDER.compare(f, "b", "a")
            )
        })
    };
    let le = matched(shape, "a", |i| {
        let fields = compared(shape, i);
        let arm = |k: usize| if i == k { (true, steps(&fields)) } else { (false, (i < k).to_string()) };
        (!fields.is_empty(), matched(shape, "b", arm))
    });
    Ok(format!(
        "fn le(a, b) {{ {le} }}\nlaw le_total(a, b) {{ {} }}\nlaw le_trans(a, b, c, fact_1, fact_2) {{ {} }}",
        of_two(shape, &ORDER, "std.order_total"),
        clause(&ORDER, ("ac", "ab", "bc"), "fact_1, fact_2", &of_three(shape, &ORDER)),
    ))
}

/// The laws of `std.Equal` for a type whose `D.eq` the word `eq` made; nothing where `auto` has to find them. `exact` is
/// the lemma `D.eq_true`, if the type has it: equal values are the same one.
pub(super) fn same(shape: &Shape, exact: Option<&str>) -> Result<Option<String>, String> {
    if !shape.eq {
        return Ok(None);
    }
    if shape.ctors.is_empty() {
        let none = "{ match a { } }";
        return Ok(Some(format!("law eq_refl(a) {none}\nlaw eq_sym(a, b, _) {none}\nlaw eq_trans(a, b, c, _, _) {none}")));
    }
    possible(shape, exact.is_some())?;
    let refl = matched(shape, "a", |i| {
        let fields = compared(shape, i);
        let Some((last, before)) = fields.split_last() else { return (false, "auto".into()) };
        let one = |f: &Field| format!("std.Equal.eq_refl({})", f.of("a"));
        let (text, _) = before.iter().rev().fold((one(last), vec![last.clone()]), |(proof, rest), f| {
            let text = format!("std.both_hold({}, {}, {}, {proof})", SAME.compare(f, "a", "a"), SAME.all(&rest, "a", "a"), one(f));
            (text, [vec![f.clone()], rest].concat())
        });
        (true, text)
    });
    if let Some(exact) = exact {
        return Ok(Some(format!(
            "law eq_refl(a) {{ {refl} }}
law eq_sym(a, b, fact_1) {{ ghost let e = {exact}(a, b, fact_1); ghost let r = std.Equal.eq_refl(a); auto }}
law eq_trans(a, b, c, fact_1, _) {{ ghost let e = {exact}(a, b, fact_1); auto }}"
        )));
    }
    Ok(Some(format!(
        "law eq_refl(a) {{ {refl} }}\nlaw eq_sym(a, b, fact_1) {{ {} }}\nlaw eq_trans(a, b, c, fact_1, fact_2) {{ {} }}",
        clause(&SAME, ("ba", "ab", ""), &format!("fact_1, refl({BOOL}, true)"), &of_two(shape, &SAME, "std.same_sym")),
        clause(&SAME, ("ac", "ab", "bc"), "fact_1, fact_2", &of_three(shape, &SAME)),
    )))
}
