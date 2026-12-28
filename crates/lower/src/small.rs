//! Which numbers take less than 8 bytes in memory (docs/LANGUAGE.md 9.3).
//!
//! `type u8 = i64 where self in 0..=255` is a data type with the number and a proof about it. Whoever makes a value
//! of it proved the condition, and both checkers saw the proof, so the number fits a byte wherever it is
//! stored. No other number is stored in less than a word: a function of the host or of C gives an `i64` and never a value of
//! such a type (`E3014`, `E3015`, `E4042`), what comes from a file is tested by the program that reads it, and an
//! `Array(i64, n)` is no `Array(u8, n)`.
//!
//! The answer is one of the *declaration* and never of what a type is given: a function with a parameter `n` that
//! works on an `Array(Below(n), k)` is compiled once, for the `Array(Below(3), k)` of one caller and the
//! `Array(Below(9999), k)` of another. So the conditions are looked at with nothing known about the
//! parameters. A field that is declared as `x: Below(3)` is another matter: everybody who has the type around it sees the 3.

use std::rc::Rc;

use vow_core::builtins::{BOOL_FALSE, BOOL_TRUE, I64, I64_EQ, I64_LE, I64_LT, REFINED, REFINED_VALUE};
use vow_core::{DataDecl, Decl, Mult, Term, TermRef};

use crate::term::{spine, subst_params};
use crate::types::Cell;
use crate::{Def, Entry, Lowerer, Slot};

/// The numbers from the first to the second; none when the first is the larger one.
type Range = (i64, i64);

const ALL: Range = (i64::MIN, i64::MAX);
const NONE: Range = (i64::MAX, i64::MIN);

/// The name of the number in the condition of its type. No program can write it: a parameter or a field may be called `self`, too, and
/// what a condition says about that one says nothing about the number.
const THE_NUMBER: &str = "the number";

/// How many refinements of refinements are looked through.
const MAX_LAYERS: u32 = 16;

fn both(a: Range, b: Range) -> Range {
    (a.0.max(b.0), a.1.min(b.1))
}

/// The least range with the numbers of both.
fn either(a: Range, b: Range) -> Range {
    match (a.0 > a.1, b.0 > b.1) {
        (true, _) => b,
        (_, true) => a,
        _ => (a.0.min(b.0), a.1.max(b.1)),
    }
}

/// A range outside of which `t` does not have the truth value `truth`, for the number in the variable `k`.
fn where_it_is(t: &Term, truth: bool, k: u32) -> Range {
    match t {
        Term::Global { name, .. } if [BOOL_TRUE, BOOL_FALSE].contains(&&**name) => {
            if (**name == *BOOL_TRUE) == truth {
                ALL
            } else {
                NONE
            }
        }
        Term::App { fun, arg: b, .. } => {
            let Term::App { fun, arg: a, .. } = &**fun else { return ALL };
            let Term::Global { name, .. } = &**fun else { return ALL };
            let c = match (&**a, &**b) {
                (Term::Int { value, .. }, x) | (x, Term::Int { value, .. }) if is_number(x, k) => *value,
                _ => return ALL,
            };
            let above = |c: i64| c.checked_add(1).map_or(NONE, |c| (c, i64::MAX));
            let below = |c: i64| c.checked_sub(1).map_or(NONE, |c| (i64::MIN, c));
            // Whether it says `c .. self` or `self .. c`.
            let first = matches!(&**a, Term::Int { .. });
            match (&**name, first, truth) {
                (I64_LE, true, true) | (I64_LT, false, false) => (c, i64::MAX),
                (I64_LE, false, true) | (I64_LT, true, false) => (i64::MIN, c),
                (I64_LT, true, true) | (I64_LE, false, false) => above(c),
                (I64_LT, false, true) | (I64_LE, true, false) => below(c),
                (I64_EQ, _, true) => (c, c),
                _ => ALL,
            }
        }
        // `a && b`, `a || b`, `!a` and `if`.
        Term::Match { scrut, eq_name, arms, .. } => {
            let mut all = NONE;
            for arm in arms {
                // A constructor with fields is none of `Bool`: with what it binds, `k` would be another variable.
                let of = match (&*arm.ctor, arm.binders.is_empty()) {
                    ("true", true) => true,
                    ("false", true) => false,
                    _ => return ALL,
                };
                let within = where_it_is(&arm.body, truth, k + u32::from(eq_name.is_some()));
                all = either(all, both(where_it_is(scrut, of, k), within));
            }
            all
        }
        _ => ALL,
    }
}

/// Whether `t` is the number in the variable `k`: the variable, or what is in a value of a refinement.
fn is_number(t: &Term, k: u32) -> bool {
    match t {
        Term::Var { idx, .. } => *idx == k,
        Term::Match { scrut, eq_name, arms, .. } => match arms.as_slice() {
            [arm] if &*arm.ctor == REFINED && arm.binders.len() == 2 => {
                let first = 1 + u32::from(eq_name.is_some());
                is_number(scrut, k) && matches!(&*arm.body, Term::Var { idx, .. } if *idx == first)
            }
            _ => false,
        },
        _ => false,
    }
}

/// Whether `d` is written like a refinement (docs/LANGUAGE.md 5.11).
fn is_refinement(d: &DataDecl) -> bool {
    let [c] = d.ctors.as_slice() else { return false };
    let [value, cond] = c.fields.as_slice() else { return false };
    *c.name == *REFINED && *value.name == *REFINED_VALUE && value.mult != Mult::Ghost && cond.mult == Mult::Ghost
}

impl Lowerer<'_> {
    /// How the number in each field of `d` can be stored, per constructor and declared field.
    pub(crate) fn declared_cells(&mut self, d: &DataDecl) -> Rc<Vec<Vec<Cell>>> {
        if let Some(known) = self.small.get(&d.name) {
            return known.clone();
        }
        let params: Vec<Entry> = d.params.iter().map(|p| Entry::new(&p.name, &p.ty, Def::Abstract, Slot::Erased)).collect();
        let mut all = Vec::new();
        for c in &d.ctors {
            let mut entries = params.clone();
            let mut cells = Vec::new();
            for (i, f) in c.fields.iter().enumerate() {
                let range = match f.mult {
                    Mult::Ghost => None,
                    _ if i == 0 && is_refinement(d) => self.refined(&mut entries, &f.ty, &c.fields[1].ty, 0),
                    _ => self.numbers(&mut entries, &f.ty, 0),
                };
                // Nobody has a value of a type without numbers.
                cells.push(range.filter(|r| r.0 <= r.1).map_or(Cell::Word, |r| Cell::of(r.0, r.1)));
                entries.push(Entry::new(&f.name, &f.ty, Def::Abstract, Slot::Erased));
            }
            all.push(cells);
        }
        let all = Rc::new(all);
        self.small.insert(d.name.clone(), all.clone());
        all
    }

    /// The numbers that a value of the type `ty`, in scope of `entries`, can be; `None` when it is none.
    fn numbers(&mut self, entries: &mut [Entry], ty: &TermRef, layers: u32) -> Option<Range> {
        let nf = self.normalize_in(entries, ty, ty.span()).ok()?;
        let (head, args) = spine(&nf.term);
        let Term::Global { name, .. } = &**head else { return None };
        if **name == *I64 && args.is_empty() {
            return Some(ALL);
        }
        let Some(Decl::Data(d)) = self.env.decl(name) else { return None };
        if !is_refinement(d) || d.params.len() != args.len() || layers == MAX_LAYERS {
            return None;
        }
        let args: Vec<TermRef> = args.into_iter().cloned().collect();
        let [value, cond] = [0, 1].map(|i| subst_params(&d.ctors[0].fields[i].ty, &args, i as u32));
        let mut scope = nf.scope;
        self.refined(&mut scope, &value, &cond, layers + 1)
    }

    /// The numbers of the type `value` for which the condition `cond` holds, which is in scope of one more.
    fn refined(&mut self, entries: &mut Vec<Entry>, value: &TermRef, cond: &TermRef, layers: u32) -> Option<Range> {
        let of = self.numbers(entries, value, layers)?;
        entries.push(Entry::new(&THE_NUMBER.into(), value, Def::Abstract, Slot::Erased));
        let cond = self.normalize_in(entries, cond, cond.span());
        entries.pop();
        let cond = cond.ok()?;
        // Only what the condition depends on is in the scope of its normal form.
        let Some(k) = cond.scope.iter().rposition(|e| *e.name == *THE_NUMBER).map(|l| (cond.scope.len() - 1 - l) as u32) else {
            return Some(of);
        };
        let Term::Eq { lhs, rhs, .. } = &*cond.term else { return Some(of) };
        let holds = match &**rhs {
            Term::Global { name, .. } if **name == *BOOL_TRUE => where_it_is(lhs, true, k),
            Term::Global { name, .. } if **name == *BOOL_FALSE => where_it_is(lhs, false, k),
            _ => ALL,
        };
        Some(both(of, holds))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{app, global, mk, var};
    use vow_core::{Arm, Span};

    fn number(value: i64) -> TermRef {
        mk(Term::Int { value, span: Span::NONE })
    }

    fn compare(op: &str, a: TermRef, b: TermRef) -> TermRef {
        app(app(global(op), a), b)
    }

    /// The range is that of the numbers for which a comparison has the value, at both ends of the integers, too.
    #[test]
    fn a_comparison_says_where_the_number_is() {
        let ends = [i64::MIN, i64::MIN + 1, -1, 0, 1, 255, i64::MAX - 1, i64::MAX];
        type Is = fn(i64, i64) -> bool;
        let ops: [(&str, Is); 3] = [(I64_LE, |a, b| a <= b), (I64_LT, |a, b| a < b), (I64_EQ, |a, b| a == b)];
        for (op, is) in ops {
            for c in ends {
                for truth in [true, false] {
                    let (first, second) = (compare(op, number(c), var(0)), compare(op, var(0), number(c)));
                    let (r, s) = (where_it_is(&first, truth, 0), where_it_is(&second, truth, 0));
                    for x in ends {
                        assert!(is(c, x) != truth || r.0 <= x && x <= r.1, "{op} {c} {x} {truth}");
                        assert!(is(x, c) != truth || s.0 <= x && x <= s.1, "{op} {x} {c} {truth}");
                    }
                    if op != I64_EQ {
                        // And no more than those.
                        assert!([r.0, r.1].iter().all(|x| r.0 > r.1 || is(c, *x) == truth), "{op} {c} {truth}");
                        assert!([s.0, s.1].iter().all(|x| s.0 > s.1 || is(*x, c) == truth), "{op} {c} {truth}");
                    }
                }
            }
        }
        // What says nothing about the number. The last one is about what the arm binds.
        let arm = Arm {
            ctor: "true".into(),
            binders: vec!["n".into()],
            mults: vec![],
            body: compare(I64_LE, var(0), number(3)),
            span: Span::NONE,
        };
        let of_another = mk(Term::Match {
            scrut: number(1),
            scrut_ty: None,
            eq_name: None,
            motive: None,
            arms: vec![arm],
            borrow: false,
            span: Span::NONE,
        });
        for t in [compare(I64_LE, var(1), number(3)), compare("i64.add", var(0), number(3)), var(0), number(1), of_another] {
            assert_eq!(where_it_is(&t, true, 0), ALL);
        }
    }

    #[test]
    fn ranges_without_numbers_add_nothing() {
        assert_eq!(either(NONE, (3, 4)), (3, 4));
        assert_eq!(either((3, 4), (9, 1)), (3, 4));
        assert_eq!(either((3, 4), (-1, 0)), (-1, 4));
        assert_eq!(both((3, 9), (5, 20)), (5, 9));
    }
}
