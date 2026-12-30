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
//! parameters. What the condition computes, as in `self * 2 in 0..256`, is a question for the solver: the kernel asks it when the type is declared,
//! the second checker asks again, and the declaration has the answer (`DataDecl::ends`). A field that is declared as `x: Below(3)` is another
//! matter: everybody who has the type around it sees the 3. The declaration around it has the answer for a `x: Half(100)` then.

use std::rc::Rc;

use vow_core::builtins::{BOOL_FALSE, BOOL_TRUE, F32S_ROUND, F64, I64, I64_EQ, I64_LE, I64_LT, REFINED, REFINED_VALUE};
use vow_core::{Arm, CtorDecl, DataDecl, Decl, Mult, Term, TermRef};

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

/// For the number in the variable `k` two ranges: outside of the first `t` is not true, and outside of the second not false. Both at
/// once: what a `match` looks at is needed for each of them, and conditions stand in conditions.
fn where_it_is(t: &Term, k: u32) -> [Range; 2] {
    let nothing = [ALL, ALL];
    match t {
        Term::Global { name, .. } if **name == *BOOL_TRUE => [ALL, NONE],
        Term::Global { name, .. } if **name == *BOOL_FALSE => [NONE, ALL],
        Term::App { fun, arg: b, .. } => {
            let Term::App { fun, arg: a, .. } = &**fun else { return nothing };
            let Term::Global { name, .. } = &**fun else { return nothing };
            let c = match (&**a, &**b) {
                (Term::Int { value, .. }, x) | (x, Term::Int { value, .. }) if is_number(x, k) => *value,
                _ => return nothing,
            };
            let (from, to) = ((c, i64::MAX), (i64::MIN, c));
            let above = c.checked_add(1).map_or(NONE, |c| (c, i64::MAX));
            let below = c.checked_sub(1).map_or(NONE, |c| (i64::MIN, c));
            // Whether it says `c .. self` or `self .. c`.
            let first = matches!(&**a, Term::Int { .. });
            match (&**name, first) {
                (I64_LE, true) => [from, below],
                (I64_LE, false) => [to, above],
                (I64_LT, true) => [above, to],
                (I64_LT, false) => [below, from],
                (I64_EQ, _) => [(c, c), ALL],
                _ => nothing,
            }
        }
        // `a && b`, `a || b`, `!a` and `if`.
        Term::Match { scrut, eq_name, arms, .. } => {
            // A constructor with fields is none of `Bool`: with what it binds, `k` would be another variable.
            let is_bool = |a: &Arm| a.binders.is_empty() && matches!(&*a.ctor, "true" | "false");
            if !arms.iter().all(is_bool) {
                return nothing;
            }
            let [yes, no] = where_it_is(scrut, k);
            let mut all = [NONE, NONE];
            for arm in arms {
                let here = if *arm.ctor == *"true" { yes } else { no };
                let within = where_it_is(&arm.body, k + u32::from(eq_name.is_some()));
                all = [0, 1].map(|i| either(all[i], both(here, within[i])));
            }
            all
        }
        _ => nothing,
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
pub(crate) fn is_refinement(d: &DataDecl) -> bool {
    let [c] = d.ctors.as_slice() else { return false };
    let [value, cond] = c.fields.as_slice() else { return false };
    *c.name == *REFINED && *value.name == *REFINED_VALUE && value.mult != Mult::Ghost && cond.mult == Mult::Ghost
}

/// The numbers of the refinement `d` of `i64`, if its condition says nothing but between which two they are.
pub(crate) fn interval(d: &DataDecl) -> Option<Range> {
    fn bounds(t: &Term) -> bool {
        match t {
            Term::Global { name, .. } => **name == *BOOL_TRUE,
            Term::App { fun, arg: b, .. } => {
                let Term::App { fun, arg: a, .. } = &**fun else { return false };
                let known = matches!(&**fun, Term::Global { name, .. } if [I64_LE, I64_LT, I64_EQ].contains(&&**name));
                let number = |t: &Term| matches!(t, Term::Var { idx: 0, .. });
                known && matches!((&**a, &**b), (Term::Int { .. }, x) | (x, Term::Int { .. }) if number(x))
            }
            // `a && b`.
            Term::Match { scrut, eq_name: None, arms, .. } => {
                let no = |t: &Term| matches!(t, Term::Global { name, .. } if **name == *BOOL_FALSE);
                let fine =
                    |a: &Arm| a.binders.is_empty() && if *a.ctor == *"true" { bounds(&a.body) } else { *a.ctor == *"false" && no(&a.body) };
                bounds(scrut) && arms.len() == 2 && arms.iter().all(fine)
            }
            _ => false,
        }
    }
    let [value, cond] = d.ctors.first()?.fields.as_slice() else { return None };
    let is_i64 = matches!(&*value.ty, Term::Global { name, .. } if **name == *I64);
    let Term::Eq { lhs, rhs, .. } = &*cond.ty else { return None };
    let holds = matches!(&**rhs, Term::Global { name, .. } if **name == *BOOL_TRUE);
    (is_refinement(d) && is_i64 && holds && bounds(lhs)).then(|| where_it_is(lhs, 0)[0])
}

impl Lowerer<'_> {
    /// How the number in each field of `d` can be stored, per constructor and declared field.
    pub(crate) fn declared_cells(&mut self, d: &DataDecl) -> Rc<Vec<Vec<Cell>>> {
        if let Some(known) = self.small.get(&d.name) {
            return known.clone();
        }
        let params: Vec<Entry> = d.params.iter().map(|p| Entry::new(&p.name, &p.ty, Def::Abstract, Slot::Erased)).collect();
        let mut all = Vec::new();
        for (at, c) in d.ctors.iter().enumerate() {
            let mut entries = params.clone();
            let mut cells = Vec::new();
            for (i, f) in c.fields.iter().enumerate() {
                let range = match f.mult {
                    Mult::Ghost => None,
                    _ if i == 0 && is_refinement(d) => {
                        self.refined(&mut entries, &f.ty, &c.fields[1].ty, 0).map(|r| both(r, d.between(0, 0).unwrap_or(ALL)))
                    }
                    _ => self.numbers(&mut entries, &f.ty, 0).map(|r| both(r, d.between(at, i).unwrap_or(ALL))),
                };
                if f.mult != Mult::Ghost && self.is_f32(&entries, c, i) {
                    cells.push(Cell::F32);
                    entries.push(Entry::new(&f.name, &f.ty, Def::Abstract, Slot::Erased));
                    continue;
                }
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

    /// Whether the field `i` of `c`, in scope of `entries`, is an `f64` and a later field the proof that rounding it to an `f32`
    /// changes nothing: `Eq(f64, F32s.round(x), x)`, either way around. What is stored as an `f32` is read as the same number then.
    fn is_f32(&mut self, entries: &[Entry], c: &CtorDecl, i: usize) -> bool {
        let is_f64 = |t: &Term| matches!(t, Term::Global { name, .. } if **name == *F64);
        if !c.fields[i + 1..].iter().any(|f| f.mult == Mult::Ghost) {
            return false;
        }
        let ty = &c.fields[i].ty;
        if !self.normalize_in(entries, ty, ty.span()).is_ok_and(|nf| is_f64(&nf.term)) {
            return false;
        }
        let mut entries = entries.to_vec();
        entries.push(Entry::new(&THE_NUMBER.into(), ty, Def::Abstract, Slot::Erased));
        for f in &c.fields[i + 1..] {
            if f.mult == Mult::Ghost {
                if let Ok(nf) = self.normalize_in(&entries, &f.ty, f.ty.span()) {
                    let is_it = |t: &Term| matches!(t, Term::Var { idx, .. } if nf.scope.len().checked_sub(*idx as usize + 1).is_some_and(|l| *nf.scope[l].name == *THE_NUMBER));
                    let rounded = |t: &Term| match t {
                        Term::App { fun, arg, .. } => matches!(&**fun, Term::Global { name, .. } if **name == *F32S_ROUND) && is_it(arg),
                        _ => false,
                    };
                    if let Term::Eq { ty, lhs, rhs, .. } = &*nf.term {
                        if is_f64(ty) && (rounded(lhs) && is_it(rhs) || is_it(lhs) && rounded(rhs)) {
                            return true;
                        }
                    }
                }
            }
            entries.push(Entry::new(&f.name, &f.ty, Def::Abstract, Slot::Erased));
        }
        false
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
        let ends = d.between(0, 0).unwrap_or(ALL);
        let args: Vec<TermRef> = args.into_iter().cloned().collect();
        let [value, cond] = [0, 1].map(|i| subst_params(&d.ctors[0].fields[i].ty, &args, i as u32));
        let mut scope = nf.scope;
        self.refined(&mut scope, &value, &cond, layers + 1).map(|r| both(r, ends))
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
            Term::Global { name, .. } if **name == *BOOL_TRUE => where_it_is(lhs, k)[0],
            Term::Global { name, .. } if **name == *BOOL_FALSE => where_it_is(lhs, k)[1],
            _ => ALL,
        };
        Some(both(of, holds))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{app, global, mk, var};
    use vow_core::Span;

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
                    let of = usize::from(!truth);
                    let (r, s) = (where_it_is(&first, 0)[of], where_it_is(&second, 0)[of]);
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
            assert_eq!(where_it_is(&t, 0), [ALL, ALL]);
        }
    }

    /// `if scrut { yes } else { no }`.
    fn choice(scrut: TermRef, yes: TermRef, no: TermRef) -> TermRef {
        let arm = |ctor: &str, body| Arm { ctor: ctor.into(), binders: vec![], mults: vec![], body, span: Span::NONE };
        let arms = vec![arm("true", yes), arm("false", no)];
        mk(Term::Match { scrut, scrut_ty: None, eq_name: None, motive: None, arms, borrow: false, span: Span::NONE })
    }

    /// Conditions in the place of what is looked at. Each more once took twice the time, so 200 of them would not end.
    #[test]
    fn conditions_in_conditions_are_read_once() {
        let (yes, no) = (|| global(BOOL_TRUE), || global(BOOL_FALSE));
        let is = |n: i64| compare(I64_EQ, var(0), number(n));
        let any = (1..200).fold(is(0), |t, n| choice(t, yes(), is(n)));
        assert_eq!(where_it_is(&any, 0), [(0, 199), ALL]);
        let all = (1..200).fold(compare(I64_LE, number(0), var(0)), |t, n| choice(t, compare(I64_LE, var(0), number(300 - n)), no()));
        assert_eq!(where_it_is(&all, 0), [(0, 101), ALL]);
        let turned = (0..200).fold(compare(I64_LE, number(7), var(0)), |t, _| choice(t, no(), yes()));
        assert_eq!(where_it_is(&turned, 0), [(7, i64::MAX), (i64::MIN, 6)]);
        assert_eq!(where_it_is(&choice(turned, no(), yes()), 0), [(i64::MIN, 6), (7, i64::MAX)]);
    }

    #[test]
    fn ranges_without_numbers_add_nothing() {
        assert_eq!(either(NONE, (3, 4)), (3, 4));
        assert_eq!(either((3, 4), (9, 1)), (3, 4));
        assert_eq!(either((3, 4), (-1, 0)), (-1, 4));
        assert_eq!(both((3, 9), (5, 20)), (5, 9));
    }
}
