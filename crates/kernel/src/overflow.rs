//! `a + b`, `a - b` and `a * b` where a result that does not fit is not to wrap (docs/LANGUAGE.md 5.13).
//!
//! The term is `i64.add_exact(a, b, proof)` when `auto` proves that the exact result is an `i64`. When it does not, the operator
//! is an error (`overflow prove`), or `i64.add_or_stop(a, b)`, which tests the result when the program runs. Both are
//! `i64.add(a, b)` by definition, so what is known of a sum does not depend on which it is. In a type, a proof and any
//! other place that does not run, the operator is `i64.add(a, b)` itself: nothing is computed there.

use std::rc::Rc;

use vow_core::builtins::{BOOL, BOOL_TRUE};
use vow_core::{Arith, Diag, Form, Span, Term, TermRef};

use crate::auto;
use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::codes::E_OVERFLOW;
use crate::laws::under_laws;
use crate::operators::{is_number, ADD};
use crate::term_util::{global, mk, spine};
use crate::value::{overflowing, vglobal, Head, Val, V};

/// An elaborated operation and its type.
type Sum = R<(TermRef, V)>;

/// How large an unproved sum may be, written out, for a program that tests the others when it runs. It would take a second to
/// find out that one round of a hash function does not fit.
const MOST_NODES: usize = 1_000;

/// How deep it may be nested. The operands may be anything, such as a number in constructors, and the stack of a browser is small.
const MOST_LEVELS: u32 = 128;

impl Checker<'_> {
    /// `a + b + c` leans to the left, and the stack of a browser is small. So the sums are not checked one below the other: the innermost
    /// comes first, and each is then the first operand of the next, already checked.
    #[inline(never)]
    pub(crate) fn arithmetic(
        &mut self,
        ctx: &mut Ctx,
        op: (Arith, bool),
        args: &[TermRef; 2],
        span: Span,
        mode: Mode,
        pos: Pos,
    ) -> R<(TermRef, V)> {
        let expected = self.expected.take();
        let mut sums = vec![(op, args, span)];
        // Who watches a place wants to see each term.
        while let (Term::ByType { form: Form::Arith { op, prove }, args, span }, false) = (&*sums[sums.len() - 1].1[0], self.watched()) {
            sums.push(((*op, *prove), args, *span));
        }
        let mut first = None;
        while let Some((op, args, span)) = sums.pop() {
            let last = sums.is_empty();
            if last {
                self.expected = expected.clone();
            }
            let r = self.sum_of(ctx, op, (first.take(), args), span, mode, if last { pos } else { Pos::Other });
            if last {
                return r;
            }
            first = Some(r);
        }
        Err(())
    }

    /// The operator for `args`, where `first` is the first of them when it is checked already.
    fn sum_of(
        &mut self,
        ctx: &mut Ctx,
        op: (Arith, bool),
        (first, args): (Option<Sum>, &[TermRef; 2]),
        span: Span,
        mode: Mode,
        pos: Pos,
    ) -> R<(TermRef, V)> {
        let wraps = overflowing(op.0).wraps;
        let t = call(wraps, [&args[0], &args[1]], span);
        let plain = match first {
            // It has the operator of its instance.
            Some(Ok(first)) if !is_number(&first.1) => {
                let goal = self.expected.take();
                self.operator_of(ctx, &t, (goal, vec![first]), (mode, pos), false)?
            }
            // What the other operand has to be is not known then, unless there are only numbers.
            Some(Err(())) if self.ev.g.get(ADD).is_some() => return Err(()),
            None if self.may_be_operator(ctx, &t) => {
                let goal = self.expected.take();
                self.infer_operator(ctx, &t, goal, (mode, pos), false)?
            }
            first => {
                self.checked = first.map(|r| r.map(|(e, _)| e));
                self.infer_call(ctx, &t, Vec::new(), mode, pos)?
            }
        };
        let number = matches!(spine(&plain.0).0, Term::Global { name, .. } if &**name == wraps);
        if mode == Mode::Ghost || self.states || !number {
            return Ok(plain);
        }
        self.tested(ctx, op, &args[0], plain, span)
    }

    /// The operator for `plain`, the elaborated operation that wraps around, where `first` is its first operand as it was written.
    #[inline(never)]
    fn tested(
        &mut self,
        ctx: &mut Ctx,
        (op, prove): (Arith, bool),
        first: &Term,
        (plain, ty): (TermRef, V),
        span: Span,
    ) -> R<(TermRef, V)> {
        let of = overflowing(op);
        // `-a` is the difference `0 - a`.
        let negates = op == Arith::Sub && matches!(first, Term::Int { value: 0, .. });
        let (_, args) = spine(&plain);
        let [(a, _), (b, _)] = args[..] else { return Ok((plain, ty)) };
        // In `a + b + c` the value of `a + b` is known from there: computed anew, a long sum would take the square of its length.
        let known = self.sum.take();
        let value = |me: &Self, t: &TermRef| match &known {
            Some((sum, v)) if Rc::ptr_eq(sum, t) => v.clone(),
            _ => me.eval(ctx, t),
        };
        let values = [value(self, a), value(self, b)];
        let fits = self.ev.apply(&self.ev.apply(&vglobal(of.fits), values[0].clone()), values[1].clone());
        let goal: V = Rc::new(Val::Eq(vglobal(BOOL), fits, vglobal(BOOL_TRUE)));
        let end = Span::new(span.file, span.end, span.end);
        // One that never fits is a mistake whatever is said about the others.
        let never = literal(&goal) == Some(false);
        let proof =
            if prove || never { self.shown_to_fit(ctx, (op, negates), &goal, span, end)? } else { self.fits_shortly(ctx, &goal, end) };
        let sum = match proof {
            Some(proof) => mk(Term::App { fun: call(of.exact, [a, b], span), arg: proof, span }),
            None => {
                let sum = call(of.or_stop, [a, b], span);
                self.runs_here(ctx, of, &sum, &goal);
                sum
            }
        };
        let [va, vb] = values;
        self.sum = Some((sum.clone(), self.ev.apply(&self.ev.apply(&vglobal(of.wraps), va), vb)));
        Ok((sum, ty))
    }

    /// The proof of `goal` that is found without a search: a program with tests in it does the same as one with proofs, so it is
    /// not worth more.
    fn fits_shortly(&mut self, ctx: &Ctx, goal: &V, span: Span) -> Option<TermRef> {
        if let Some(true) = literal(goal) {
            let yes = global(BOOL_TRUE);
            return Some(mk(Term::Refl { ty: global(BOOL), val: yes, span }));
        }
        let auto = mk(Term::Auto { span });
        // Numbers that were computed one from the other are written out, each in the next.
        self.folding(ctx, || self.ev.quote_small(ctx.depth(), goal, MOST_NODES, MOST_LEVELS))?;
        let known = self.folding(ctx, || self.for_solver(ctx, goal));
        if known.as_ref().is_some_and(|k| auto::prove(&k.facts.facts, &k.goal)) {
            return Some(auto);
        }
        let laws = self.laws(ctx, std::slice::from_ref(goal), false, span);
        if let Some(laws) = self.needed(ctx, &laws, goal, true, false) {
            return Some(under_laws(&laws, auto, span));
        }
        self.fits_after(ctx, known?).then_some(auto)
    }

    /// The proof of `goal`, or `E1150`. `negates`: the first number is 0.
    fn shown_to_fit(&mut self, ctx: &Ctx, (op, negates): (Arith, bool), goal: &V, span: Span, end: Span) -> R<Option<TermRef>> {
        let before = self.diags.len();
        if let Ok(proof) = self.auto(ctx, goal, None, end) {
            return Ok(Some(proof));
        }
        let (word, sign, name) = match op {
            Arith::Add => ("sum", '+', "add"),
            Arith::Sub => ("difference", '-', "sub"),
            Arith::Mul => ("product", '*', "mul"),
        };
        let found: Vec<Diag> = self.diags.drain(before..).collect();
        let may = if literal(goal) == Some(false) { "does" } else { "may" };
        let mut d = Diag::new(E_OVERFLOW, span, format!("this {word} {may} not fit into an `i64`"));
        if literal(goal) != Some(false) {
            d.values = found.iter().flat_map(|d| d.values.clone()).collect();
            // What would help with a goal that is a condition of the program is said of the operator below.
            d.notes = found.into_iter().flat_map(|d| d.notes).filter(|n| !n.starts_with("hint:")).collect();
        }
        let (a, b) = if negates { ("0", "a") } else { ("a", "b") };
        self.diags.push(d.note(format!(
            "hint: bound the numbers (`where`, `if`, or a type `i64 where self in 0..=1000000`); or say what to do: \
             `option.try_{name}({a}, {b})` of `std/option.vow` gives an `Option`, `std.sat_{name}({a}, {b})` the nearest number that fits, \
             `{a} {sign}% {b}` wraps around, and `i64.{name}_or_stop({a}, {b})` ends the program"
        )));
        Err(())
    }
}

/// `f(a, b)`.
fn call(f: &str, args: [&TermRef; 2], span: Span) -> TermRef {
    args.into_iter().fold(mk(Term::Global { name: f.into(), span }), |fun, arg| mk(Term::App { fun, arg: arg.clone(), span }))
}

/// Whether the fact `goal` computes to a true or a false one.
fn literal(goal: &V) -> Option<bool> {
    let Val::Eq(_, x, _) = &**goal else { return None };
    match &**x {
        Val::Neu(Head::Global(n), args) if args.is_empty() => Some(&**n == BOOL_TRUE),
        _ => None,
    }
}
