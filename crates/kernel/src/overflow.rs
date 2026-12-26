//! `a + b`, `a - b` and `a * b` where a result that does not fit is not to wrap (docs/LANGUAGE.md 5.13).
//!
//! The term is `i64.add_exact(a, b, proof)` when `auto` proves that the exact result is an `i64`. When it does not, the operator
//! is an error (`overflow prove`), or `i64.add_or_stop(a, b)`, which tests the result when the program runs. Both are
//! `i64.add(a, b)` by definition, so what is known of a sum does not depend on which it is. In a type, a proof and any
//! other place that does not run, the operator is `i64.add(a, b)` itself: nothing is computed there.

use std::rc::Rc;

use vow_core::builtins::{BOOL, BOOL_TRUE};
use vow_core::{Arith, Diag, Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::codes::E_OVERFLOW;
use crate::laws::under_laws;
use crate::term_util::{global, mk, spine};
use crate::value::{overflowing, vglobal, Head, Val, V};

/// How large an unproved sum may be, written out, for a program that tests the others when it runs. It would take a second to
/// find out that one round of a hash function does not fit.
const MOST_NODES: usize = 1_000;

impl Checker<'_> {
    pub(crate) fn arithmetic(
        &mut self,
        ctx: &mut Ctx,
        (op, prove): (Arith, bool),
        [a, b]: &[TermRef; 2],
        span: Span,
        mode: Mode,
        pos: Pos,
    ) -> R<(TermRef, V)> {
        let of = overflowing(op);
        let named = |name: &str| mk(Term::Global { name: name.into(), span });
        let call = |f: &str, args: [&TermRef; 2]| args.into_iter().fold(named(f), |fun, arg| mk(Term::App { fun, arg: arg.clone(), span }));
        let (plain, ty) = self.infer_term(ctx, &call(of.wraps, [a, b]), mode, pos)?;
        if mode == Mode::Ghost || self.states {
            return Ok((plain, ty));
        }
        // `-a` is the difference `0 - a`.
        let negates = op == Arith::Sub && matches!(&**a, Term::Int { value: 0, .. });
        let (_, args) = spine(&plain);
        let [(a, _), (b, _)] = args[..] else { return Ok((plain, ty)) };
        let values = [self.eval(ctx, a), self.eval(ctx, b)];
        let fits = self.ev.apply(&self.ev.apply(&vglobal(of.fits), values[0].clone()), values[1].clone());
        let goal: V = Rc::new(Val::Eq(vglobal(BOOL), fits, vglobal(BOOL_TRUE)));
        let end = Span::new(span.file, span.end, span.end);
        // One that never fits is a mistake whatever is said about the others.
        let never = literal(&goal) == Some(false);
        let proof =
            if prove || never { self.shown_to_fit(ctx, (op, negates), &goal, span, end)? } else { self.fits_shortly(ctx, &goal, end) };
        Ok(match proof {
            Some(proof) => (mk(Term::App { fun: call(of.exact, [a, b]), arg: proof, span }), ty),
            None => (call(of.or_stop, [a, b]), ty),
        })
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
        self.folding(ctx, || self.ev.quote_max(ctx.depth(), goal, MOST_NODES))?;
        if self.proved_shortly(ctx, goal) {
            return Some(auto);
        }
        let laws = self.laws(ctx, std::slice::from_ref(goal), false, span);
        self.needed(ctx, &laws, goal, true).map(|laws| under_laws(&laws, auto, span))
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

/// Whether the fact `goal` computes to a true or a false one.
fn literal(goal: &V) -> Option<bool> {
    let Val::Eq(_, x, _) = &**goal else { return None };
    match &**x {
        Val::Neu(Head::Global(n), args) if args.is_empty() => Some(&**n == BOOL_TRUE),
        _ => None,
    }
}
