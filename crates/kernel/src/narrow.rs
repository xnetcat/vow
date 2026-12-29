//! Between which numbers a refinement of `i64` is, where that follows from arithmetic in its condition: `type Even = i64 where self * 2 in 0..256`
//! has the numbers 0 to 127 (docs/LANGUAGE.md 9.3). The solver is asked about the ends of the types that memory has. What it says is kept in
//! `DataDecl::ends`, and the second checker asks again (`crates/recheck/src/narrow.rs`).
//!
//! The answer is one for all values of the parameters, since the layout of a type is.

use vow_core::builtins::{BOOL, BOOL_TRUE, I64, I64_EQ, I64_LE, I64_LT, REFINED_VALUE};
use vow_core::{CtorDecl, Mult, Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, Pos};
use crate::term_util::{mk, walk};
use crate::value::{vvar, Head, Val};

const MAX_LAYERS: usize = 16;

/// The least numbers that are tried, each with the largest ones that belong to it, all from the outside to the inside.
const NOT_NEGATIVE: (i64, [i64; 3]) = (0, [u32::MAX as i64, u16::MAX as i64, u8::MAX as i64]);
const SIGNED: [(i64, i64); 3] = [(i32::MIN as i64, i32::MAX as i64), (i16::MIN as i64, i16::MAX as i64), (i8::MIN as i64, i8::MAX as i64)];

/// Whether something is computed in `cond`. Comparisons alone are read off where the layout is made.
fn computes(cond: &Term) -> bool {
    let mut found = false;
    walk(cond, 0, &mut |t, _| {
        if let Term::Global { name, .. } = t {
            found |= name.starts_with("i64.") && ![I64_EQ, I64_LE, I64_LT].contains(&&**name);
        }
    });
    found
}

impl Checker<'_> {
    /// The ends of the refinement with the one constructor `c`, whose fields are the last two variables of `ctx`.
    pub(crate) fn ends_of(&mut self, ctx: &mut Ctx, c: &CtorDecl) -> Option<(i64, i64)> {
        let [_, cond] = c.fields.as_slice() else { return None };
        if !computes(&cond.ty) {
            return None;
        }
        let (diags, depth) = (self.diags.len(), ctx.depth());
        let found = self.ends_within(ctx, depth.checked_sub(2)?);
        self.diags.truncate(diags);
        ctx.pop(ctx.depth() - depth);
        found
    }

    fn ends_within(&mut self, ctx: &mut Ctx, level: usize) -> Option<(i64, i64)> {
        let span = Span::NONE;
        let (mut number, mut ty) = (vvar(level), ctx.tys.get(level)?.clone());
        for _ in 0..MAX_LAYERS {
            let Some(base) = self.refined(&ty) else { break };
            let of = self.quote(ctx, &number, span).ok()?;
            let inner = self.field_of(ctx, (&of.clone(), of, ty.clone()), &REFINED_VALUE.into(), span, Mode::Ghost, Pos::Other).ok()?.0;
            number = self.eval(ctx, &inner);
            // What the type inside says about it, which is the type of the other field.
            let (_, decl, args) = self.data_type(&ty)?;
            let env: Vec<_> = args.iter().cloned().chain([number.clone()]).collect();
            let says = self.ev.eval(&env, &decl.ctors.first()?.fields.get(1)?.ty);
            ctx.push_var("_".into(), Mult::Ghost, says);
            ty = base;
        }
        if !matches!(&*ty, Val::Neu(Head::Global(n), args) if **n == *I64 && args.is_empty()) {
            return None;
        }
        let number = self.quote(ctx, &number, span).ok()?;
        let int = |value| mk(Term::Int { value, span });
        let is = |a: TermRef, b: TermRef| {
            let global = |name: &str| mk(Term::Global { name: name.into(), span });
            let le = [a, b].into_iter().fold(global(I64_LE), |fun, arg| mk(Term::App { fun, arg, span }));
            let goal = self.eval(ctx, &mk(Term::Eq { ty: global(BOOL), lhs: le, rhs: global(BOOL_TRUE), span }));
            self.proved_shortly(ctx, &goal)
        };
        let mut found = None;
        if is(int(NOT_NEGATIVE.0), number.clone()) {
            for to in NOT_NEGATIVE.1 {
                if !is(number.clone(), int(to)) {
                    break;
                }
                found = Some((NOT_NEGATIVE.0, to));
            }
            return found;
        }
        for (from, to) in SIGNED {
            if !is(int(from), number.clone()) || !is(number.clone(), int(to)) {
                break;
            }
            found = Some((from, to));
        }
        found
    }
}
