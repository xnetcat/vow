//! `DataDecl::ends`: that all numbers of a refinement of `i64` are between these two (docs/LANGUAGE.md 9.3). A field of the type takes no more
//! bytes than they need, so a wrong answer would cut numbers off. The first checker says which numbers, and here they are proved again.

use vow_core::builtins::{I64, I64_LE, REFINED_VALUE};
use vow_core::{Between, DataDecl, Mult, Span, Term, TermRef};

use crate::check::{err, is_true, Checker};
use crate::codes::E_AUTO_UNPROVED;
use crate::computed::{data_of, field_term};
use crate::env::mk;
use crate::machine::{Ctx, R};
use crate::statement::is_refinement;

const MOST_LAYERS: usize = 16;

impl Checker<'_> {
    /// The answer `of` about a field of `d`. `ctx` has the parameters of `d` and the fields of the constructor up to this one, and
    /// in a refinement the proof about it, too.
    pub(crate) fn ends_hold(&self, ctx: &Ctx, d: &DataDecl, of: &Between) -> R<()> {
        let (mut ctx, Between { ctor, field, from, to }) = (ctx.clone(), *of);
        let ctx = &mut ctx;
        let Some(f) = d.ctors.get(ctor as usize).and_then(|c| c.fields.get(field as usize)) else {
            return err(E_AUTO_UNPROVED, d.span, format!("`{}` was said to have the ends of a field that it does not have", d.name));
        };
        let said = |what: &str| format!("the field `{}` of `{}` was said to have the numbers {from} to {to} only, {what}", f.name, d.name);
        let bad = |what: &str| err(E_AUTO_UNPROVED, d.span, said(what));
        let behind = u32::from(is_refinement(d));
        let mut number: TermRef = mk(Term::Var { idx: behind, span: Span::NONE });
        let mut ty = self.m.shift(&f.ty, behind + 1)?;
        for _ in 0..MOST_LAYERS {
            ty = self.m.whnf(ctx, &ty)?;
            let Some((of, args)) = data_of(&self.m, &ty).filter(|(of, _)| is_refinement(of)) else { break };
            let [value, says] = of.ctors[0].fields.as_slice() else { break };
            number = field_term(&self.m, ctx, number, REFINED_VALUE);
            let base = self.m.rebind(&value.ty, &args, 0)?;
            let given: Vec<TermRef> = args.into_iter().chain([number.clone()]).collect();
            // It is the type of the proof that is in the value.
            let says = self.m.rebind(&says.ty, &given, 0)?;
            ctx.push("_".into(), says, Mult::Ghost);
            number = self.m.shift(&number, 1)?;
            ty = self.m.shift(&base, 1)?;
        }
        if !matches!(&*self.m.whnf(ctx, &ty)?, Term::Global { name, .. } if **name == *I64) {
            return bad("but its values are no numbers");
        }
        let int = |value| mk(Term::Int { value, span: Span::NONE });
        for goal in [is_true(I64_LE, &int(from), &number), is_true(I64_LE, &number, &int(to))] {
            if self.proved(ctx, &goal)? != Some(true) {
                return self.unproved(E_AUTO_UNPROVED, d.span, said("and the solver does not prove it"));
            }
        }
        Ok(())
    }
}
