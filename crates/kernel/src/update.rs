//! `x with { a = e, .. }`: `x` with other values in some fields (docs/LANGUAGE.md 3.7). The parser,
//! which does not know the fields, writes a match with one arm whose binders are the fields that
//! the new values mention, and in it a call of [`WITH`] with the new values. Here that becomes a
//! call of the constructor. A linear value is taken apart by a match with all fields; of one that
//! may be copied the constructor gets the fields that stay as `x.b`.
//!
//! What is made here is checked like a term from the source, so nothing is believed.

use std::borrow::Cow;
use std::cell::RefCell;

use vow_core::builtins::{WITH, WITH_FIELD};
use vow_core::rewrite::Slot;
use vow_core::{Arm, Diag, Mult, Name, Param, Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, R};
use crate::codes::*;
use crate::rest::{is_named_first, named_first, Named, FIRST};
use crate::term_util::{has_var, map_free, map_terms, mk, spine};
use crate::value::V;

/// The call of [`WITH`] in `t`, if it is that.
fn new_values(t: &Term) -> Option<Vec<&TermRef>> {
    let mut head = t;
    while let Term::App { fun, .. } = head {
        head = fun;
    }
    matches!(head, Term::Global { name, .. } if &**name == WITH).then(|| spine(t).1.into_iter().map(|(a, _)| a).collect())
}

/// What a variable or a field of the value is in the new term, below so many binders.
type Part<'a> = &'a dyn Fn(usize, u32, Span) -> TermRef;

/// What a field of the new value is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Given {
    /// This one of the new values.
    New(usize),
    /// A proof about a field that is new, which has to be found again.
    Again,
    /// The one of the old value.
    Old,
}

/// What each of `fields` is when the first `values` of `binders` are the fields with new values.
fn given(fields: &[Param], binders: &[usize], values: usize) -> Vec<Given> {
    let mut out: Vec<Given> = Vec::with_capacity(fields.len());
    for (j, f) in fields.iter().enumerate() {
        let depends = |i: usize| u32::try_from(j - 1 - i).is_ok_and(|v| has_var(&f.ty, v));
        let again = || f.mult == Mult::Ghost && (0..j).any(|i| out[i] != Given::Old && depends(i));
        let new = binders.iter().take(values).position(|b| *b == j).map(Given::New);
        out.push(new.unwrap_or(if again() { Given::Again } else { Given::Old }));
    }
    out
}

struct Update<'a> {
    /// Where the `with` is. One in a new value has its own call of [`WITH`], at another place.
    at: Span,
    /// The constructor and the arguments of its type, outside the match.
    ctor: Name,
    args: Vec<TermRef>,
    fields: &'a [Param],
    /// Of each binder of the arm, the field.
    binders: Vec<usize>,
    /// Whether the arm has the equation of the match, and has it still.
    proof: (u32, u32),
    /// How many fields are bound in the new term.
    bound: u32,
    /// What each field of the new value is.
    given: RefCell<Vec<Given>>,
    field: Part<'a>,
}

impl Update<'_> {
    /// `t`, below `k` binders of the arm that are not its fields, in the new term.
    fn term(&self, t: &TermRef, k: u32) -> TermRef {
        map_terms(t, k, &|t, k| {
            // Around the new term, `k` counts the equation as in the old one.
            let inner = k - self.proof.0 + self.proof.1;
            if let Term::Var { idx, span } = &**t {
                let named = u32::try_from(self.binders.len()).unwrap_or(u32::MAX);
                return Some(match idx.checked_sub(k) {
                    None => t.clone(),
                    Some(i) if i < named => (self.field)(self.binders[(named - 1 - i) as usize], inner, *span),
                    Some(i) => mk(Term::Var { idx: (i - named).saturating_add(self.bound).saturating_add(inner), span: *span }),
                });
            }
            let span = t.span();
            let values = new_values(t).filter(|_| span == self.at)?;
            let end = Span::new(span.file, span.end.saturating_sub(1), span.end.saturating_sub(1));
            let up = self.bound.saturating_add(inner);
            let mut call = mk(Term::Global { name: self.ctor.clone(), span });
            let add = |fun: TermRef, arg: TermRef| mk(Term::App { fun, arg, span });
            for a in &self.args {
                call = add(call, map_free(a, 0, &|v| v.saturating_add(up)));
            }
            let all = given(self.fields, &self.binders, values.len());
            for (j, g) in all.iter().enumerate() {
                let arg = match g {
                    Given::New(i) => self.term(values[*i], k),
                    Given::Again => mk(Term::Auto { span: end }),
                    Given::Old => (self.field)(j, inner, end),
                };
                call = add(call, arg);
            }
            *self.given.borrow_mut() = all;
            Some(call)
        })
    }
}

impl Checker<'_> {
    /// Notes what the `with` that `u` was made of stands for.
    fn find_update(&self, ctx: &Ctx, u: &Update, args: &[V], how: &str) {
        self.find(u.at, Slot::With, |me| {
            let ctor = u.ctor.rsplit('.').next().unwrap_or_default();
            let given = u.given.borrow();
            let fields = u.fields.iter().zip(given.iter()).map(|(f, g)| match g {
                Given::New(i) => format!("\t{} {i}", f.name),
                Given::Again => format!("\t{} auto", f.name),
                Given::Old => format!("\t{}", f.name),
            });
            let (start, hidden) = me.starts(ctx, &u.ctor, args);
            (format!("{how}\n{ctor}\t{start}{}", fields.collect::<String>()), hidden)
        });
    }

    /// The match `t` that the parser writes for `x with { .. }`, where `x` is `se` of the type
    /// `sty`, as one that the language has.
    pub(crate) fn update<'a>(&mut self, ctx: &mut Ctx, t: &'a Term, (se, sty): (&Term, &V), mode: Mode) -> R<Named<'a>> {
        let Term::Match { scrut, eq_name, arms, span, .. } = t else { return Err(()) };
        let [arm] = arms.as_slice() else { return Err(()) };
        let Some((name, decl, args)) = self.data_type(sty) else {
            let d = Diag::new(E_WITH_CTORS, scrut.span(), "`with` changes fields: expected a value of a data type");
            self.diags.push(d.note(format!("actual: {}", self.show(ctx, sty))));
            return Err(());
        };
        let [ctor] = decl.ctors.as_slice() else {
            let names: Vec<&str> = decl.ctors.iter().map(|c| &*c.name).collect();
            let message = format!("`with` needs a type with one constructor, and `{name}` has {}", names.len());
            let d = Diag::new(E_WITH_CTORS, scrut.span(), message).note(format!("constructors: {}", names.join(", ")));
            self.diags.push(d.note("hint: `match` on the value and call the constructor with the new values"));
            return Err(());
        };
        let mut binders = Vec::with_capacity(arm.binders.len());
        for b in &arm.binders {
            let field = b.strip_prefix(WITH_FIELD).and_then(|b| b.split_once('_')).map_or(&**b, |(_, field)| field);
            let Some(i) = ctor.fields.iter().position(|f| &*f.name == field) else {
                let list: Vec<&str> = ctor.fields.iter().map(|f| &*f.name).collect();
                let d = Diag::new(E_UNKNOWN_FIELD, *span, format!("`{name}` has no field `{field}`"));
                self.diags.push(d.note(format!("fields: {}", if list.is_empty() { "none".into() } else { list.join(", ") })));
                return Err(());
            };
            binders.push(i);
        }
        let linear = mode == Mode::Runtime && self.is_linear(ctx, sty);
        if !linear && !matches!(se, Term::Var { .. }) {
            return Ok(Named::Instead(named_first(t, scrut, &FIRST.into(), *span)));
        }
        let of = args;
        let args = of.iter().map(|a| self.quote(ctx, a, *span)).collect::<R<Vec<_>>>()?;
        let proof = u32::from(eq_name.is_some());
        let n = u32::try_from(ctor.fields.len()).unwrap_or(u32::MAX);
        let name: Name = format!("{name}.{}", ctor.name).into();
        let given = RefCell::default();
        if linear {
            let field = |i: usize, k: u32, span| {
                let i = u32::try_from(i).unwrap_or(u32::MAX);
                mk(Term::Var { idx: (n - 1 - i).saturating_add(k), span })
            };
            let u = Update {
                at: arm.span,
                ctor: name,
                args,
                fields: &ctor.fields,
                binders,
                proof: (proof, proof),
                bound: n,
                given,
                field: &field,
            };
            let body = u.term(&arm.body, proof);
            self.find_update(ctx, &u, of, "parts");
            let binders = ctor.fields.iter().map(|f| f.name.clone()).collect();
            let arm = Arm { ctor: ctor.name.clone(), binders, mults: Vec::new(), body, span: arm.span };
            return Ok(Named::Arms(Cow::Owned(vec![arm])));
        }
        let field = |i: usize, k: u32, span| {
            mk(Term::Field { scrut: map_free(scrut, 0, &|v| v.saturating_add(k)), field: ctor.fields[i].name.clone(), span })
        };
        let u = Update { at: arm.span, ctor: name, args, fields: &ctor.fields, binders, proof: (proof, 0), bound: 0, given, field: &field };
        let new = u.term(&arm.body, proof);
        self.find_update(ctx, &u, of, if is_named_first(ctx, scrut) { "value" } else { "place" });
        Ok(Named::Instead(new))
    }
}
