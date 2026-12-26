//! A declaration at another place.

use std::rc::Rc;

use crate::decl::{AxiomDecl, CtorDecl, DataDecl, Decl, ExternDecl, FnDecl, Param, RecDecl, TypeConstDecl};
use crate::diag::Span;
use crate::term::{Arm, LoopVar, Motive, Rounds, Term, TermRef};

/// `d` with `span` in the place of every position in it.
pub fn at(d: &Decl, span: Span) -> Decl {
    moved(d, &|_| span)
}

/// `d` with `to` of each position in the place of that.
pub fn moved(d: &Decl, to: &dyn Fn(Span) -> Span) -> Decl {
    // Its terms are as deep as the source of a program can make them.
    let work = || match d {
        Decl::Data(d) => Decl::Data(DataDecl {
            params: params(&d.params, to),
            ctors: d.ctors.iter().map(|c| CtorDecl { name: c.name.clone(), fields: params(&c.fields, to), span: to(c.span) }).collect(),
            span: to(d.span),
            ..d.clone()
        }),
        Decl::Fn(f) => Decl::Fn(function(f, to)),
        Decl::Rec(r) => {
            Decl::Rec(RecDecl { first: function(&r.first, to), rest: r.rest.iter().map(|f| function(f, to)).collect(), span: to(r.span) })
        }
        Decl::Axiom(a) => Decl::Axiom(AxiomDecl { name: a.name.clone(), ty: term(&a.ty, to), span: to(a.span) }),
        Decl::Extern(e) => Decl::Extern(ExternDecl { params: params(&e.params, to), ret: term(&e.ret, to), span: to(e.span), ..e.clone() }),
        Decl::TypeConst(t) => Decl::TypeConst(TypeConstDecl { params: params(&t.params, to), span: to(t.span), ..t.clone() }),
    };
    // SAFETY: the closure only copies terms, and the caller waits for it.
    unsafe { crate::stack::on_big_stack(work) }
}

fn function(f: &FnDecl, to: &dyn Fn(Span) -> Span) -> FnDecl {
    FnDecl {
        params: params(&f.params, to),
        ret: term(&f.ret, to),
        body: term(&f.body, to),
        decreases: f.decreases.as_ref().map(|t| term(t, to)),
        span: to(f.span),
        ..f.clone()
    }
}

fn params(p: &[Param], to: &dyn Fn(Span) -> Span) -> Vec<Param> {
    p.iter().map(|p| Param { mult: p.mult, name: p.name.clone(), ty: term(&p.ty, to), span: to(p.span) }).collect()
}

fn term(t: &TermRef, to: &dyn Fn(Span) -> Span) -> TermRef {
    let on = |t: &TermRef| term(t, to);
    let all = |ts: &[TermRef]| ts.iter().map(on).collect::<Vec<_>>();
    let span = to(t.span());
    Rc::new(match &**t {
        Term::Var { idx, .. } => Term::Var { idx: *idx, span },
        Term::Global { name, .. } => Term::Global { name: name.clone(), span },
        Term::Type { level, .. } => Term::Type { level: *level, span },
        Term::Pi { mult, name, dom, cod, .. } => Term::Pi { mult: *mult, name: name.clone(), dom: on(dom), cod: on(cod), span },
        Term::Lam { mult, name, dom, body, .. } => Term::Lam { mult: *mult, name: name.clone(), dom: on(dom), body: on(body), span },
        Term::App { fun, arg, .. } => Term::App { fun: on(fun), arg: on(arg), span },
        Term::Let { mult, name, ty, val, body, run, .. } => {
            Term::Let { mult: *mult, name: name.clone(), ty: ty.as_ref().map(on), val: on(val), body: on(body), span, run: *run }
        }
        Term::Int { value, .. } => Term::Int { value: *value, span },
        Term::Eq { ty, lhs, rhs, .. } => Term::Eq { ty: on(ty), lhs: on(lhs), rhs: on(rhs), span },
        Term::Refl { ty, val, .. } => Term::Refl { ty: on(ty), val: on(val), span },
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            Term::EqElim { ty: on(ty), lhs: on(lhs), rhs: on(rhs), motive: on(motive), proof: on(proof), base: on(base), span }
        }
        Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, .. } => Term::Match {
            scrut: on(scrut),
            scrut_ty: scrut_ty.as_ref().map(on),
            eq_name: eq_name.clone(),
            motive: motive.as_ref().map(|m| Motive { name: m.name.clone(), body: on(&m.body) }),
            arms: arms
                .iter()
                .map(|a| Arm {
                    ctor: a.ctor.clone(),
                    binders: a.binders.clone(),
                    mults: a.mults.clone(),
                    body: on(&a.body),
                    span: to(a.span),
                })
                .collect(),
            borrow: *borrow,
            span,
        },
        Term::Hole { .. } => Term::Hole { span },
        Term::Own { .. } => Term::Own { span },
        Term::Str { bytes, .. } => Term::Str { bytes: bytes.clone(), span },
        Term::Auto { .. } => Term::Auto { span },
        Term::Loop { vars, ret, ends, body, .. } => Term::Loop {
            vars: vars
                .iter()
                .map(|v| LoopVar { mult: v.mult, name: v.name.clone(), ty: on(&v.ty), init: on(&v.init), span: to(v.span) })
                .collect(),
            ret: on(ret),
            ends: match ends {
                Rounds::By(m) => Rounds::By(on(m)),
                Rounds::Unsaid | Rounds::Apart | Rounds::Forever => ends.clone(),
            },
            body: on(body),
            span,
        },
        Term::Continue { args, .. } => Term::Continue { args: all(args), span },
        Term::Break { value, .. } => Term::Break { value: on(value), span },
        Term::Float { bits, .. } => Term::Float { bits: *bits, span },
        Term::Field { scrut, field, .. } => Term::Field { scrut: on(scrut), field: field.clone(), span },
        Term::LeftOut { .. } => Term::LeftOut { span },
        Term::ByType { form, args, .. } => Term::ByType { form: *form, args: [on(&args[0]), on(&args[1])], span },
    })
}
