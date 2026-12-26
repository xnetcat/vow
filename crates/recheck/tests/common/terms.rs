//! Generic term surgery for the rejection suite and the fuzzer.
#![allow(dead_code)]

use std::rc::Rc;

use vow_core::{Arm, Decl, Motive, Span, Term, TermRef};

pub fn mk(t: Term) -> TermRef {
    Rc::new(t)
}
pub fn var(i: u32) -> TermRef {
    mk(Term::Var { idx: i, span: Span::NONE })
}
pub fn gl(n: &str) -> TermRef {
    mk(Term::Global { name: n.into(), span: Span::NONE })
}
pub fn int(v: i64) -> TermRef {
    mk(Term::Int { value: v, span: Span::NONE })
}
pub fn app(f: TermRef, args: &[TermRef]) -> TermRef {
    args.iter().fold(f, |f, a| mk(Term::App { fun: f, arg: a.clone(), span: Span::NONE }))
}

/// The direct subterms of `t`, in a fixed order.
pub fn children(t: &Term) -> Vec<TermRef> {
    match t {
        Term::Var { .. }
        | Term::Global { .. }
        | Term::Type { .. }
        | Term::Int { .. }
        | Term::Hole { .. }
        | Term::Own { .. }
        | Term::Str { .. }
        | Term::Float { .. }
        | Term::Auto { .. }
        | Term::LeftOut { .. } => vec![],
        Term::ByType { args, .. } => args.to_vec(),
        Term::Pi { dom, cod, .. } => vec![dom.clone(), cod.clone()],
        Term::Lam { dom, body, .. } => vec![dom.clone(), body.clone()],
        Term::App { fun, arg, .. } => vec![fun.clone(), arg.clone()],
        Term::Let { ty, val, body, .. } => ty.iter().cloned().chain([val.clone(), body.clone()]).collect(),
        Term::Eq { ty, lhs, rhs, .. } => vec![ty.clone(), lhs.clone(), rhs.clone()],
        Term::Refl { ty, val, .. } => vec![ty.clone(), val.clone()],
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            vec![ty.clone(), lhs.clone(), rhs.clone(), motive.clone(), proof.clone(), base.clone()]
        }
        Term::Match { scrut, scrut_ty, motive, arms, .. } => {
            let mut v = vec![scrut.clone()];
            v.extend(scrut_ty.iter().cloned());
            v.extend(motive.iter().map(|m| m.body.clone()));
            v.extend(arms.iter().map(|a| a.body.clone()));
            v
        }
        Term::Loop { vars, ret, ends, body, .. } => {
            let mut v: Vec<TermRef> = vars.iter().flat_map(|x| [x.ty.clone(), x.init.clone()]).collect();
            v.push(ret.clone());
            v.extend(ends.measure().cloned());
            v.push(body.clone());
            v
        }
        Term::Continue { args, .. } => args.clone(),
        Term::Break { value, .. } => vec![value.clone()],
        Term::Field { scrut, .. } => vec![scrut.clone()],
    }
}

/// `t` with its direct subterms replaced, in the order of [`children`].
pub fn with_children(t: &Term, c: Vec<TermRef>) -> TermRef {
    let mut it = c.into_iter();
    let mut n = || it.next().expect("child");
    let t2 = match t {
        Term::Pi { mult, name, span, .. } => Term::Pi { mult: *mult, name: name.clone(), dom: n(), cod: n(), span: *span },
        Term::Lam { mult, name, span, .. } => Term::Lam { mult: *mult, name: name.clone(), dom: n(), body: n(), span: *span },
        Term::App { span, .. } => Term::App { fun: n(), arg: n(), span: *span },
        Term::Let { mult, name, ty, span, run, .. } => {
            let ty = ty.as_ref().map(|_| n());
            Term::Let { mult: *mult, name: name.clone(), ty, val: n(), body: n(), span: *span, run: *run }
        }
        Term::Eq { span, .. } => Term::Eq { ty: n(), lhs: n(), rhs: n(), span: *span },
        Term::Refl { span, .. } => Term::Refl { ty: n(), val: n(), span: *span },
        Term::EqElim { span, .. } => Term::EqElim { ty: n(), lhs: n(), rhs: n(), motive: n(), proof: n(), base: n(), span: *span },
        Term::Match { scrut_ty, eq_name, motive, arms, borrow, span, .. } => {
            let scrut = n();
            let scrut_ty = scrut_ty.as_ref().map(|_| n());
            let motive = motive.as_ref().map(|m| Motive { name: m.name.clone(), body: n() });
            let arms = arms.iter().map(|a| Arm { body: n(), ..a.clone() }).collect();
            Term::Match { scrut, scrut_ty, eq_name: eq_name.clone(), motive, arms, borrow: *borrow, span: *span }
        }
        Term::Loop { vars, ends, span, .. } => {
            let vars = vars.iter().map(|v| vow_core::LoopVar { ty: n(), init: n(), ..v.clone() }).collect();
            Term::Loop { vars, ret: n(), ends: ends.map(|_| n()), body: n(), span: *span }
        }
        Term::Continue { args, span } => Term::Continue { args: args.iter().map(|_| n()).collect(), span: *span },
        Term::Break { span, .. } => Term::Break { value: n(), span: *span },
        Term::Field { field, span, .. } => Term::Field { scrut: n(), field: field.clone(), span: *span },
        leaf => leaf.clone(),
    };
    Rc::new(t2)
}

/// Rewrites top-down: where `f` answers `Some`, that replaces the node (not revisited).
pub fn rewrite(t: &TermRef, f: &mut dyn FnMut(&TermRef) -> Option<TermRef>) -> TermRef {
    if let Some(r) = f(t) {
        return r;
    }
    let cs = children(t);
    if cs.is_empty() {
        return t.clone();
    }
    let cs = cs.iter().map(|c| rewrite(c, f)).collect();
    with_children(t, cs)
}

/// Rewrites only the first node (pre-order) where `f` answers `Some`.
pub fn rewrite_first(t: &TermRef, f: &mut dyn FnMut(&TermRef) -> Option<TermRef>) -> TermRef {
    let mut done = false;
    rewrite(t, &mut |n| {
        if done {
            return Some(n.clone());
        }
        let r = f(n);
        if r.is_some() {
            done = true;
        }
        r
    })
}

/// Number of nodes.
pub fn size(t: &TermRef) -> usize {
    1 + children(t).iter().map(size).sum::<usize>()
}

/// The `n`th node in pre-order.
pub fn nth(t: &TermRef, n: usize) -> Option<TermRef> {
    let mut i = 0;
    let mut found = None;
    rewrite(t, &mut |x| {
        if found.is_some() {
            return Some(x.clone());
        }
        if i == n {
            found = Some(x.clone());
            return Some(x.clone());
        }
        i += 1;
        None
    });
    found
}

/// Replaces the `n`th node (pre-order) by `f(node)`.
pub fn replace_nth(t: &TermRef, n: usize, f: &mut dyn FnMut(&TermRef) -> TermRef) -> TermRef {
    let mut i = 0;
    let mut done = false;
    rewrite(t, &mut |x| {
        if done {
            return Some(x.clone());
        }
        if i == n {
            done = true;
            return Some(f(x));
        }
        i += 1;
        None
    })
}

/// The terms of a declaration, mutable through a closure that rebuilds it.
pub fn map_terms(d: &Decl, f: &mut dyn FnMut(&TermRef) -> TermRef) -> Decl {
    let ps = |ps: &[vow_core::Param], f: &mut dyn FnMut(&TermRef) -> TermRef| {
        ps.iter().map(|p| vow_core::Param { ty: f(&p.ty), ..p.clone() }).collect::<Vec<_>>()
    };
    match d {
        Decl::Data(x) => {
            let params = ps(&x.params, f);
            let ctors = x.ctors.iter().map(|c| vow_core::CtorDecl { fields: ps(&c.fields, f), ..c.clone() }).collect();
            Decl::Data(vow_core::DataDecl { params, ctors, ..x.clone() })
        }
        Decl::Fn(x) => Decl::Fn(map_fn(x, f)),
        Decl::Rec(x) => {
            let first = map_fn(&x.first, f);
            Decl::Rec(vow_core::RecDecl { first, rest: x.rest.iter().map(|m| map_fn(m, f)).collect(), span: x.span })
        }
        Decl::Axiom(x) => Decl::Axiom(vow_core::AxiomDecl { ty: f(&x.ty), ..x.clone() }),
        Decl::Extern(x) => {
            let params = ps(&x.params, f);
            Decl::Extern(vow_core::ExternDecl { params, ret: f(&x.ret), ..x.clone() })
        }
        Decl::TypeConst(x) => Decl::TypeConst(vow_core::TypeConstDecl { params: ps(&x.params, f), ..x.clone() }),
    }
}

fn map_fn(x: &vow_core::FnDecl, f: &mut dyn FnMut(&TermRef) -> TermRef) -> vow_core::FnDecl {
    let params = x.params.iter().map(|p| vow_core::Param { ty: f(&p.ty), ..p.clone() }).collect();
    let ret = f(&x.ret);
    let body = f(&x.body);
    let decreases = x.decreases.as_ref().map(&mut *f);
    vow_core::FnDecl { params, ret, body, decreases, ..x.clone() }
}

/// The body of a function declaration.
pub fn body(d: &Decl) -> TermRef {
    match d {
        Decl::Fn(f) => f.body.clone(),
        _ => panic!("not a fn"),
    }
}

pub fn with_body(d: &Decl, b: TermRef) -> Decl {
    match d {
        Decl::Fn(f) => Decl::Fn(vow_core::FnDecl { body: b, ..f.clone() }),
        _ => panic!("not a fn"),
    }
}
