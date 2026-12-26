//! A declaration with other names for the globals in it.

use std::collections::HashMap;
use std::rc::Rc;

use crate::{Arm, CtorDecl, DataDecl, Decl, FnDecl, LoopVar, MemberOf, Motive, Name, Param, RecDecl, Term, TermRef};

/// Gives globals new names: `new` says which, and nothing for one that keeps its own.
pub struct Rename<'a> {
    new: &'a dyn Fn(&str) -> Option<Name>,
    /// The terms that occur more than once, by address, with what became of each. They are held, so that no other gets the address.
    known: HashMap<*const Term, (TermRef, TermRef)>,
}

impl<'a> Rename<'a> {
    pub fn new(new: &'a dyn Fn(&str) -> Option<Name>) -> Rename<'a> {
        Rename { new, known: HashMap::new() }
    }

    fn name(&self, n: &Name) -> Name {
        (self.new)(n).unwrap_or_else(|| n.clone())
    }

    /// The name of a parameter; that of one for a member of an interface, `T.Ord.le`, has the name of a global in it.
    fn param(&self, n: &Name) -> Name {
        match n.split_once('.').and_then(|(of, member)| Some((of, (self.new)(member)?))) {
            Some((of, member)) => format!("{of}.{member}").into(),
            None => n.clone(),
        }
    }

    fn params(&mut self, ps: &[Param]) -> Vec<Param> {
        ps.iter().map(|p| Param { name: self.param(&p.name), ty: self.term(&p.ty), ..p.clone() }).collect()
    }

    fn function(&mut self, f: &FnDecl) -> FnDecl {
        FnDecl {
            name: self.name(&f.name),
            params: self.params(&f.params),
            ret: self.term(&f.ret),
            body: self.term(&f.body),
            decreases: f.decreases.as_ref().map(|m| self.term(m)),
            member: f.member.as_ref().map(|m| MemberOf { of: m.of.as_ref().map(|of| self.name(of)), member: self.name(&m.member) }),
            ..f.clone()
        }
    }

    pub fn decl(&mut self, d: &Decl) -> Decl {
        match d {
            Decl::Data(d) => Decl::Data(DataDecl {
                name: self.name(&d.name),
                params: self.params(&d.params),
                ctors: d.ctors.iter().map(|c| CtorDecl { fields: self.params(&c.fields), ..c.clone() }).collect(),
                ..d.clone()
            }),
            Decl::Fn(f) => Decl::Fn(self.function(f)),
            Decl::Rec(r) => {
                let first = self.function(&r.first);
                Decl::Rec(RecDecl { first, rest: r.rest.iter().map(|f| self.function(f)).collect(), span: r.span })
            }
            Decl::Axiom(a) => Decl::Axiom(crate::AxiomDecl { name: self.name(&a.name), ty: self.term(&a.ty), span: a.span }),
            Decl::Extern(e) => Decl::Extern(crate::ExternDecl {
                name: self.name(&e.name),
                params: self.params(&e.params),
                ret: self.term(&e.ret),
                ..e.clone()
            }),
            Decl::TypeConst(t) => {
                Decl::TypeConst(crate::TypeConstDecl { name: self.name(&t.name), params: self.params(&t.params), ..t.clone() })
            }
        }
    }

    pub fn term(&mut self, t: &TermRef) -> TermRef {
        let shared = Rc::strong_count(t) > 1;
        if let Some((_, new)) = self.known.get(&Rc::as_ptr(t)).filter(|_| shared) {
            return new.clone();
        }
        let new = self.parts(t);
        if shared {
            self.known.insert(Rc::as_ptr(t), (t.clone(), new.clone()));
        }
        new
    }

    fn parts(&mut self, t: &TermRef) -> TermRef {
        let mut new = (**t).clone();
        match &mut new {
            Term::Global { name, .. } => match (self.new)(name) {
                Some(n) => *name = n,
                None => return t.clone(),
            },
            Term::Var { .. }
            | Term::Type { .. }
            | Term::Int { .. }
            | Term::Hole { .. }
            | Term::LeftOut { .. }
            | Term::Own { .. }
            | Term::Str { .. }
            | Term::Auto { .. }
            | Term::Float { .. } => return t.clone(),
            Term::Pi { dom: a, cod: b, .. }
            | Term::Lam { dom: a, body: b, .. }
            | Term::App { fun: a, arg: b, .. }
            | Term::Refl { ty: a, val: b, .. } => {
                *a = self.term(a);
                *b = self.term(b);
            }
            Term::Let { ty, val, body, .. } => {
                for x in ty.iter_mut().chain([val, body]) {
                    *x = self.term(x);
                }
            }
            Term::Eq { ty, lhs, rhs, .. } => {
                for x in [ty, lhs, rhs] {
                    *x = self.term(x);
                }
            }
            Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
                for x in [ty, lhs, rhs, motive, proof, base] {
                    *x = self.term(x);
                }
            }
            Term::Match { scrut, scrut_ty, motive, arms, .. } => {
                *scrut = self.term(scrut);
                if let Some(ty) = scrut_ty {
                    *ty = self.term(ty);
                }
                if let Some(m) = motive {
                    *m = Motive { body: self.term(&m.body), ..m.clone() };
                }
                for a in arms {
                    *a = Arm { body: self.term(&a.body), ..a.clone() };
                }
            }
            Term::Loop { vars, ret, ends, body, .. } => {
                for v in vars {
                    *v = LoopVar { ty: self.term(&v.ty), init: self.term(&v.init), ..v.clone() };
                }
                *ret = self.term(ret);
                *ends = ends.map(|m| self.term(m));
                *body = self.term(body);
            }
            Term::Continue { args, .. } => {
                for a in args {
                    *a = self.term(a);
                }
            }
            Term::Break { value: x, .. } => *x = self.term(x),
            Term::Field { scrut, field, .. } => {
                *scrut = self.term(scrut);
                // That of a member of an interface is the name of a global. Those of values have no dot.
                if field.contains('.') {
                    *field = self.name(field);
                }
            }
            Term::ByType { args, .. } => {
                for a in args {
                    *a = self.term(a);
                }
            }
        }
        Rc::new(new)
    }
}
