//! Which constructors a program can build at all.
//!
//! The arm of a constructor that nothing builds never runs, so what only such arms need is no part
//! of the program: a server that never asks for TLS does not carry it, although the type of its
//! connections has a case for it. An arm counts only once its constructor is built somewhere else,
//! which is the least set there is: what an arm for `secure` builds again proves nothing.
//!
//! Everything else errs on the side of building: what is mentioned in a type or a proof counts, all
//! constructors of the types that builtins, the host and the callers of exports deal with are built
//! by them, and types are not told apart by their arguments. A wrong answer cannot pass unseen:
//! wherever the lowering makes a value it asks whether its constructor is in the set
//! (`Lowerer::check_built`), and a program where one is not is refused as an internal error.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use vow_core::builtins::{BOOL_FALSE, BOOL_TRUE, UNIT_UNIT};
use vow_core::{Decl, Name, Term, TermRef};
use vow_kernel::Env;

use crate::compile::Replaced;
use crate::term::spine;
use crate::{quick, walk_globals};

/// The names of constructors, with that of their type before them.
pub(crate) struct Built(HashSet<String>);

impl Built {
    pub(crate) fn has(&self, data: &str, ctor: &str) -> bool {
        self.0.contains(&format!("{data}.{ctor}"))
    }

    /// For a program that starts with the function `first` and those that the host may call.
    pub(crate) fn of(env: &Env, replaced: &Replaced, first: &[&str], exports: &[&str]) -> Built {
        let mut s = Scan {
            env,
            replaced,
            built: HashSet::new(),
            seen: HashSet::new(),
            types: HashSet::new(),
            waiting: HashMap::new(),
            queue: Vec::new(),
        };
        // What comparisons and statements give.
        for ctor in [BOOL_TRUE, BOOL_FALSE, UNIT_UNIT] {
            s.build(ctor);
        }
        for name in first.iter().chain(exports) {
            s.global(replaced.get(&Name::from(*name)));
        }
        for name in exports {
            if let Some(Decl::Fn(f)) = env.decl(name) {
                f.params.iter().for_each(|p| s.outside(&p.ty));
            }
        }
        while let Some(t) = s.queue.pop() {
            s.visit(&t);
        }
        Built(s.built)
    }
}

struct Scan<'e> {
    env: &'e Env,
    replaced: &'e Replaced,
    built: HashSet<String>,
    /// Functions and builtins that were reached, and types whose constructors are all built.
    seen: HashSet<String>,
    /// Functions that were reached as part of a type.
    types: HashSet<String>,
    /// The bodies of arms whose constructors nothing has built so far.
    waiting: HashMap<String, Vec<TermRef>>,
    queue: Vec<TermRef>,
}

impl Scan<'_> {
    fn global(&mut self, name: &str) {
        match self.env.decl(name) {
            Some(d @ (Decl::Fn(_) | Decl::Rec(_))) => {
                if self.seen.insert(name.to_string()) {
                    self.queue.extend(d.fns().map(|f| f.body.clone()));
                    if let Some(other) = quick::called(name) {
                        self.global(other);
                    }
                }
            }
            Some(Decl::Extern(e)) => {
                if self.seen.insert(name.to_string()) {
                    let e = e.clone();
                    e.params.iter().for_each(|p| self.outside(&p.ty));
                    self.outside(&e.ret);
                }
            }
            // The declaration of a constructor is that of its type.
            Some(Decl::Data(d)) if *d.name == *name => {}
            Some(Decl::TypeConst(_) | Decl::Axiom(_)) => {}
            Some(Decl::Data(_)) => self.build(name),
            // A primitive: like a builtin.
            None => {
                if self.seen.insert(name.to_string()) {
                    if let Some(ty) = self.env.global_type(name) {
                        self.outside(&ty);
                    }
                }
            }
        }
    }

    fn build(&mut self, ctor: &str) {
        if self.built.insert(ctor.to_string()) {
            self.queue.extend(self.waiting.remove(ctor).unwrap_or_default());
        }
    }

    /// A value of the type `ty` may come from somewhere that is no part of the program.
    fn outside(&mut self, ty: &TermRef) {
        let mut names = Vec::new();
        walk_globals(ty, &mut |n| names.push(n.to_string()));
        for name in names {
            match self.env.decl(&name) {
                Some(Decl::Data(d)) if self.seen.insert(name.clone()) => {
                    let d = d.clone();
                    for c in &d.ctors {
                        self.build(&format!("{}.{}", d.name, c.name));
                        c.fields.iter().for_each(|f| self.outside(&f.ty));
                    }
                }
                // A function that gives a type: any that it mentions.
                Some(Decl::Fn(f)) if self.types.insert(name.clone()) => {
                    let body = f.body.clone();
                    self.outside(&body);
                }
                _ => {}
            }
        }
    }

    fn visit(&mut self, t: &TermRef) {
        match &**t {
            Term::Match { scrut, scrut_ty, arms, .. } => {
                self.visit(scrut);
                let data = scrut_ty.as_ref().and_then(|st| match &**spine(st).0 {
                    Term::Global { name, .. } if matches!(self.env.decl(name), Some(Decl::Data(_))) => Some(name.clone()),
                    _ => None,
                });
                for a in arms {
                    match &data {
                        Some(d) => {
                            let ctor = format!("{d}.{}", a.ctor);
                            if self.built.contains(&ctor) {
                                self.visit(&a.body);
                            } else {
                                self.waiting.entry(ctor).or_default().push(Rc::clone(&a.body));
                            }
                        }
                        None => self.visit(&a.body),
                    }
                }
            }
            Term::Let { val, body, .. } => {
                self.visit(val);
                self.visit(body);
            }
            Term::App { fun, arg, .. } => {
                self.visit(fun);
                self.visit(arg);
            }
            Term::Lam { body, .. } => self.visit(body),
            Term::Loop { vars, body, .. } => {
                vars.iter().for_each(|v| self.visit(&v.init));
                self.visit(body);
            }
            Term::Continue { args, .. } => args.iter().for_each(|a| self.visit(a)),
            Term::Break { value, .. } => self.visit(value),
            Term::Field { scrut, .. } => self.visit(scrut),
            Term::ByType { args, .. } => args.iter().for_each(|a| self.visit(a)),
            Term::EqElim { base, .. } => self.visit(base),
            Term::Global { name, .. } => self.global(self.replaced.get(name)),
            // Types, proofs and constants: nothing of them is left at run time.
            Term::Pi { .. } | Term::Eq { .. } | Term::Refl { .. } => {}
            Term::Var { .. } | Term::Type { .. } | Term::Int { .. } | Term::Hole { .. } | Term::LeftOut { .. } | Term::Own { .. } => {}
            Term::Str { .. } | Term::Auto { .. } | Term::Float { .. } => {}
        }
    }
}
