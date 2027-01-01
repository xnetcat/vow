//! A small builder for elaborated terms with named variables, converted to de Bruijn
//! indices, and a `Signatures` table.
#![allow(dead_code)]

use std::collections::HashMap;
use std::rc::Rc;
use vow_core::{Arm, Decl, Diag, FnDecl, FnKind, LoopVar, Mult, Param, Run, Span, Term, TermRef};
use vow_linear::{Built, Signatures};

pub use Mult::{Ghost as G, Linear as L, Many as M, Ref as R};

pub struct Sigs(pub HashMap<String, Vec<Mult>>);

impl Signatures for Sigs {
    fn params(&self, global: &str) -> Option<Vec<Mult>> {
        self.0.get(global).cloned()
    }
    /// Constructors, builtins and projections cannot run on their own; `sum` and `f3` are
    /// functions without effects.
    fn runs(&self, global: &str) -> Option<FnKind> {
        if !self.0.contains_key(global) || global.contains('.') || ["at", "key", "longer", "add", "lt"].contains(&global) {
            return None;
        }
        Some(if ["sum", "f3"].contains(&global) { FnKind::Total } else { FnKind::Proc })
    }
    /// `at(ghost, ref whole, index)` is a part of `whole`, `key(ref whole, ref by)` too, and `longer(ref, ref)` of both.
    fn lends(&self, global: &str) -> Option<Vec<u32>> {
        match global {
            "at" => Some(vec![1]),
            "key" => Some(vec![0]),
            "longer" => Some(vec![0, 1]),
            _ => None,
        }
    }
    fn built(&self, global: &str) -> Option<Built> {
        let (data, _) = global.split_once('.')?;
        match data {
            "Pair" | "Box" => Some(Built::InPlace),
            "List" => Some(Built::InBlocks),
            _ => None,
        }
    }
}

/// The table the hand-written tests use.
pub fn std_sigs() -> Sigs {
    let t: &[(&str, &[Mult])] = &[
        ("Array.new", &[G, M, M, G]),
        ("Array.get", &[G, G, R, M, G, G]),
        ("Array.set", &[G, G, L, M, M, G, G]),
        ("Array.len", &[G, G, R]),
        ("Array.drop", &[G, G, L]),
        ("consume", &[L]),
        ("peek", &[R]),
        ("f", &[R, L]),
        ("f2", &[L, R]),
        ("g", &[M, L]),
        ("two_refs", &[R, R]),
        ("ghostf", &[G]),
        ("add", &[M, M]),
        ("lt", &[M, M]),
        ("Pair.mk", &[L, L]),
        ("Box.mk", &[L]),
        ("List.nil", &[G]),
        ("List.cons", &[G, M, L]),
        ("sum", &[R]),
        ("free", &[L]),
        ("hof", &[M, L]),
        ("at", &[G, R, M]),
        ("key", &[R, R]),
        ("longer", &[R, R]),
        ("twice", &[M]),
    ];
    Sigs(t.iter().map(|(n, m)| (n.to_string(), m.to_vec())).collect())
}

/// A term with named variables.
#[derive(Clone)]
pub enum N {
    V(&'static str),
    /// A raw de Bruijn index, for ill-scoped tests.
    Idx(u32),
    Int,
    Str,
    Hole,
    G(&'static str),
    Call(&'static str, Vec<N>),
    Ap(Box<N>, Vec<N>),
    Let(Mult, &'static str, Box<N>, Box<N>),
    /// A `let` with a mark.
    Run(Run, Mult, &'static str, Box<N>, Box<N>),
    Lam(Mult, &'static str, Box<N>),
    /// `let f: (each of these) -> _ = val; body`
    LetFn(Vec<Mult>, &'static str, Box<N>, Box<N>),
    Match(Box<N>, Option<&'static str>, Vec<ArmN>),
    /// A match marked as borrowing, whatever it looks at. (A `Match` on a `ref` variable is
    /// marked too.)
    Borrow(Box<N>, Vec<ArmN>),
    Loop(Vec<(Mult, &'static str, N)>, Box<N>),
    Cont(Vec<N>),
    Brk(Box<N>),
    EqElim([Box<N>; 5], Box<N>),
    Eq(Box<N>, Box<N>),
    Refl(Box<N>),
}

#[derive(Clone)]
pub struct ArmN {
    pub ctor: &'static str,
    pub binders: Vec<(&'static str, Mult)>,
    /// Overrides the multiplicities, for malformed-input tests.
    pub raw_mults: Option<Vec<Mult>>,
    pub body: N,
}

pub fn v(n: &'static str) -> N {
    N::V(n)
}
pub fn call(f: &'static str, args: Vec<N>) -> N {
    N::Call(f, args)
}
pub fn let_(m: Mult, x: &'static str, val: N, body: N) -> N {
    N::Let(m, x, Box::new(val), Box::new(body))
}
/// `par let x = .., y = ..; body`
pub fn par(branches: Vec<(Mult, &'static str, N)>, body: N) -> N {
    let last = branches.len() - 1;
    branches
        .into_iter()
        .enumerate()
        .rev()
        .fold(body, |body, (i, (m, x, val))| N::Run(if i == last { Run::Here } else { Run::WithNext }, m, x, Box::new(val), Box::new(body)))
}
pub fn spawn(call: N, body: N) -> N {
    N::Run(Run::Spawn, M, "_", Box::new(call), Box::new(body))
}
pub fn lam(m: Mult, x: &'static str, body: N) -> N {
    N::Lam(m, x, Box::new(body))
}
pub fn mat(s: N, arms: Vec<ArmN>) -> N {
    N::Match(Box::new(s), None, arms)
}
pub fn arm(ctor: &'static str, binders: &[(&'static str, Mult)], body: N) -> ArmN {
    ArmN { ctor, binders: binders.to_vec(), raw_mults: None, body }
}
pub fn lp(vars: Vec<(Mult, &'static str, N)>, body: N) -> N {
    N::Loop(vars, Box::new(body))
}
pub fn cont(args: Vec<N>) -> N {
    N::Cont(args)
}
pub fn brk(x: N) -> N {
    N::Brk(Box::new(x))
}
/// `let f: (these parameters) -> _ = val; body`
pub fn let_fn(ms: &[Mult], f: &'static str, val: N, body: N) -> N {
    N::LetFn(ms.to_vec(), f, Box::new(val), Box::new(body))
}
/// A call of a variable.
pub fn ap(f: &'static str, args: Vec<N>) -> N {
    N::Ap(Box::new(v(f)), args)
}
/// `if c { t } else { e }` as a match on a `Bool`.
pub fn ite(c: N, t: N, e: N) -> N {
    mat(c, vec![arm("true", &[], t), arm("false", &[], e)])
}
pub fn new_arr() -> N {
    call("Array.new", vec![N::Hole, N::Int, N::Int, N::Hole])
}
pub fn set(a: N) -> N {
    call("Array.set", vec![N::Hole, N::Hole, a, N::Int, N::Int, N::Hole, N::Hole])
}
pub fn get(a: N) -> N {
    call("Array.get", vec![N::Hole, N::Hole, a, N::Int, N::Hole, N::Hole])
}
pub fn drop_(a: N) -> N {
    call("Array.drop", vec![N::Hole, N::Hole, a])
}

/// The element of `whole` at the index `i`.
pub fn at(whole: N, i: N) -> N {
    call("at", vec![N::Hole, whole, i])
}
/// The field `x` of `whole`, which has the fields `fields`.
pub fn field(whole: N, fields: &[(&'static str, Mult)], x: &'static str) -> N {
    N::Borrow(Box::new(whole), vec![arm("mk", fields, v(x))])
}
pub fn borrow(s: N, arms: Vec<ArmN>) -> N {
    N::Borrow(Box::new(s), arms)
}

pub struct Builder {
    next: u32,
    scope: Vec<(&'static str, Mult)>,
}

impl Builder {
    fn span(&mut self) -> Span {
        self.next += 1;
        Span::new(0, self.next * 10, self.next * 10 + 5)
    }

    fn var(&self, x: &str) -> u32 {
        let pos = self.scope.iter().rposition(|(y, _)| *y == x).unwrap_or_else(|| panic!("unbound test name {x}"));
        (self.scope.len() - 1 - pos) as u32
    }

    pub fn term(&mut self, n: &N) -> TermRef {
        let span = self.span();
        Rc::new(match n {
            N::V(x) => Term::Var { idx: self.var(x), span },
            N::Idx(i) => Term::Var { idx: *i, span },
            N::Int => Term::Int { value: 0, span },
            N::Str => Term::Str { bytes: Rc::from(&b"s"[..]), span },
            N::Hole => Term::Hole { span },
            N::G(g) => Term::Global { name: Rc::from(*g), span },
            N::Call(f, args) => {
                let head = Rc::new(Term::Global { name: Rc::from(*f), span });
                return self.spine(head, args);
            }
            N::Ap(h, args) => {
                let head = self.term(h);
                return self.spine(head, args);
            }
            N::Let(m, x, val, body) => {
                let val = self.term(val);
                self.scope.push((x, *m));
                let body = self.term(body);
                self.scope.pop();
                Term::Let { mult: *m, name: Rc::from(*x), ty: Some(hole()), val, body, span, run: Default::default() }
            }
            N::Run(run, m, x, val, body) => {
                let val = self.term(val);
                self.scope.push((x, *m));
                let body = self.term(body);
                self.scope.pop();
                Term::Let { mult: *m, name: Rc::from(*x), ty: Some(hole()), val, body, span, run: *run }
            }
            N::LetFn(ms, x, val, body) => {
                let val = self.term(val);
                self.scope.push((x, M));
                let body = self.term(body);
                self.scope.pop();
                let ty = ms.iter().rev().fold(hole(), |cod, m| Rc::new(Term::Pi { mult: *m, name: Rc::from("_"), dom: hole(), cod, span }));
                Term::Let { mult: M, name: Rc::from(*x), ty: Some(ty), val, body, span, run: Default::default() }
            }
            N::Lam(m, x, body) => {
                self.scope.push((x, *m));
                let body = self.term(body);
                self.scope.pop();
                Term::Lam { mult: *m, name: Rc::from(*x), dom: hole(), body, span }
            }
            N::Match(s, _, arms) | N::Borrow(s, arms) => {
                let eq = if let N::Match(_, eq, _) = n { *eq } else { None };
                let borrow = match (n, &**s) {
                    (N::Borrow(..), _) => true,
                    (_, N::V(x)) => self.scope.iter().rev().find(|(y, _)| y == x).is_some_and(|(_, m)| *m == R),
                    _ => false,
                };
                let scrut = self.term(s);
                let arms = arms
                    .iter()
                    .map(|a| {
                        let aspan = self.span();
                        for b in &a.binders {
                            self.scope.push(*b);
                        }
                        if let Some(h) = eq {
                            self.scope.push((h, G));
                        }
                        let body = self.term(&a.body);
                        self.scope.truncate(self.scope.len() - a.binders.len() - eq.is_some() as usize);
                        Arm {
                            ctor: Rc::from(a.ctor),
                            binders: a.binders.iter().map(|(b, _)| Rc::from(*b)).collect(),
                            mults: a.raw_mults.clone().unwrap_or_else(|| a.binders.iter().map(|(_, m)| *m).collect()),
                            body,
                            span: aspan,
                        }
                    })
                    .collect();
                Term::Match { scrut, scrut_ty: None, eq_name: eq.map(Rc::from), motive: None, arms, borrow, span }
            }
            N::Loop(vars, body) => {
                let vs: Vec<LoopVar> = vars
                    .iter()
                    .map(|(m, x, init)| {
                        let vspan = self.span();
                        LoopVar { mult: *m, name: Rc::from(*x), ty: hole(), init: self.term(init), span: vspan }
                    })
                    .collect();
                for (m, x, _) in vars {
                    self.scope.push((x, *m));
                }
                let body = self.term(body);
                self.scope.truncate(self.scope.len() - vars.len());
                Term::Loop { vars: vs, ret: hole(), ends: vow_core::Rounds::Unsaid, body, span }
            }
            N::Cont(args) => Term::Continue { args: args.iter().map(|a| self.term(a)).collect(), span },
            N::Brk(x) => Term::Break { value: self.term(x), span },
            N::EqElim(g, base) => Term::EqElim {
                ty: self.term(&g[0]),
                lhs: self.term(&g[1]),
                rhs: self.term(&g[2]),
                motive: self.term(&g[3]),
                proof: self.term(&g[4]),
                base: self.term(base),
                span,
            },
            N::Eq(a, b) => Term::Eq { ty: hole(), lhs: self.term(a), rhs: self.term(b), span },
            N::Refl(a) => Term::Refl { ty: hole(), val: self.term(a), span },
        })
    }

    fn spine(&mut self, head: TermRef, args: &[N]) -> TermRef {
        let mut t = head;
        for a in args {
            let span = self.span();
            let arg = self.term(a);
            t = Rc::new(Term::App { fun: t, arg, span });
        }
        t
    }
}

pub fn hole() -> TermRef {
    Rc::new(Term::Hole { span: Span::NONE })
}

pub fn fn_decl(params: &[(&'static str, Mult)], body: TermRef) -> Decl {
    Decl::Fn(FnDecl {
        assumes: Vec::new(),
        limits: Vec::new(),
        kind: FnKind::Proc,
        name: Rc::from("test"),
        params: params
            .iter()
            .enumerate()
            .map(|(i, (x, m))| Param { mult: *m, name: Rc::from(*x), ty: hole(), span: Span::new(0, i as u32, i as u32 + 1) })
            .collect(),
        ret: hole(),
        body,
        export: false,
        compile: false,
        constant: false,
        member: None,
        decreases: None,
        ends: vow_core::Ends::Unsaid,
        span: Span::NONE,
        lends: None,
    })
}

pub fn proc_(params: &[(&'static str, Mult)], body: N) -> Decl {
    let mut b = Builder { next: 100, scope: params.to_vec() };
    let body = b.term(&body);
    fn_decl(params, body)
}

pub fn check(params: &[(&'static str, Mult)], body: N) -> Vec<Diag> {
    vow_linear::check_decl(&proc_(params, body), &std_sigs())
}

#[track_caller]
pub fn ok(params: &[(&'static str, Mult)], body: N) {
    let d = check(params, body);
    assert!(d.is_empty(), "expected no diagnostics, got {d:#?}");
}

/// Asserts the diagnostics are exactly `expect`, each `(code, variable)`; an empty
/// variable means the message need not name one.
#[track_caller]
pub fn errs(params: &[(&'static str, Mult)], body: N, expect: &[(&str, &str)]) -> Vec<Diag> {
    let d = check(params, body);
    assert_eq!(d.len(), expect.len(), "wrong number of diagnostics: {d:#?}");
    for (diag, (code, var)) in d.iter().zip(expect) {
        assert_eq!(diag.code, *code, "{diag:#?}");
        if !var.is_empty() {
            assert!(diag.message.contains(&format!("`{var}`")), "message does not name `{var}`: {diag:#?}");
        }
    }
    d
}
