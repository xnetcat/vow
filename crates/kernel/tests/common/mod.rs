//! Helpers for building core terms by hand. Terms are written with names and converted
//! to de Bruijn indices: `x("n")` is the innermost local binder named `n`, or the global
//! `n` when no local has that name (LANGUAGE.md section 3.5). `idx(i)` is a raw index.
#![allow(dead_code)]

use std::rc::Rc;
use std::sync::mpsc;
use std::time::Duration;

use vow_core::{
    Arm, AxiomDecl, CtorDecl, DataDecl, Decl, Diag, ExternDecl, FnDecl, FnKind, Link, LoopVar, Motive, Mult, Param, RecDecl, Sort, Span,
    Term, TermRef, TypeConstDecl,
};
use vow_kernel::Env;

#[derive(Clone)]
pub enum N {
    X(String),
    Idx(u32),
    Ty(u32),
    Pi(Mult, String, Box<N>, Box<N>),
    Lam(Mult, String, Box<N>, Box<N>),
    App(Box<N>, Vec<N>),
    Let(Mult, String, Option<Box<N>>, Box<N>, Box<N>),
    Int(i64),
    Eq(Box<N>, Box<N>, Box<N>),
    Refl(Box<N>, Box<N>),
    Elim(Vec<N>),
    Match {
        scrut: Box<N>,
        z: String,
        with: Option<String>,
        returns: Option<Box<N>>,
        arms: Vec<(String, Vec<String>, N)>,
    },
    Hole,
    Own,
    Str(Vec<u8>),
    Auto,
    /// `loop (vars) -> ret { body }`, each variable `(mult, name, type, init)`.
    Loop(Vec<(Mult, String, N, N)>, Box<N>, Box<N>),
    Continue(Vec<N>),
    Break(Box<N>),
}

fn b(n: N) -> Box<N> {
    Box::new(n)
}

pub fn x(s: &str) -> N {
    N::X(s.into())
}
pub fn idx(i: u32) -> N {
    N::Idx(i)
}
pub fn ty(l: u32) -> N {
    N::Ty(l)
}
pub fn typ() -> N {
    N::Ty(0)
}
pub fn pi(n: &str, a: N, body: N) -> N {
    N::Pi(Mult::Many, n.into(), b(a), b(body))
}
pub fn gpi(n: &str, a: N, body: N) -> N {
    N::Pi(Mult::Ghost, n.into(), b(a), b(body))
}
pub fn arr(a: N, body: N) -> N {
    pi("_", a, body)
}
pub fn lam(n: &str, a: N, body: N) -> N {
    N::Lam(Mult::Many, n.into(), b(a), b(body))
}
pub fn glam(n: &str, a: N, body: N) -> N {
    N::Lam(Mult::Ghost, n.into(), b(a), b(body))
}
pub fn ap(f: N, args: Vec<N>) -> N {
    N::App(b(f), args)
}
pub fn let_(n: &str, v: N, body: N) -> N {
    N::Let(Mult::Many, n.into(), None, b(v), b(body))
}
pub fn let_t(n: &str, t: N, v: N, body: N) -> N {
    N::Let(Mult::Many, n.into(), Some(b(t)), b(v), b(body))
}
pub fn glet(n: &str, v: N, body: N) -> N {
    N::Let(Mult::Ghost, n.into(), None, b(v), b(body))
}
pub fn glet_t(n: &str, t: N, v: N, body: N) -> N {
    N::Let(Mult::Ghost, n.into(), Some(b(t)), b(v), b(body))
}
pub fn int(i: i64) -> N {
    N::Int(i)
}
pub fn eq(a: N, l: N, r: N) -> N {
    N::Eq(b(a), b(l), b(r))
}
pub fn refl(a: N, v: N) -> N {
    N::Refl(b(a), b(v))
}
pub fn elim(a: N, l: N, r: N, p: N, h: N, d: N) -> N {
    N::Elim(vec![a, l, r, p, h, d])
}
pub fn hole() -> N {
    N::Hole
}
pub fn own() -> N {
    N::Own
}
pub fn str_(s: &str) -> N {
    N::Str(s.as_bytes().to_vec())
}
pub fn auto() -> N {
    N::Auto
}
/// A loop variable `name: ty = init`.
pub fn lv(name: &str, ty: N, init: N) -> (Mult, String, N, N) {
    (Mult::Many, name.into(), ty, init)
}
/// A ghost loop variable.
pub fn glv(name: &str, ty: N, init: N) -> (Mult, String, N, N) {
    (Mult::Ghost, name.into(), ty, init)
}
pub fn loop_(vars: Vec<(Mult, String, N, N)>, ret: N, body: N) -> N {
    N::Loop(vars, b(ret), b(body))
}
pub fn cont(args: Vec<N>) -> N {
    N::Continue(args)
}
pub fn brk(v: N) -> N {
    N::Break(b(v))
}
/// `let` with an explicit multiplicity.
pub fn let_m(m: Mult, n: &str, v: N, body: N) -> N {
    N::Let(m, n.into(), None, b(v), b(body))
}
pub fn lam_m(m: Mult, n: &str, a: N, body: N) -> N {
    N::Lam(m, n.into(), b(a), b(body))
}
pub fn pi_m(m: Mult, n: &str, a: N, body: N) -> N {
    N::Pi(m, n.into(), b(a), b(body))
}
pub fn arm(c: &str, xs: &[&str], body: N) -> (String, Vec<String>, N) {
    (c.into(), xs.iter().map(|s| s.to_string()).collect(), body)
}
pub fn mat(s: N, arms: Vec<(String, Vec<String>, N)>) -> N {
    N::Match { scrut: b(s), z: "_".into(), with: None, returns: None, arms }
}
pub fn bin(op: &str, a: N, c: N) -> N {
    ap(x(op), vec![a, c])
}

impl N {
    /// `returns T` with `as z`.
    pub fn ret(self, z: &str, t: N) -> N {
        match self {
            N::Match { scrut, with, arms, .. } => N::Match { scrut, z: z.into(), with, returns: Some(b(t)), arms },
            n => n,
        }
    }
    /// `with h`.
    pub fn with(self, h: &str) -> N {
        match self {
            N::Match { scrut, z, returns, arms, .. } => N::Match { scrut, z, with: Some(h.into()), returns, arms },
            n => n,
        }
    }

    pub fn core(&self, scope: &mut Vec<String>) -> TermRef {
        let sp = Span::NONE;
        let t = match self {
            N::X(name) => match scope.iter().rposition(|s| s == name && s != "_") {
                Some(p) => Term::Var { idx: (scope.len() - 1 - p) as u32, span: sp },
                None => Term::Global { name: name.as_str().into(), span: sp },
            },
            N::Idx(i) => Term::Var { idx: *i, span: sp },
            N::Ty(l) => Term::Type { level: *l, span: sp },
            N::Pi(m, n, a, body) => {
                let dom = a.core(scope);
                scope.push(n.clone());
                let cod = body.core(scope);
                scope.pop();
                Term::Pi { mult: *m, name: n.as_str().into(), dom, cod, span: sp }
            }
            N::Lam(m, n, a, body) => {
                let dom = a.core(scope);
                scope.push(n.clone());
                let body = body.core(scope);
                scope.pop();
                Term::Lam { mult: *m, name: n.as_str().into(), dom, body, span: sp }
            }
            N::App(f, args) => {
                let mut t = f.core(scope);
                for a in args {
                    t = Rc::new(Term::App { fun: t, arg: a.core(scope), span: sp });
                }
                return t;
            }
            N::Let(m, n, t, v, body) => {
                let ty = t.as_ref().map(|t| t.core(scope));
                let val = v.core(scope);
                scope.push(n.clone());
                let body = body.core(scope);
                scope.pop();
                Term::Let { mult: *m, name: n.as_str().into(), ty, val, body, span: sp, run: Default::default() }
            }
            N::Int(i) => Term::Int { value: *i, span: sp },
            N::Eq(a, l, r) => Term::Eq { ty: a.core(scope), lhs: l.core(scope), rhs: r.core(scope), span: sp },
            N::Refl(a, v) => Term::Refl { ty: a.core(scope), val: v.core(scope), span: sp },
            N::Elim(p) => Term::EqElim {
                ty: p[0].core(scope),
                lhs: p[1].core(scope),
                rhs: p[2].core(scope),
                motive: p[3].core(scope),
                proof: p[4].core(scope),
                base: p[5].core(scope),
                span: sp,
            },
            N::Match { scrut, z, with, returns, arms } => {
                let s = scrut.core(scope);
                let motive = returns.as_ref().map(|t| {
                    scope.push(z.clone());
                    let body = t.core(scope);
                    scope.pop();
                    Motive { name: z.as_str().into(), body }
                });
                let arms = arms
                    .iter()
                    .map(|(c, xs, body)| {
                        let n = scope.len();
                        scope.extend(xs.iter().cloned());
                        scope.extend(with.iter().cloned());
                        let body = body.core(scope);
                        scope.truncate(n);
                        Arm {
                            ctor: c.as_str().into(),
                            binders: xs.iter().map(|s| s.as_str().into()).collect(),
                            mults: Vec::new(),
                            body,
                            span: sp,
                        }
                    })
                    .collect();
                Term::Match {
                    scrut: s,
                    scrut_ty: None,
                    eq_name: with.as_ref().map(|h| h.as_str().into()),
                    motive,
                    arms,
                    borrow: false,
                    span: sp,
                }
            }
            N::Hole => Term::Hole { span: sp },
            N::Own => Term::Own { span: sp },
            N::Str(bytes) => Term::Str { bytes: bytes.as_slice().into(), span: sp },
            N::Auto => Term::Auto { span: sp },
            N::Loop(vars, ret, body) => {
                let n = scope.len();
                let mut out = Vec::new();
                for (m, name, t, init) in vars {
                    let ty = t.core(scope);
                    // Initial values are in the scope outside the loop.
                    let inner = scope.split_off(n);
                    let init = init.core(scope);
                    scope.extend(inner);
                    scope.push(name.clone());
                    out.push(LoopVar { mult: *m, name: name.as_str().into(), ty, init, span: sp });
                }
                let inner = scope.split_off(n);
                let ret = ret.core(scope);
                scope.extend(inner);
                let body = body.core(scope);
                scope.truncate(n);
                Term::Loop { vars: out, ret, ends: vow_core::Rounds::Unsaid, body, span: sp }
            }
            N::Continue(args) => Term::Continue { args: args.iter().map(|a| a.core(scope)).collect(), span: sp },
            N::Break(v) => Term::Break { value: v.core(scope), span: sp },
        };
        Rc::new(t)
    }

    pub fn closed(&self) -> TermRef {
        self.core(&mut Vec::new())
    }
}

pub type P = (Mult, &'static str, N);

pub fn p(n: &'static str, t: N) -> P {
    (Mult::Many, n, t)
}
pub fn gp(n: &'static str, t: N) -> P {
    (Mult::Ghost, n, t)
}
pub fn rp(n: &'static str, t: N) -> P {
    (Mult::Ref, n, t)
}

fn params(ps: &[P], scope: &mut Vec<String>) -> Vec<Param> {
    ps.iter()
        .map(|(m, n, t)| {
            let ty = t.core(scope);
            scope.push(n.to_string());
            Param { mult: *m, name: (*n).into(), ty, span: Span::NONE }
        })
        .collect()
}

pub fn data(name: &str, ps: Vec<P>, level: u32, ctors: Vec<(&str, Vec<P>)>) -> Decl {
    data_s(name, ps, Sort::Type(level), ctors)
}

/// A data type of sort Own.
pub fn data_own(name: &str, ps: Vec<P>, ctors: Vec<(&str, Vec<P>)>) -> Decl {
    data_s(name, ps, Sort::Own, ctors)
}

pub fn data_s(name: &str, ps: Vec<P>, sort: Sort, ctors: Vec<(&str, Vec<P>)>) -> Decl {
    let mut scope = Vec::new();
    let params = params(&ps, &mut scope);
    let ctors = ctors
        .into_iter()
        .map(|(c, fs)| {
            let mut sc = scope.clone();
            CtorDecl { name: c.into(), fields: self::params(&fs, &mut sc), span: Span::NONE }
        })
        .collect();
    Decl::Data(DataDecl { name: name.into(), params, sort, ctors, ends: Vec::new(), span: Span::NONE })
}

fn fn_decl(kind: FnKind, name: &str, ps: Vec<P>, ret: N, body: N) -> Decl {
    let mut scope = Vec::new();
    let params = params(&ps, &mut scope);
    let ret = ret.core(&mut scope);
    let body = body.core(&mut scope);
    Decl::Fn(FnDecl {
        assumes: Vec::new(),
        limits: Vec::new(),
        kind,
        name: name.into(),
        params,
        ret,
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

/// A `fn` with a `decreases` measure.
pub fn func_dec(name: &str, ps: Vec<P>, ret: N, measure: N, body: N) -> Decl {
    let mut scope = Vec::new();
    let params = params(&ps, &mut scope);
    let ret = ret.core(&mut scope);
    let measure = measure.core(&mut scope);
    let body = body.core(&mut scope);
    Decl::Fn(FnDecl {
        assumes: Vec::new(),
        limits: Vec::new(),
        kind: FnKind::Total,
        name: name.into(),
        params,
        ret,
        body,
        export: false,
        compile: false,
        constant: false,
        member: None,
        decreases: Some(measure),
        ends: vow_core::Ends::Unsaid,
        span: Span::NONE,
        lends: None,
    })
}

/// A body-less function: `builtin fn`/`builtin proc` with `Link::Builtin`, or an extern.
pub fn ext(kind: FnKind, name: &str, ps: Vec<P>, ret: N, link: Link) -> Decl {
    let mut scope = Vec::new();
    let params = params(&ps, &mut scope);
    let ret = ret.core(&mut scope);
    Decl::Extern(ExternDecl { kind, name: name.into(), params, ret, link, span: Span::NONE, lends: None })
}

pub fn builtin_fn(name: &str, ps: Vec<P>, ret: N) -> Decl {
    ext(FnKind::Total, name, ps, ret, Link::Builtin)
}
pub fn builtin_proc(name: &str, ps: Vec<P>, ret: N) -> Decl {
    ext(FnKind::Proc, name, ps, ret, Link::Builtin)
}
pub fn extern_proc(name: &str, ps: Vec<P>, ret: N) -> Decl {
    ext(FnKind::Proc, name, ps, ret, Link::Import { module: "env".into(), name: name.into() })
}

/// `builtin type name(params) : sort;`.
pub fn type_const(name: &str, ps: Vec<P>, sort: Sort) -> Decl {
    let mut scope = Vec::new();
    let params = params(&ps, &mut scope);
    Decl::TypeConst(TypeConstDecl { name: name.into(), params, sort, span: Span::NONE })
}

/// An environment with the prelude and the string and array builtins of
/// `std/builtins.vow` (without its axioms).
pub fn linear_prelude() -> Env {
    let mut env = prelude();
    for d in std_builtins() {
        ok(&mut env, d);
    }
    env
}

/// `0 <= a` and `a < b` as Bool facts.
pub fn le_t(a: N, c: N) -> N {
    eq(x("Bool"), bin("i64.le", a, c), x("Bool.true"))
}
pub fn lt_t(a: N, c: N) -> N {
    eq(x("Bool"), bin("i64.lt", a, c), x("Bool.true"))
}

pub fn std_builtins() -> Vec<Decl> {
    let arr = |t: &str, n: &str| ap(x("Array"), vec![x(t), x(n)]);
    vec![
        type_const("Array", vec![p("T", typ()), p("n", x("i64"))], Sort::Own),
        builtin_fn(
            "Array.new",
            vec![gp("T", typ()), p("n", x("i64")), p("fill", x("T")), gp("nonneg", le_t(int(0), x("n")))],
            arr("T", "n"),
        ),
        builtin_fn("Array.len", vec![gp("T", typ()), gp("n", x("i64")), rp("a", arr("T", "n"))], x("i64")),
        builtin_fn(
            "Array.get",
            vec![
                gp("T", typ()),
                gp("n", x("i64")),
                rp("a", arr("T", "n")),
                p("i", x("i64")),
                gp("lo", le_t(int(0), x("i"))),
                gp("hi", lt_t(x("i"), x("n"))),
            ],
            x("T"),
        ),
        builtin_fn(
            "Array.set",
            vec![
                gp("T", typ()),
                gp("n", x("i64")),
                p("a", arr("T", "n")),
                p("i", x("i64")),
                p("v", x("T")),
                gp("lo", le_t(int(0), x("i"))),
                gp("hi", lt_t(x("i"), x("n"))),
            ],
            arr("T", "n"),
        ),
        builtin_fn("Array.drop", vec![gp("T", typ()), gp("n", x("i64")), p("a", arr("T", "n"))], x("Unit")),
        type_const("Str", vec![], Sort::Own),
        builtin_fn("Str.len", vec![rp("s", x("Str"))], x("i64")),
        builtin_fn("Str.concat", vec![p("a", x("Str")), rp("b", x("Str"))], x("Str")),
        builtin_fn("Str.clone", vec![rp("s", x("Str"))], x("Str")),
        builtin_fn("Str.drop", vec![p("s", x("Str"))], x("Unit")),
        builtin_proc("io.print_str", vec![rp("s", x("Str"))], x("Unit")),
    ]
}

pub fn func(name: &str, ps: Vec<P>, ret: N, body: N) -> Decl {
    fn_decl(FnKind::Total, name, ps, ret, body)
}
pub fn proc_(name: &str, ps: Vec<P>, ret: N, body: N) -> Decl {
    fn_decl(FnKind::Proc, name, ps, ret, body)
}
/// A group `rec { .. }` of functions, which need not be procs.
pub fn rec_(members: Vec<Decl>) -> Decl {
    let mut fns = members.into_iter().map(|d| match d {
        Decl::Fn(f) => f,
        other => panic!("not a function: {other:?}"),
    });
    let first = fns.next().expect("a member");
    Decl::Rec(RecDecl { first, rest: fns.collect(), span: Span::NONE })
}
pub fn axiom(name: &str, t: N) -> Decl {
    Decl::Axiom(AxiomDecl { name: name.into(), ty: t.closed(), span: Span::NONE })
}

/// Checks a declaration that must succeed.
pub fn ok(env: &mut Env, d: Decl) -> Decl {
    match env.check_decl(&d) {
        Ok(e) => e,
        Err(ds) => panic!("`{}` should check, got {:#?}", d.name(), ds),
    }
}

/// Checks a declaration that must fail, and returns its diagnostics.
pub fn errs(env: &mut Env, d: Decl) -> Vec<Diag> {
    match env.check_decl(&d) {
        Ok(_) => panic!("`{}` should be rejected", d.name()),
        Err(ds) => ds,
    }
}

/// Checks a declaration that must fail with `code` among its diagnostics.
pub fn rejects(env: &mut Env, d: Decl, code: &str) -> Vec<Diag> {
    let name = d.name().clone();
    let ds = errs(env, d);
    assert!(ds.iter().any(|d| d.code == code), "`{name}` should fail with {code}, got {ds:#?}");
    ds
}

pub fn nat() -> Decl {
    data("Nat", vec![], 0, vec![("zero", vec![]), ("succ", vec![p("n", x("Nat"))])])
}

pub fn zero() -> N {
    x("Nat.zero")
}
pub fn succ(n: N) -> N {
    ap(x("Nat.succ"), vec![n])
}
pub fn num(k: u32) -> N {
    (0..k).fold(zero(), |t, _| succ(t))
}

/// `add(n, m)` recursive on `n`.
pub fn add() -> Decl {
    func(
        "add",
        vec![p("n", x("Nat")), p("m", x("Nat"))],
        x("Nat"),
        mat(x("n"), vec![arm("zero", &[], x("m")), arm("succ", &["k"], succ(ap(x("add"), vec![x("k"), x("m")])))]),
    )
}

pub fn empty() -> Decl {
    data("Empty", vec![], 0, vec![])
}

/// `cong(A, B, f, a, b, h) : Eq(B, f(a), f(b))`.
pub fn cong() -> Decl {
    func(
        "cong",
        vec![p("A", typ()), p("B", typ()), p("f", arr(x("A"), x("B"))), p("a", x("A")), p("b", x("A")), p("h", eq(x("A"), x("a"), x("b")))],
        eq(x("B"), ap(x("f"), vec![x("a")]), ap(x("f"), vec![x("b")])),
        elim(
            x("A"),
            x("a"),
            x("b"),
            lam("y", x("A"), lam("e", eq(x("A"), x("a"), x("y")), eq(x("B"), ap(x("f"), vec![x("a")]), ap(x("f"), vec![x("y")])))),
            x("h"),
            refl(x("B"), ap(x("f"), vec![x("a")])),
        ),
    )
}

/// An environment with `Nat`, `add`, `Empty` and `cong`.
pub fn prelude() -> Env {
    let mut env = Env::new();
    ok(&mut env, nat());
    ok(&mut env, add());
    ok(&mut env, empty());
    ok(&mut env, cong());
    env
}

pub fn codes(ds: &[Diag]) -> Vec<&'static str> {
    ds.iter().map(|d| d.code).collect()
}

/// Runs `f` on a fresh thread with the default 2 MiB stack; fails if it takes longer than
/// `secs` (a hang), or if the thread dies (a panic or a stack overflow abort).
pub fn watchdog<T: Send + 'static>(secs: u64, f: impl FnOnce() -> T + Send + 'static) -> T {
    let (tx, rx) = mpsc::channel();
    std::thread::Builder::new()
        // A test drops here the terms that it made, thousands deep. The calls need more room on Windows.
        .stack_size(if cfg!(windows) { 4 << 20 } else { 2 << 20 })
        .spawn(move || {
            let _ = tx.send(f());
        })
        .expect("spawn watchdog thread");
    match rx.recv_timeout(Duration::from_secs(secs)) {
        Ok(v) => v,
        Err(e) => panic!("watchdog: no result after {secs}s ({e:?}): hang, stack overflow or panic"),
    }
}
