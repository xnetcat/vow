#![allow(dead_code, unused, clippy::all)]
//! Rule 9 of docs/LANGUAGE.md 7.2 against what programs do. Random generic programs are made in which functions that borrow a text are
//! handed on, back and around behind types that the code between does not know, with everything else about them right. Each is run here,
//! with a mark on every text that was freed. One that reads or frees such a text must be refused by both checkers, each on its own.
//!
//! `VOW_HIDDEN=100000 VOW_SEED=7 cargo test --release -p vow-recheck --test hidden -- --nocapture` makes more, and others.

mod common;

use std::collections::HashMap;
use std::rc::Rc;

use common::{read, repo, with_functions};
use vow_core::{Assumed, Decl, Does, Limit, Mult, Name, NoFunction, Not, Nth, Term, TermRef, With};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

// ----- running ----------------------------------------------------------------------------

#[derive(Clone)]
enum Value {
    /// What is not there at run time.
    Ghost,
    Int(i64),
    /// A text, by its number.
    Text(usize),
    Data(Name, Vec<Value>),
    /// With what it holds. Shared: a function that holds others twice would double with each step.
    Lambda(Mult, TermRef, Rc<[Value]>),
    /// A global function with its first arguments.
    Named(Name, Vec<Value>),
    /// The next round of a loop, and its end.
    Again(Vec<Value>),
    Done(Rc<Value>),
}

/// What went wrong.
#[derive(Debug, PartialEq)]
enum Stop {
    /// A text was used after it was freed.
    Freed,
    TooLong,
}

struct Run<'a> {
    decls: &'a HashMap<Name, Decl>,
    /// For each text whether it is still there.
    texts: Vec<bool>,
    /// What was kept: a function, with what it is called with in the end.
    kept: Vec<(Value, Kept)>,
    steps: u32,
}

enum Kept {
    Number,
    /// A function that borrows a text, which is there for this call.
    Lent,
    Value(Value),
}

fn truth(b: bool) -> Value {
    Value::Data(if b { "true" } else { "false" }.into(), Vec::new())
}

impl Run<'_> {
    /// Runs the program, and then what it kept: whether a text was used that was gone.
    fn frees_too_early(mut self) -> bool {
        let mut said = self.named(&"run".into(), Vec::new()).err();
        while let (None, Some((f, with))) = (&said, self.kept.pop()) {
            let with = match with {
                Kept::Number => Value::Int(1),
                Kept::Lent => {
                    self.texts.push(true);
                    Value::Named("view".into(), vec![Value::Text(self.texts.len() - 1)])
                }
                Kept::Value(v) => v,
            };
            let text = self.texts.len();
            said = self.apply(f, with).err();
            // One that was lent is gone after the call.
            if text > 0 {
                self.texts[text - 1] = false;
            }
        }
        said == Some(Stop::Freed)
    }

    fn text(&self, v: &Value) -> Result<usize, Stop> {
        let Value::Text(i) = v else { panic!("no text") };
        if self.texts[*i] {
            Ok(*i)
        } else {
            Err(Stop::Freed)
        }
    }

    fn eval(&mut self, env: &[Value], t: &TermRef) -> Result<Value, Stop> {
        self.steps += 1;
        if self.steps > 20_000 {
            return Err(Stop::TooLong);
        }
        Ok(match &**t {
            Term::Var { idx, .. } => env[env.len() - 1 - *idx as usize].clone(),
            Term::Int { value, .. } => Value::Int(*value),
            Term::Lam { mult, body, .. } => Value::Lambda(*mult, body.clone(), env.into()),
            Term::Global { name, .. } => self.named(name, Vec::new())?,
            Term::App { fun, arg, .. } => {
                let f = self.eval(env, fun)?;
                let ghost = match &f {
                    Value::Lambda(m, ..) => *m == Mult::Ghost,
                    Value::Named(name, args) => self.mults(name)[args.len()] == Mult::Ghost,
                    _ => true,
                };
                let a = if ghost { Value::Ghost } else { self.eval(env, arg)? };
                self.apply(f, a)?
            }
            Term::Let { mult, val, body, .. } => {
                let v = if *mult == Mult::Ghost { Value::Ghost } else { self.eval(env, val)? };
                self.eval(&[env, &[v]].concat(), body)?
            }
            Term::EqElim { base, .. } => self.eval(env, base)?,
            Term::Match { scrut, arms, eq_name, .. } => {
                let Value::Data(ctor, fields) = self.eval(env, scrut)? else { panic!("a match on no data") };
                let arm = arms.iter().find(|a| a.ctor == ctor).expect("an arm");
                let more = vec![Value::Ghost; usize::from(eq_name.is_some())];
                self.eval(&[env, &fields, &more].concat(), &arm.body)?
            }
            Term::Loop { vars, body, .. } => {
                let mut now = Vec::new();
                for v in vars {
                    let x = if v.mult == Mult::Ghost { Value::Ghost } else { self.eval(env, &v.init)? };
                    now.push(x);
                }
                loop {
                    match self.eval(&[env, &now].concat(), body)? {
                        Value::Again(next) => now = next,
                        Value::Done(v) => break (*v).clone(),
                        _ => panic!("a round without an end"),
                    }
                }
            }
            Term::Continue { args, .. } => Value::Again(args.iter().map(|a| self.eval(env, a)).collect::<Result<_, _>>()?),
            Term::Break { value, .. } => Value::Done(Rc::new(self.eval(env, value)?)),
            _ => Value::Ghost,
        })
    }

    fn apply(&mut self, f: Value, a: Value) -> Result<Value, Stop> {
        match f {
            Value::Lambda(_, body, env) => {
                let mut env = env.to_vec();
                env.push(a);
                self.eval(&env, &body)
            }
            Value::Named(name, mut args) => {
                args.push(a);
                self.named(&name, args)
            }
            _ => Ok(Value::Ghost),
        }
    }

    /// How the global `name` takes its arguments; of a constructor also those for the parameters of its type.
    fn mults(&self, name: &str) -> Vec<Mult> {
        let of = |ps: &[vow_core::Param]| ps.iter().map(|p| p.mult).collect::<Vec<_>>();
        match self.decls.get(name) {
            Some(Decl::Fn(f)) => of(&f.params),
            Some(Decl::Extern(e)) => of(&e.params),
            Some(Decl::Data(d)) if *d.name != *name => {
                let c = d.ctors.iter().find(|c| name.ends_with(&format!(".{}", c.name))).expect("a constructor");
                [vec![Mult::Ghost; d.params.len()], of(&c.fields)].concat()
            }
            Some(_) => Vec::new(),
            // The sums have no declaration.
            None => vec![Mult::Many, Mult::Many],
        }
    }

    fn named(&mut self, name: &Name, args: Vec<Value>) -> Result<Value, Stop> {
        if matches!(self.decls.get(name), Some(Decl::Data(d)) if d.name == *name) || **name == *"i64" {
            return Ok(Value::Ghost);
        }
        if args.len() < self.mults(name).len() {
            return Ok(Value::Named(name.clone(), args));
        }
        let int = |v: &Value| if let Value::Int(n) = v { *n } else { panic!("no number") };
        Ok(match (&**name, self.decls.get(name)) {
            ("Str.from_i64", _) => {
                self.texts.push(true);
                Value::Text(self.texts.len() - 1)
            }
            ("Str.len", _) => {
                self.text(&args[0])?;
                Value::Int(1)
            }
            ("Str.drop", _) => {
                let i = self.text(&args[0])?;
                self.texts[i] = false;
                Value::Data("unit".into(), Vec::new())
            }
            ("i64.add", _) => Value::Int(int(&args[0]).wrapping_add(int(&args[1]))),
            ("i64.sub", _) => Value::Int(int(&args[0]).wrapping_sub(int(&args[1]))),
            ("i64.le", _) => truth(int(&args[0]) <= int(&args[1])),
            ("stow", _) => {
                self.kept.push((args[0].clone(), Kept::Number));
                Value::Int(1)
            }
            ("stow2", _) => {
                self.kept.push((args[0].clone(), Kept::Lent));
                Value::Int(1)
            }
            ("later", _) => {
                // In a chain all that is stored is a number or a function of one.
                if number("VOW_CHAIN", 0) == 1 && !matches!(args[1], Value::Int(_)) { self.kept.push((args[1].clone(), Kept::Number)); }
                self.kept.push((args[2].clone(), Kept::Value(args[1].clone())));
                Value::Int(1)
            }
            ("i64.eq", _) => truth(int(&args[0]) == int(&args[1])),
            (_, Some(Decl::Fn(f))) => self.eval(&args, &f.body.clone())?,
            (_, Some(Decl::Data(d))) => Value::Data(name.rsplit('.').next().expect("a name").into(), args[d.params.len()..].to_vec()),
            _ => panic!("{name} cannot be run"),
        })
    }
}

// ----- making -----------------------------------------------------------------------------

/// A type of the programs.
#[derive(Clone, PartialEq, Debug)]
enum Ty {
    /// `i64`, a type variable or a data type.
    Name(String),
    /// A text that is owned or, as a parameter, lent. Only a parameter has such a type.
    Text(bool),
    Fun(Rc<Ty>, Rc<Ty>),
    All(String, Rc<Ty>),
    Two(Rc<Ty>, Rc<Ty>),
    /// The first if this is true, the other one if not. The name begins with `C`.
    Pick(String, Rc<Ty>, Rc<Ty>),
}

fn name(s: &str) -> Ty {
    Ty::Name(s.into())
}

fn fun(a: Ty, b: Ty) -> Ty {
    Ty::Fun(Rc::new(a), Rc::new(b))
}

/// The function type: a number for a number.
fn f() -> Ty {
    fun(name("i64"), name("i64"))
}

impl Ty {
    /// Whether it is one of `Type`, which can be given for a type variable.
    fn small(&self) -> bool {
        match self {
            Ty::All(..) => false,
            Ty::Fun(a, b) | Ty::Two(a, b) | Ty::Pick(_, a, b) => a.small() && b.small(),
            _ => true,
        }
    }

    /// Whether it, or a function in it, gives a `v`.
    fn gives(&self, v: &str) -> bool {
        match self {
            Ty::Fun(a, b) => a.gives(v) || b.gives(v) || **b == name(v),
            Ty::All(_, b) => b.gives(v),
            Ty::Two(a, b) => a.gives(v) || b.gives(v),
            _ => false,
        }
    }

    fn params(&self) -> usize {
        match self {
            Ty::Fun(_, b) | Ty::All(_, b) => 1 + b.params(),
            _ => 0,
        }
    }

    fn put(&self, v: &str, x: &Ty) -> Ty {
        match self {
            Ty::Name(n) if n == v => x.clone(),
            Ty::Name(_) | Ty::Text(_) => self.clone(),
            Ty::Fun(a, b) => fun(a.put(v, x), b.put(v, x)),
            Ty::Two(a, b) => Ty::Two(Rc::new(a.put(v, x)), Rc::new(b.put(v, x))),
            Ty::Pick(c, a, b) => match (c == v, x) {
                (true, Ty::Name(n)) if n == "true" => a.put(v, x),
                (true, Ty::Name(n)) if n == "false" => b.put(v, x),
                (true, Ty::Name(n)) => Ty::Pick(n.clone(), Rc::new(a.put(v, x)), Rc::new(b.put(v, x))),
                _ => Ty::Pick(c.clone(), Rc::new(a.put(v, x)), Rc::new(b.put(v, x))),
            },
            Ty::All(w, _) if w == v => self.clone(),
            Ty::All(w, b) => Ty::All(w.clone(), Rc::new(b.put(v, x))),
        }
    }

    fn show(&self) -> String {
        match self {
            Ty::Name(n) => n.clone(),
            Ty::Text(_) => "Str".into(),
            Ty::Two(a, b) => format!("Two({}, {})", a.show(), b.show()),
            Ty::Pick(c, a, b) => format!("Ch({c}, {}, {})", a.show(), b.show()),
            Ty::Fun(..) | Ty::All(..) => {
                let (mut params, mut rest, mut i) = (Vec::new(), self, 0);
                loop {
                    match rest {
                        Ty::Fun(a, b) => {
                            let lent = if matches!(**a, Ty::Text(false)) { "ref " } else { "" };
                            params.push(format!("{lent}a{i}: {}", a.show()));
                            rest = b;
                        }
                        Ty::All(v, b) => {
                            params.push(format!("ghost {v}: {}", if v.starts_with('C') { "Bool" } else { "Type" }));
                            rest = b;
                        }
                        _ => return format!("(§({}) -> {})", params.join(", "), rest.show()),
                    }
                    i += 1;
                }
            }
        }
    }
}

struct Maker {
    seed: u64,
    names: u32,
    /// How many parts the program may still get.
    parts: i32,
    /// Whether there are things that keep a function, functions of the program's own, and loops.
    keeps: bool,
    /// How much deeper the types of the functions are than those of two arrows. Then there are choices between functions, too, and types that are
    /// computed.
    deeper: usize,
    /// Whether all functions are procs; only these have loops.
    procs: bool,
    /// Whether the program is about functions that get one that borrows and one that keeps, and about what does something in any case and also
    /// under a condition.
    joins: bool,
    /// Whether few functions borrow and few keep.
    mild: bool,
}

/// `(a, b, ..) -> i64`.
fn body(ps: &[Ty]) -> Ty {
    ps.iter().rev().fold(name("i64"), |t, p| fun(p.clone(), t))
}

/// What can be used at a place.
#[derive(Clone, Default)]
struct Scope {
    vars: Vec<(String, Ty)>,
    types: Vec<Ty>,
    /// The texts that can be lent.
    texts: Vec<String>,
}

impl Scope {
    fn and(&self, x: &str, ty: Ty) -> Scope {
        let mut s = self.clone();
        s.vars.push((x.into(), ty));
        s
    }
}

impl Maker {
    fn below(&mut self, n: usize) -> usize {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        (self.seed >> 11) as usize % n.max(1)
    }

    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }

    fn fresh(&mut self, p: &str) -> String {
        self.names += 1;
        format!("{p}{}", self.names)
    }

    fn plain(&mut self, depth: usize, types: &[Ty]) -> Ty {
        if depth == 0 || self.below(20) < 11 {
            return match self.below(types.len() + 2) {
                0 => f(),
                1 => name("i64"),
                i if matches!(&types[i - 2], Ty::Name(n) if n.starts_with('C')) => name("i64"),
                i => types[i - 2].clone(),
            };
        }
        let (a, b) = (self.plain(depth - 1, types), self.plain(depth - 1, types));
        if self.one_in(3) {
            Ty::Two(Rc::new(a), Rc::new(b))
        } else {
            fun(a, b)
        }
    }

    /// The type of something that the generic code is given.
    fn service(&mut self, depth: usize, types: &[Ty]) -> Ty {
        if depth == 0 || self.one_in(6) {
            return self.plain(1, types);
        }
        let mut types = types.to_vec();
        let vars: Vec<String> = (0..[0, 0, 1, 1, 2][self.below(5)]).map(|_| self.fresh("R")).collect();
        types.extend(vars.iter().map(|v| name(v)));
        let params: Vec<Ty> = (0..=self.below(3))
            .map(|_| match self.below(20) {
                0..=8 => self.service(depth - 1, &types),
                9 => Ty::Text(true),
                10 | 11 => Ty::Text(false),
                _ => self.plain(1, &types),
            })
            .collect();
        let end = self.plain(1, &types);
        let t = params.into_iter().rev().fold(end, |t, p| fun(p, t));
        vars.iter().rev().fold(t, |t, v| Ty::All(v.clone(), Rc::new(t)))
    }

    /// A term of the type `goal`; `passed`, if it is an argument, where a function may borrow.
    fn term(&mut self, s: &Scope, goal: &Ty, depth: usize, passed: bool) -> Option<String> {
        self.parts -= 1;
        if self.parts < 0 {
            return None;
        }
        if passed && *goal == f() && !s.texts.is_empty() && (if self.mild { self.one_in(3) } else { !self.one_in(4) }) {
            let text = &s.texts[self.below(s.texts.len())];
            return Some(format!("fn(n: i64) => Str.len({text}) + n"));
        }
        if passed && self.mild && self.one_in(3) {
            if let (Ty::Fun(a, b), true) = (goal, *goal != f()) { if **b == name("i64") { let x = self.fresh("x"); return Some(format!("fn({x}: {}) => 1", a.show())); } }
        }
        // The last ones are the more interesting.
        // The name of a proc stands only for an argument.
        let may = |x: &str| passed || !self.procs || x.starts_with(['x', 'r', 'v', 'l', 'k']) && !matches!(x, "lent" | "later" | "view");
        let ready: Vec<&String> = s.vars.iter().filter(|(x, ty)| ty == goal && may(x)).map(|(x, _)| x).collect();
        if !ready.is_empty() && !self.one_in(3) {
            let back = self.below(ready.len()).min(self.below(ready.len()));
            return Some(ready[ready.len() - 1 - back].clone());
        }
        if self.deeper > 0 && depth > 0 && self.one_in(12) {
            let (a, b) = (self.term(s, goal, depth - 1, false)?, self.term(s, goal, depth - 1, false)?);
            return Some(format!("(if 1 <= {} {{ {a} }} else {{ {b} }})", self.below(3)));
        }
        if self.procs && depth > 0 && goal.small() && self.one_in(6) {
            if let Some(t) = self.rounds(s, goal, depth) {
                return Some(t);
            }
        }
        if depth > 0 && !matches!(goal, Ty::All(..)) && self.one_in(4) {
            if let Some(t) = self.block(s, goal, depth) {
                return Some(t);
            }
        }
        if depth > 0 && self.below(4) > 0 {
            for _ in 0..3 {
                let Some((x, ty)) = s.vars.get(self.below(s.vars.len())).cloned() else { break };
                if let Some(t) = self.call(s, &x, &ty, goal, depth - 1) {
                    return Some(t);
                }
            }
        }
        self.made(s, goal, depth)
    }

    /// What a function does with its parameter `x`, some things in any case and some if others do, in any order.
    fn twice(&mut self, s: &Scope, x: &str, ty: &Ty) -> Option<String> {
        let k = body(&[f()]);
        let mut all: Vec<String> = Vec::new();
        for _ in 0..2 + self.below(2) {
            let users: Vec<String> = s.vars.iter().filter(|(_, t)| *t == body(std::slice::from_ref(ty))).map(|v| v.0.clone()).collect();
            let own = if *ty == f() && self.one_in(3) { format!("fn(n: i64) => {x}(n)") } else { x.to_string() };
            all.push(match self.below(3) {
                0 if *ty == f() => format!("stow({own})"),
                0 if *ty == k && !s.texts.is_empty() => format!("{x}(fn(n: i64) => Str.len({}) + n)", s.texts[self.below(s.texts.len())]),
                1 if *ty == k => {
                    let given: Vec<&String> = s.vars.iter().filter(|(_, t)| *t == f()).map(|v| &v.0).collect();
                    format!("{x}({})", given.get(self.below(given.len()))?)
                }
                _ => format!("{}({own})", users.get(self.below(users.len()))?),
            });
        }
        Some(all.join(" + "))
    }

    /// A function of the program with parameters of the types `of`. It makes a text, and gives what it has to one of these parameters or to a
    /// function before it. With `group` there are two, which call each other.
    fn joining(&mut self, s: &Scope, of: &[Ty], group: bool) -> Option<(Vec<(String, Ty)>, String)> {
        let mut all: Vec<Ty> = (0..1 + self.below(3)).map(|_| of[self.below(of.len())].clone()).collect();
        // Often one of them gets another one of them with a function that is written here.
        let k = body(&[f()]);
        let (one, other) = if self.one_in(3) { (body(std::slice::from_ref(&k)), k.clone()) } else { (f(), k.clone()) };
        let both = self.one_in(2).then(|| body(&[one.clone(), other.clone()]));
        if let Some(both) = &both {
            all = [one.clone(), both.clone(), k, f()][..3 + self.below(2)].to_vec();
            let (i, j) = (self.below(all.len()), self.below(all.len()));
            all.swap(i, j);
        }
        let names: Vec<String> = (0..1 + usize::from(group)).map(|_| self.fresh("h")).collect();
        let mut texts = Vec::new();
        for (i, h) in names.iter().enumerate() {
            let mut inner = s.clone();
            let own: Vec<String> = all.iter().map(|_| self.fresh("x")).collect();
            inner.vars.extend(own.iter().cloned().zip(all.iter().cloned()));
            let text = self.fresh("s");
            inner.texts.push(text.clone());
            let mut value = Vec::new();
            if let Some(both) = &both {
                let has = |ty: &Ty| all.iter().position(|t| t == ty).map(|i| own[i].clone());
                let (b, mut given) = (has(both)?, vec![has(&one)?]);
                // The one that is given is there as it is, and the other one does what it does in more than one way, or the other way round.
                let ty = if self.one_in(3) { &one } else { &other };
                let x = self.fresh("x");
                let Ty::Fun(of, _) = ty else { return None };
                let text = self.twice(&inner.and(&x, (**of).clone()), &x, of).unwrap_or_else(|| "1".into());
                let of = if **of == name("i64") { "1".to_string() } else { text };
                let written = format!("fn({x}: {}) => {of}", if let Ty::Fun(a, _) = ty { a.show() } else { return None });
                if *ty == other {
                    given.push(written);
                } else {
                    given = vec![written, has(&other)?];
                }
                value.push(format!("{b}({})", given.join(", ")));
            }
            for _ in 0..usize::from(both.is_none()) + self.below(2) {
                let one = self.below(own.len());
                value.push(if matches!(all[one], Ty::Fun(..)) && self.one_in(3) {
                    self.twice(&inner, &own[one], &all[one]).unwrap_or_else(|| "1".into())
                } else {
                    let called: Vec<(String, Ty)> =
                        inner.vars.iter().filter(|(_, t)| matches!(t, Ty::Fun(a, _) if **a != name("i64"))).cloned().collect();
                    (0..4).find_map(|_| {
                        let (x, t) = called[called.len() - 1 - self.below(called.len()).min(self.below(called.len()))].clone();
                        self.call(&inner, &x, &t, &name("i64"), 3)
                    })?
                });
            }
            let params: Vec<String> = own.iter().zip(&all).map(|(x, t)| format!("{x}: {}", t.show())).collect();
            let value = format!("{{ let {text} = Str.from_i64(1); let r = {}; Str.drop({text}); r }}", value.join(" + "));
            texts.push(if group {
                // Those of one type change places.
                let mut given = own.clone();
                if let Some(j) = (1..all.len()).find(|j| all[*j] == all[0]) {
                    given.swap(0, j);
                }
                let other = format!("{}(m - 1, {})", names[1 - i], given.join(", "));
                format!("fn {h}(m: i64, {}) -> i64 {{ if m <= 0 {value} else {{ {other} }} }}", params.join(", "))
            } else {
                format!("fn {h}({}) -> i64 {value}", params.join(", "))
            });
        }
        let ty = if group { fun(name("i64"), body(&all)) } else { body(&all) };
        let text = if group { format!("rec {{\n{}\n}}", texts.join("\n")) } else { texts.concat() };
        Some((names.into_iter().map(|n| (n, ty.clone())).collect(), text))
    }

    /// A call of one of its own parameters with other ones.
    fn hands_on(&mut self, s: &Scope, before: usize) -> Option<String> {
        let own: Vec<(String, Ty)> = s.vars[before..].to_vec();
        let called: Vec<&(String, Ty)> = own.iter().filter(|v| matches!(&v.1, Ty::Fun(a, _) if **a != name("i64") || v.1.params() > 1)).collect();
        if called.is_empty() { return None; }
        let (x, mut t) = called[self.below(called.len())].clone();
        let mut args = Vec::new();
        while let Ty::Fun(a, b) = &t.clone() {
            let fits: Vec<String> = own.iter().filter(|v| v.1 == **a && v.0 != x).map(|v| v.0.clone()).collect();
            args.push(if !fits.is_empty() && !self.one_in(5) { fits[self.below(fits.len())].clone() }
                else if **a == name("i64") { "1".into() } else if **a == f() { "fn(n: i64) => n".into() } else { self.term(s, a, 1, true)? });
            t = (**b).clone();
        }
        (t == name("i64")).then(|| format!("{x}({})", args.join(", ")))
    }

    /// A chain of declarations over two or three types, of which only the last one says what they are.
    fn chain(&mut self) -> String {
        const F: &str = "(§(n: i64) -> i64)";
        #[derive(Clone)]
        enum Slot { One(usize), Pick(usize, usize) }
        let show = |s: &Slot, cur: &[String], c: &str| match s { Slot::One(i) => cur[*i].clone(), Slot::Pick(i, j) => format!("Ch({c}, {}, {})", cur[*i], cur[*j]) };
        let nt = 2 + self.below(2);
        let slots: Vec<Slot> = (0..1 + self.below(3)).map(|_| if self.one_in(4) { Slot::Pick(self.below(nt), self.below(nt)) } else { Slot::One(self.below(nt)) }).collect();
        let br: Option<Slot> = self.one_in(3).then(|| if self.one_in(3) { Slot::Pick(self.below(nt), self.below(nt)) } else { Slot::One(self.below(nt)) });
        let turned = self.one_in(2);
        let sq = self.one_in(2).then(|| self.below(slots.len()));
        let second = self.one_in(4);
        let mut cur: Vec<String> = (0..nt).map(|i| format!("A{i}")).collect();
        let mut c = "C0".to_string();
        let levels = 1 + self.below(3);
        let (mut out, mut made_before) = (Vec::new(), false);
        let join = |t: bool, e: String, l: String| if t { format!("{l}, {e}") } else { format!("{e}, {l}") };
        for level in 0..levels {
            let vars: Vec<String> = cur.iter().filter(|v| v.starts_with('A')).cloned().collect::<std::collections::BTreeSet<_>>().into_iter().collect();
            let mut ghosts: Vec<String> = vars.iter().map(|v| format!("ghost {v}: Type")).collect();
            if c == "C0" { ghosts.push("ghost C0: Bool".into()); }
            let b_ty = br.as_ref().map_or(F.into(), |s| show(s, &cur, &c));
            let ks: Vec<String> = slots.iter().map(|s| show(s, &cur, &c)).collect();
            let k_ty = format!("(§({}) -> i64)", ks.iter().enumerate().map(|(i, t)| format!("a{i}: {t}")).collect::<Vec<_>>().join(", "));
            let body_ty = format!("(§({}) -> i64)", join(turned, format!("e: {b_ty}"), format!("l: {k_ty}")));
            let made = !self.procs && self.one_in(2);
            let mut params = vec![format!("x: {b_ty}"), format!("b: {}", if made { format!("(§(u: i64) -> {body_ty})") } else { body_ty.clone() })];
            if let Some(q) = sq { params.push(format!("k: (§(v: {}) -> i64)", ks[q])); }
            let b = if made { "b(1)" } else { "b" };
            let names: Vec<String> = (0..ks.len()).map(|i| format!("a{i}")).collect();
            let typed = ks.iter().enumerate().map(|(i, t)| format!("a{i}: {t}")).collect::<Vec<_>>().join(", ");
            let value = if level == 0 {
                let mut uses: Vec<String> = Vec::new();
                for (i, t) in ks.iter().enumerate() {
                    if self.below(3) > 0 { uses.push(format!("later({t}, a{i}, fn(q: {t}) => 1)")); }
                    if sq == Some(i) && self.one_in(2) { let at = self.below(uses.len() + 1); uses.insert(at, format!("k(a{i})")); }
                }
                if uses.is_empty() { uses.push("1".into()); }
                format!("{b}({})", join(turned, "x".into(), format!("fn({typed}) => {}", uses.join(" + "))))
            } else {
                let call = match self.below(if made { 3 } else { 4 }) {
                    0 => format!("{b}({})", join(turned, "e".into(), format!("fn({typed}) => l({})", names.join(", ")))),
                    1 if !turned => format!("on2({b_ty}, {k_ty}, e, l, {b})"),
                    3 => String::new(),
                    _ => format!("{b}({})", join(turned, "e".into(), "l".into())),
                };
                let lam = if call.is_empty() { b.to_string() } else { format!("fn({}) => {call}", join(turned, format!("e: {b_ty}"), format!("l: {k_ty}"))) };
                let lam = if made_before { format!("fn(u: i64) => {lam}") } else { lam };
                let mut given: Vec<String> = out.last().map(|o: &(String, Vec<String>)| o.1.clone()).unwrap_or_default();
                given.extend(["x".into(), lam]);
                if sq.is_some() { given.push("k".into()); }
                format!("h{}({})", level - 1, given.join(", "))
            };
            let text = format!("fn h{level}({}, {}) -> i64 {{ {value} }}", ghosts.join(", "), params.join(", "));
            let text = if ghosts.is_empty() { format!("fn h{level}({}) -> i64 {{ {value} }}", params.join(", ")) } else { text };
            // What the next one gives for these types.
            let mut next: std::collections::BTreeMap<String, String> = vars.iter().map(|v| (v.clone(), v.clone())).collect();
            let c_next = if c == "C0" && (level + 1 == levels || self.one_in(5)) { ["true", "false"][self.below(2)].to_string() } else { c.clone() };
            for v in &vars {
                if level + 1 == levels { next.insert(v.clone(), if self.one_in(2) { F.into() } else { "i64".into() }); }
                else if self.one_in(6) { let to = [F.to_string(), "i64".into(), vars[self.below(vars.len())].clone()][self.below(3)].clone(); next.insert(v.clone(), to); }
            }
            let mut given: Vec<String> = vars.iter().map(|v| next[v].clone()).collect();
            if c == "C0" { given.push(c_next.clone()); }
            cur = cur.iter().map(|t| next.get(t).cloned().unwrap_or(t.clone())).collect();
            c = c_next;
            out.push((text, given));
            made_before = made;
        }
        let real = |s: &Slot| match s { Slot::One(i) => cur[*i].clone(), Slot::Pick(i, j) => if c == "true" { cur[*i].clone() } else { cur[*j].clone() } };
        let b_ty = br.as_ref().map_or(F.into(), |s| real(s));
        let ks: Vec<String> = slots.iter().map(|s| real(s)).collect();
        let mut text: Vec<String> = Vec::new();
        for o in &out { text.push(o.0.clone()); }
        let mut sum = Vec::new();
        for _ in 0..1 + usize::from(second) {
            let x = if b_ty != F { "1" } else if self.one_in(5) { "fn(n: i64) => n" } else { "fn(n: i64) => n + Str.len(s)" };
            let args: Vec<String> = ks.iter().map(|t| if t == F { if b_ty == F && self.one_in(2) { "e" } else { "fn(n: i64) => n" } } else { "1" }.to_string()).collect();
            let typed = ks.iter().enumerate().map(|(i, t)| format!("a{i}: {t}")).collect::<Vec<_>>().join(", ");
            let joiner = format!("fn({}) => l({})", join(turned, format!("e: {b_ty}"), format!("l: (§({typed}) -> i64)")), args.join(", "));
            let joiner = if made_before { format!("fn(u: i64) => {joiner}") } else { joiner };
            let mut given = out.last().unwrap().1.clone();
            given.extend([x.to_string(), joiner]);
            if let Some(q) = sq { given.push(if ks[q] == F { if self.one_in(2) { "stow".into() } else { format!("fn(v: {F}) => v(1)") } } else { "fn(v: i64) => v".into() }); }
            sum.push(format!("h{}({})", levels - 1, given.join(", ")));
        }
        text.push(format!("fn run() -> i64 {{ let s = Str.from_i64(4); let r = {}; Str.drop(s); r }}", sum.join(" + ")));
        written(&text.join("\n"), self.procs)
    }

    /// What a function with the parameters `own` does with them.
    fn uses(&mut self, s: &Scope, own: &[(String, Ty)]) -> String {
        let mut all = Vec::new();
        for (x, ty) in own {
            if self.one_in(5) || self.mild && self.one_in(3) { continue; }
            for _ in 0..1 + self.below(if self.mild { 1 } else { 2 }) {
                let to = body(std::slice::from_ref(ty));
                let users: Vec<String> = s.vars.iter().filter(|(_, t)| *t == to).map(|v| v.0.clone()).collect();
                all.push(match self.below(4) {
                    0 | 1 if *ty == f() => if self.one_in(if self.mild { 4 } else { 2 }) { format!("stow({x})") } else { format!("{x}(1)") },
                    0 | 1 => format!("later({}, {x}, fn(q: {}) => 1)", ty.show(), ty.show()),
                    2 if !users.is_empty() => format!("{}({x})", users[self.below(users.len())]),
                    _ => match self.call(s, x, ty, &name("i64"), 2) { Some(t) => t, None => "1".into() },
                });
            }
        }
        if all.is_empty() { "1".into() } else { all.join(" + ") }
    }

    /// A function of the program with two or three types that it does not know.
    fn typed(&mut self, s: &Scope, group: bool) -> Option<(Vec<(String, Ty)>, String)> {
        let vars: Vec<String> = (0..2 + self.below(2)).map(|i| self.fresh(["A", "B", "D"][i])).collect();
        let focus = self.one_in(2);
        let c = self.one_in(if focus { 4 } else { 2 }).then(|| self.fresh("C"));
        let mut types: Vec<Ty> = vars.iter().map(|v| name(v)).collect();
        if let Some(c) = &c {
            let (a, b) = (self.below(types.len()), self.below(types.len()));
            let other = if self.one_in(3) { [name("i64"), f()][self.below(2)].clone() } else { types[b].clone() };
            types.push(Ty::Pick(c.clone(), Rc::new(types[a].clone()), Rc::new(other)));
        }
        if self.one_in(3) { types.push(f()); }
        let any = |m: &mut Maker| types[m.below(types.len())].clone();
        // What is brought, and what could keep it: that takes one or two things of these types.
        let brought = if focus || self.one_in(2) { f() } else if self.one_in(3) { let a = any(self); body(&[a]) } else { any(self) };
        let mut takes: Vec<Ty> = (0..1 + self.below(2)).map(|_| any(self)).collect();
        if focus { takes = types.iter().filter(|t| **t != f()).cloned().collect(); for i in 0..takes.len() { let j = self.below(takes.len()); takes.swap(i, j); } }
        let at = self.below(takes.len() + 1);
        if !focus && self.one_in(2) { takes.insert(at, brought.clone()); }
        let keeper = body(&takes);
        let (one, other) = if !focus && self.one_in(5) { (body(std::slice::from_ref(&keeper)), keeper.clone()) } else { (brought.clone(), keeper.clone()) };
        let mut both = vec![one.clone(), other.clone()];
        if self.one_in(3) { let t = any(self); let at = self.below(3); both.insert(at, t); }
        if self.one_in(3) { both.swap(0, 1); }
        let hand = body(&both);
        // Made by another one, nobody knows what it does.
        let made = self.one_in(if focus { 2 } else { 4 }) && !self.procs;
        let mut all = vec![one.clone(), if made { fun(name("i64"), hand.clone()) } else { hand.clone() }];
        if self.one_in(2) { all.push(keeper.clone()); }
        for _ in 0..1 + self.below(3) { let t = any(self); all.push(if self.one_in(3) { body(&[t]) } else { t }); }
        for i in 0..all.len() { let j = self.below(all.len()); all.swap(i, j); }
        let gives = if self.one_in(5) && !self.procs { any(self) } else { name("i64") };
        let names: Vec<String> = (0..1 + usize::from(group)).map(|_| self.fresh("h")).collect();
        let mut ghosts: Vec<(String, &str)> = vars.iter().map(|v| (v.clone(), "Type")).collect();
        if let Some(c) = &c { ghosts.push((c.clone(), "Bool")); }
        let mut texts = Vec::new();
        for (i, h) in names.iter().enumerate() {
            let mut inner = s.clone();
            inner.types.extend(ghosts.iter().map(|g| name(&g.0)));
            let own: Vec<String> = all.iter().map(|_| self.fresh("x")).collect();
            inner.vars.extend(own.iter().cloned().zip(all.iter().cloned()));
            let text = self.fresh("s");
            inner.texts.push(text.clone());
            let mut value = Vec::new();
            for _ in 0..1 + self.below(2) {
                let (at, t) = all.iter().enumerate().find(|(_, t)| **t == hand || made && matches!(t, Ty::Fun(_, b) if **b == hand))?;
                let _ = t;
                let mut given = Vec::new();
                for p in &both {
                    let named: Vec<String> = inner.vars.iter().filter(|v| v.1 == *p).map(|v| v.0.clone()).collect();
                    given.push(if let (Ty::Fun(..), true) = (p, *p != f() && (named.is_empty() || !self.one_in(4))) {
                        let (mut t, mut own, mut ps) = (p.clone(), Vec::new(), Vec::new());
                        while let Ty::Fun(a, b) = &t.clone() { let x = self.fresh("x"); ps.push(format!("{x}: {}", a.show())); own.push((x, (**a).clone())); t = (**b).clone(); }
                        let mut deep = inner.clone();
                        deep.vars.extend(own.iter().cloned());
                        format!("fn({}) => {}", ps.join(", "), self.uses(&deep, &own))
                    } else if named.is_empty() || *p == f() && self.one_in(3) {
                        self.term(&inner, p, 2, true)?
                    } else { named[self.below(named.len())].clone() });
                }
                // The same through a lambda, or a name.
                let b = if made { format!("{}({})", own[at], self.below(3)) } else { own[at].clone() };
                value.push(match self.below(if focus { 2 } else { 4 }) {
                    0 if s.vars.iter().any(|v| v.0 == "on2") && both.len() == 2 => {
                        let (x, y) = (self.fresh("x"), self.fresh("x"));
                        format!("on2({}, {}, {}, {}, fn({x}: {}, {y}: {}) => {b}({x}, {y}))", both[0].show(), both[1].show(), given[0], given[1], both[0].show(), both[1].show())
                    }
                    1 if s.vars.iter().any(|v| v.0 == "on2") && both.len() == 2 && !made => format!("on2({}, {}, {}, {}, {b})", both[0].show(), both[1].show(), given[0], given[1]),
                    _ => format!("{b}({})", given.join(", ")),
                });
            }
            if self.one_in(3) {
                // Another one before it gets these types, or a part of them.
                let (x, t) = s.vars.iter().rev().find(|v| v.0.starts_with('h') && matches!(v.1, Ty::All(..)) )?.clone();
                if let Some(t) = self.call(&inner, &x, &t, &name("i64"), 3) { value.push(t); }
            }
            let params: Vec<String> = own.iter().zip(&all).map(|(x, t)| format!("{x}: {}", t.show())).collect();
            let g: Vec<String> = ghosts.iter().map(|(g, t)| format!("ghost {g}: {t}")).collect();
            let back = if gives == name("i64") { "r".to_string() } else { own[all.iter().position(|t| *t == gives)?].clone() };
            let value = format!("{{ let {text} = Str.from_i64(1); let r = {}; Str.drop({text}); {back} }}", value.join(" + "));
            texts.push(if group {
                let mut given = own.clone();
                for i in 0..all.len() { for j in 0..i { if all[i] == all[j] && self.one_in(2) { given.swap(i, j); } } }
                let other = format!("{}({}, m - 1, {})", names[1 - i], ghosts.iter().map(|g| g.0.clone()).collect::<Vec<_>>().join(", "), given.join(", "));
                format!("fn {h}({}, m: i64, {}) -> i64 {{ if m <= 0 {value} else {{ {other} }} }}", g.join(", "), params.join(", "))
            } else {
                format!("fn {h}({}, {}) -> {} {value}", g.join(", "), params.join(", "), gives.show())
            });
        }
        let ty = all.iter().rev().fold(gives, |t, p| fun(p.clone(), t));
        let ty = if group { fun(name("i64"), ty) } else { ty };
        let ty = ghosts.iter().rev().fold(ty, |t, g| Ty::All(g.0.clone(), Rc::new(t)));
        let text = if group { format!("rec {{\n{}\n}}", texts.join("\n")) } else { texts.concat() };
        Some((names.into_iter().map(|n| (n, ty.clone())).collect(), text))
    }

    /// A program about functions with more than one type.
    fn several(&mut self, mut common: Scope) -> Option<String> {
        let (a, b) = (name("A"), name("B"));
        common.vars.push(("on2".into(), Ty::All("A".into(), Rc::new(Ty::All("B".into(), Rc::new(body(&[a.clone(), b.clone(), body(&[a, b])])))))));
        let (k, n) = (body(&[f()]), name("i64"));
        common.vars.push(("tx".into(), body(&[body(&[f(), k.clone()])])));
        let types = [f(), k.clone(), k.clone(), body(&[k.clone()]), body(&[f(), k.clone()]), body(&[k.clone(), n, f()]), fun(f(), k.clone()), body(&[k.clone(), k])];
        let (mut own, mut made) = (Vec::new(), Vec::new());
        self.mild = !self.one_in(4);
        for i in 0..1 + self.below(if self.mild { 2 } else { 4 }) {
            self.parts = 300;
            let group = self.procs && self.one_in(4);
            let one = if i == 0 || !self.one_in(4) { self.typed(&common, group) } else { self.joining(&common, &types, group) };
            if let Some((names, text)) = one {
                made.extend(names.iter().cloned());
                common.vars.extend(names);
                own.push(text);
            }
        }
        self.parts = 400;
        let mild = self.mild;
        let mut inner = common.clone();
        inner.texts.push("t0".into());
        let mut sum = Vec::new();
        for _ in 0..if mild { 1 + self.below(2) } else { 2 + self.below(3) } {
            let (x, t) = made.get(self.below(made.len()))?.clone();
            if let Some(t) = (0..4).find_map(|_| self.call(&inner, &x, &t, &name("i64"), 4)) { sum.push(t); }
        }
        if sum.is_empty() { return None; }
        own.push(format!("fn run() -> i64 {{ let t0 = Str.from_i64(4); let r = {}; Str.drop(t0); r }}", sum.join(" + ")));
        let text = own.join("\n");
        let text = if self.one_in(3) { self.hidden_types(&text) } else { text };
        Some(written(&text, self.procs))
    }

    /// Some types written as a call that gives them.
    fn hidden_types(&mut self, text: &str) -> String {
        let (mut out, mut rest) = (String::new(), text);
        while let Some(i) = rest.find(": ") {
            let after = &rest[i + 2..];
            let n = after.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(0);
            out.push_str(&rest[..i + 2]);
            rest = &after[n..];
            let id = &after[..n];
            if id.len() > 1 && ["A", "B", "D"].iter().any(|p| id.starts_with(p)) && id[1..].bytes().all(|b| b.is_ascii_digit()) && rest.starts_with([')', ',']) && self.one_in(2) {
                out.push_str(&if self.one_in(2) { format!("Id({id})") } else { format!("Ch(true, {id}, i64)") });
            } else { out.push_str(id); }
        }
        out + rest
    }

    /// A program about functions that get one that borrows and one that keeps.
    fn joined(&mut self, mut common: Scope) -> Option<String> {
        let (k, n) = (body(&[f()]), name("i64"));
        let (kk, fk) = (body(std::slice::from_ref(&k)), body(&[f(), k.clone()]));
        let a = name("A");
        let of_any = body(&[a.clone(), body(std::slice::from_ref(&a)), body(&[a.clone(), body(std::slice::from_ref(&a))])]);
        for (x, ty) in [
            ("tx", body(std::slice::from_ref(&fk))),
            ("xt", body(&[body(&[k.clone(), n.clone(), f()])])),
            ("txk", body(&[body(&[kk.clone(), k.clone()])])),
            ("on", body(&[f(), k.clone(), fk.clone()])),
            ("sam", body(&[k.clone(), body(&[k.clone(), k.clone()])])),
            ("gtx", Ty::All("A".into(), Rc::new(of_any))),
        ] {
            if self.one_in(2) {
                common.vars.push((x.into(), ty));
            }
        }
        let types = [f(), k.clone(), k.clone(), kk, fk.clone(), fk, body(&[k.clone(), n, f()]), fun(f(), k.clone()), body(&[k.clone(), k])];
        let mut own = Vec::new();
        for _ in 0..2 + self.below(3) {
            let group = self.procs && self.one_in(4);
            if let Some((names, text)) = self.joining(&common, &types, group) {
                common.vars.extend(names);
                own.push(text);
            }
        }
        let value = (0..6).find_map(|_| self.block(&common, &name("i64"), 4))?;
        own.push(format!("fn run() -> i64 {{ {value} }}"));
        Some(written(&own.join("\n"), self.procs))
    }

    /// One that is put together from what its type says.
    fn made(&mut self, s: &Scope, goal: &Ty, depth: usize) -> Option<String> {
        match goal {
            Ty::Name(n) if n == "i64" => {
                if self.keeps && !s.texts.is_empty() && self.one_in(4) {
                    return Some(format!("Str.len({})", s.texts[self.below(s.texts.len())]));
                }
                let functions: Vec<&(String, Ty)> = s.vars.iter().filter(|(_, t)| *t == f() || *t == name("Hold")).collect();
                if functions.is_empty() {
                    return Some("1".into());
                }
                let (x, t) = functions[self.below(functions.len())];
                Some(if *t == f() { format!("{x}(1)") } else { format!("(match {x} {{ hold(f) => f(1) }})") })
            }
            Ty::Name(n) if n == "Hold" => Some(format!("Hold.hold({})", self.term(s, &f(), depth.checked_sub(1)?, false)?)),
            Ty::Name(_) | Ty::Text(_) | Ty::Pick(..) => {
                for _ in 0..4 {
                    let (x, ty) = s.vars.get(self.below(s.vars.len())).cloned()?;
                    if let Some(t) = self.call(s, &x, &ty, goal, depth.checked_sub(1)?) {
                        return Some(t);
                    }
                }
                None
            }
            Ty::Two(a, b) => {
                let depth = depth.checked_sub(1)?;
                let (x, y) = (self.term(s, a, depth, false)?, self.term(s, b, depth, false)?);
                Some(format!("Two.two({}, {}, {x}, {y})", a.show(), b.show()))
            }
            Ty::Fun(..) | Ty::All(..) => {
                let before = s.vars.len();
                let (s, params, rest, owned) = self.params(s, goal);
                if let (true, true, Some((x, ty))) = (self.joins && self.one_in(2), rest == name("i64"), s.vars.get(before)) {
                    if matches!(ty, Ty::Fun(..)) {
                        if let Some(body) = self.twice(&s, x, ty) {
                            return Some(format!("fn({}) => {{ {}{body} }}", params.join(", "), owned.concat()));
                        }
                    }
                }
                if self.joins && rest == name("i64") && self.one_in(2) {
                    if let Some(body) = self.hands_on(&s, before) { return Some(format!("fn({}) => {{ {}{body} }}", params.join(", "), owned.concat())); }
                }
                let body = self.term(&s, &rest, depth.saturating_sub(1), false)?;
                Some(format!("fn({}) => {{ {}{body} }}", params.join(", "), owned.concat()))
            }
        }
    }

    /// Names for the parameters of the function type `ty`, what can be used behind them, what the function gives, and what it has to free.
    fn params(&mut self, s: &Scope, ty: &Ty) -> (Scope, Vec<String>, Ty, Vec<String>) {
        let (mut s, mut params, mut rest, mut owned) = (s.clone(), Vec::new(), ty.clone(), Vec::new());
        loop {
            rest = match &rest {
                Ty::Fun(a, b) => {
                    let x = self.fresh("x");
                    match **a {
                        Ty::Text(true) => {
                            params.push(format!("{x}: Str"));
                            owned.push(format!("Str.drop({x}); "));
                        }
                        Ty::Text(false) => {
                            params.push(format!("ref {x}: Str"));
                            s.texts.push(x);
                        }
                        _ => {
                            params.push(format!("{x}: {}", a.show()));
                            s.vars.push((x, (**a).clone()));
                        }
                    }
                    (**b).clone()
                }
                Ty::All(v, b) => {
                    let x = self.fresh("S");
                    params.push(format!("ghost {x}: Type"));
                    s.types.push(name(&x));
                    b.put(v, &name(&x))
                }
                _ => break,
            };
            // `(a) -> ((b) -> c)` is `(a, b) -> c`, and may be written with one lambda in the other.
            if !self.procs && matches!(rest, Ty::Fun(..)) && self.one_in(4) {
                break;
            }
        }
        (s, params, rest, owned)
    }

    /// A function of the program, which can use those before it.
    fn helper(&mut self, s: &Scope) -> Option<(String, Ty, String)> {
        let deep = 2 + self.below(1 + self.deeper);
        let ty = self.service(deep, &[]);
        if !matches!(ty, Ty::Fun(..) | Ty::All(..)) {
            return None;
        }
        let name = self.fresh("h");
        let (inner, params, rest, owned) = self.params(s, &ty);
        let body = (0..4).find_map(|_| self.term(&inner, &rest, 3, false))?;
        Some((name.clone(), ty, format!("fn {name}({}) -> {} {{ {}{body} }}", params.join(", "), rest.show(), owned.concat())))
    }

    /// A loop of two rounds with a variable of any type.
    fn rounds(&mut self, s: &Scope, goal: &Ty, depth: usize) -> Option<String> {
        let (x, i) = (self.fresh("v"), self.fresh("j"));
        let ty = if self.one_in(2) { f() } else { self.plain(1, &s.types) };
        let first = self.term(s, &ty, depth - 1, false)?;
        let inner = s.and(&x, ty.clone()).and(&i, name("i64"));
        let (end, next) = (self.term(&inner, goal, depth - 1, false)?, self.term(&inner, &ty, depth - 1, false)?);
        Some(format!(
            "(loop ({i}: i64 = 0, {x}: {} = {first}) -> {} {{ if 2 <= {i} {{ break({end}) }} else {{ continue({i} + 1, {next}) }} }})",
            ty.show(),
            goal.show()
        ))
    }

    /// Something of the type `goal` from a call of `x`, or a part of what that gives.
    fn call(&mut self, s: &Scope, x: &str, ty: &Ty, goal: &Ty, depth: usize) -> Option<String> {
        let (mut args, mut rest) = (Vec::new(), ty.clone());
        // A proc gets all its arguments at once, and no more.
        let all = if self.procs { ty.params() } else { usize::MAX };
        loop {
            if rest == *goal && !args.is_empty() && (args.len() == all || !self.procs) {
                return Some(format!("{x}({})", args.join(", ")));
            }
            if args.len() == all && !matches!(rest, Ty::Two(..)) {
                return None;
            }
            rest = match &rest {
                Ty::Fun(a, b) => {
                    args.push(match **a {
                        Ty::Text(true) => "Str.from_i64(2)".into(),
                        Ty::Text(false) => s.texts.get(self.below(s.texts.len()))?.clone(),
                        _ => self.term(s, a, depth, true)?,
                    });
                    (**b).clone()
                }
                Ty::All(v, b) if v.starts_with('C') => {
                    let own: Vec<String> = s.types.iter().filter_map(|t| if let Ty::Name(n) = t { Some(n.clone()) } else { None }).filter(|n| n.starts_with('C')).collect();
                    let c = match self.below(3) { 0 => "true".to_string(), 1 => "false".into(), _ => own.last().cloned().unwrap_or("true".into()) };
                    args.push(c.clone());
                    b.put(v, &name(&c))
                }
                Ty::All(v, b) => {
                    // Mostly what is wanted.
                    let given = match self.below(if self.joins { 7 } else { 5 }) {
                        5 | 6 if !self.procs || !b.gives(v) => f(),
                        0 | 1 if goal.small() => goal.clone(),
                        2 => f(),
                        _ => self.plain(1, &s.types),
                    };
                    // `(a: i64) -> R` would be a proc of more parameters.
                    let given = if self.procs && given.params() > 0 && b.gives(v) { name("i64") } else { given };
                    args.push(given.show());
                    b.put(v, &given)
                }
                Ty::Two(a, b) => {
                    let whole = if args.is_empty() { x.to_string() } else { format!("{x}({})", args.join(", ")) };
                    let (l, r) = (self.fresh("l"), self.fresh("r"));
                    let part = if self.one_in(2) { (&l, a) } else { (&r, b) };
                    let t = if **part.1 == *goal { part.0.clone() } else { self.call(s, part.0, part.1, goal, depth.checked_sub(1)?)? };
                    return Some(format!("(match {whole} {{ two({l}, {r}) => {t} }})"));
                }
                _ => return None,
            };
        }
    }

    /// A text is made, something is got from it, it is freed, and what came out is used.
    fn block(&mut self, s: &Scope, goal: &Ty, depth: usize) -> Option<String> {
        let (text, r) = (self.fresh("s"), self.fresh("r"));
        let ty = self.plain(1, &s.types);
        let mut inner = s.clone();
        inner.texts.push(text.clone());
        let mut held = String::new();
        if self.one_in(5) {
            let h = self.fresh("h");
            held = format!("let {h}: §(n: i64) -> i64 = fn(n: i64) => Str.len({text}) + n; ");
            inner = inner.and(&h, f());
        }
        let val = self.term(&inner, &ty, depth - 1, false)?;
        let rest = self.term(&s.and(&r, ty.clone()), goal, depth - 1, false)?;
        Some(format!("{{ let {text} = Str.from_i64(1); {held}let {r}: {} = {val}; Str.drop({text}); {rest} }}", ty.show()))
    }

    /// A program: what generic code `g` does with a `k`, and a call of it with a type for its `T`.
    fn program(&mut self) -> Option<String> {
        self.names = 0;
        self.parts = 400;
        let t = name("T");
        let depth = 2 + self.below(2);
        let k = self.service(depth, std::slice::from_ref(&t));
        let told = self.one_in(4);
        let given =
            if told { f() } else { [f(), f(), name("Hold"), name("i64"), Ty::Two(Rc::new(f()), Rc::new(f()))][self.below(5)].clone() };
        let of = |v: &str, b: Ty| Ty::All(v.into(), Rc::new(b));
        let (a, b) = (name("A"), name("B"));
        let mut common = Scope {
            vars: vec![
                ("same".into(), of("A", fun(a.clone(), a.clone()))),
                ("ap".into(), of("A", of("B", fun(fun(a.clone(), b.clone()), fun(a, b.clone()))))),
                ("lent".into(), of("B", fun(fun(f(), b.clone()), b))),
                ("own".into(), fun(Ty::Text(true), f())),
                ("view".into(), fun(Ty::Text(false), f())),
            ],
            ..Scope::default()
        };
        let mut own = Vec::new();
        if self.keeps {
            let n = name("i64");
            let to = |ty: Ty| fun(ty, name("i64"));
            for (x, ty) in [
                ("stow", to(f())),
                ("stow2", to(to(f()))),
                ("later", of("A", fun(name("A"), fun(to(name("A")), n.clone())))),
                ("first", fun(f(), to(f()))),
                ("hand", fun(f(), to(to(f())))),
                ("turns", fun(n.clone(), fun(f(), to(f())))),
                ("keeper", fun(n, to(f()))),
            ] {
                if self.one_in(2) && !(self.procs && x == "keeper") {
                    common.vars.push((x.into(), ty));
                }
            }
            if self.joins && number("VOW_TYPED", 1) == 1 {
                return self.several(common);
            }
            if self.joins {
                return self.joined(common);
            }
            for _ in 0..self.below(4 + 2 * self.deeper) {
                if let Some((x, ty, src)) = self.helper(&common) {
                    common.vars.push((x, ty));
                    own.push(src);
                }
            }
        }
        let mut s = common.clone().and("use", fun(t.clone(), name("i64"))).and("k", k.clone());
        s.types.push(t.clone());
        if told {
            s = s.and("told", fun(f(), t));
        }
        let body = (0..6).find_map(|_| self.block(&s, &name("i64"), 4))?;
        let value = (0..6).find_map(|_| self.term(&common, &k.put("T", &given), 4, false))?;
        let after = self.term(&common, &fun(given.clone(), name("i64")), 3, false)?;
        let (mut more, mut proof, mut body) = (String::new(), String::new(), body);
        if told {
            let f = f().show();
            (more, proof) = (format!("ghost e: Eq(Type, {f}, T), "), format!("refl(Type, {f}), "));
            body = body.replace("told(", "conv(T, e, ").replace("told", &format!("(fn(f: {f}) => conv(T, e, f))"));
        }
        own.extend([
            format!("fn g(ghost T: Type, {more}use: §(a0: T) -> i64, k: {}) -> i64 {{ {body} }}", k.show()),
            format!("fn run() -> i64 {{ g({}, {proof}{after}, {value}) }}", given.show()),
        ]);
        let text = own.join("\n");
        Some(written(&if self.deeper > 0 && self.one_in(3) { self.disguised(&text) } else { text }, self.procs))
    }

    /// `text` with some types of parameters computed.
    fn disguised(&mut self, text: &str) -> String {
        let (f, mut out, mut rest) = (f().show(), String::new(), text);
        while let Some(i) = rest.find(&format!(": {f}")) {
            let (before, after) = (&rest[..i + 2], &rest[i + 2 + f.len()..]);
            out.push_str(before);
            let typed = after.starts_with([')', ',']) && self.one_in(2);
            out.push_str(if typed { ["FF(true)", "Id(§(n: i64) -> i64)"][self.below(2)] } else { &f });
            rest = after;
        }
        out + rest
    }
}

/// In the programs `§` stands before the parameters of a function type and `λ` is a pure function among the types: with `procs` all others are procs,
/// the types too.
fn written(src: &str, procs: bool) -> String {
    let src = if procs {
        src.replace('§', "proc").replace("fn ", "proc ").replace("fn(", "proc(").replace(" decreases n", "")
    } else {
        src.replace('§', "")
    };
    src.replace('λ', "fn")
}

const HEAD: &str = "λ Ch(b: Bool, X: Type, Y: Type) -> Type { if b { X } else { Y } }
λ FF(b: Bool) -> Type { if b { §(n: i64) -> i64 } else { i64 } }
λ Id(X: Type) -> Type { X }
type Hold { hold(f: §(n: i64) -> i64) }
type Two(A: Type, B: Type) { two(a: A, b: B) }
fn same(ghost A: Type, a: A) -> A { a }
fn ap(ghost A: Type, ghost B: Type, f: §(a: A) -> B, a: A) -> B { f(a) }
fn lent(ghost B: Type, k: §(f: §(n: i64) -> i64) -> B) -> B { let s = Str.from_i64(3); let r = k(fn(n: i64) => Str.len(s) + n); Str.drop(s); r }
fn own(s: Str, n: i64) -> i64 { let m = Str.len(s); Str.drop(s); m + n }
fn view(ref s: Str, n: i64) -> i64 { Str.len(s) + n }
fn conv(ghost T: Type, ghost h: Eq(Type, §(n: i64) -> i64, T), f: §(n: i64) -> i64) -> T {
  Eq.elim(Type, §(n: i64) -> i64, T, λ(X: Type, e: Eq(Type, §(n: i64) -> i64, X)) => X, h, f) }
";

/// What keeps a function, as `fun.new` does and a thread. Here these are no procs, so that the same functions can be handed to them as to others.
const KEEPERS: &str = "builtin fn stow(f: §(n: i64) -> i64) -> i64;
builtin fn stow2(f: §(g: §(n: i64) -> i64) -> i64) -> i64;
builtin fn later(ghost A: Type, a: A, f: §(a: A) -> i64) -> i64;
fn first(f: §(n: i64) -> i64, g: §(n: i64) -> i64) -> i64 { stow(f) + g(1) }
fn hand(f: §(n: i64) -> i64, k: §(f: §(n: i64) -> i64) -> i64) -> i64 { k(f) }
fn turns(n: i64, f: §(n: i64) -> i64, g: §(n: i64) -> i64) -> i64 decreases n { if n <= 0 { stow(f) } else { turns(n - 1, g, f) } }
fn keeper(n: i64) -> §(f: §(n: i64) -> i64) -> i64 { fn(f: §(n: i64) -> i64) => stow(f) }
fn tx(b: §(e: §(n: i64) -> i64, l: §(f: §(n: i64) -> i64) -> i64) -> i64) -> i64 { let s = Str.from_i64(5); let r = b(fn(n: i64) => Str.len(s) + n, stow); Str.drop(s); r }
fn xt(b: §(l: §(f: §(n: i64) -> i64) -> i64, m: i64, e: §(n: i64) -> i64) -> i64) -> i64 { let s = Str.from_i64(5); let r = b(stow, 1, fn(n: i64) => Str.len(s) + n); Str.drop(s); r }
fn txk(b: §(e: §(g: §(f: §(n: i64) -> i64) -> i64) -> i64, l: §(f: §(n: i64) -> i64) -> i64) -> i64) -> i64 {
  let s = Str.from_i64(5); let r = b(fn(g: §(f: §(n: i64) -> i64) -> i64) => g(fn(n: i64) => Str.len(s) + n), stow); Str.drop(s); r }
fn on(e: §(n: i64) -> i64, l: §(f: §(n: i64) -> i64) -> i64, b: §(e: §(n: i64) -> i64, l: §(f: §(n: i64) -> i64) -> i64) -> i64) -> i64 { b(e, l) }
fn on2(ghost A: Type, ghost B: Type, a: A, b: B, k: §(a: A, b: B) -> i64) -> i64 { k(a, b) }
fn sam(g: §(f: §(n: i64) -> i64) -> i64, b: §(x: §(f: §(n: i64) -> i64) -> i64, y: §(f: §(n: i64) -> i64) -> i64) -> i64) -> i64 { b(g, g) }
fn gtx(ghost T: Type, x: T, k: §(x: T) -> i64, b: §(x: T, k: §(x: T) -> i64) -> i64) -> i64 { b(x, k) }
";

/// What the two checkers say of each other apart, and what happens.
#[derive(Default, Debug)]
struct Counts {
    made: usize,
    /// The types were wrong, or the program is refused by another rule.
    other: usize,
    accepted: usize,
    /// Refused by both, and it does no harm.
    careful: usize,
    /// Refused, and it reads or frees a text that is gone.
    caught: usize,
    /// One refuses and the other does not.
    apart: usize,
    /// Of those that do harm with other lists, which the second checker has to refuse.
    damaged: usize,
}

/// With `VOW_WHY=1` what else was wrong with a program.
fn why(part: &str, e: &[vow_core::Diag]) {
    if std::env::var_os("VOW_WHY").is_some() {
        println!("{part}: {}: {} {:?}", e[0].code, e[0].message, e[0].span);
    }
}

#[derive(Clone)]
struct Base {
    globals: Globals,
    env: Env,
    second: Rechecker,
    /// What was declared last, as the kernel gives it.
    added: Vec<Decl>,
    /// The steps of the two checkers for all of these.
    steps: [u64; 2],
    /// The first of these of which one checker says that it is right, and the other one that it is not.
    apart: Option<String>,
}

impl Base {
    /// Declares `src`; what the two ownership checkers say about it, by their codes. `None` if something else is wrong.
    fn add(&mut self, file: u32, src: &str, builtin: bool) -> Option<[Option<String>; 2]> {
        let decls = parse_file(&mut self.globals, file, src, &ParseOptions { allow_builtin: builtin, visible: None })
            .map_err(|e| why("parse", &e))
            .ok()?;
        // A program that was refused for something else leaves what was found in it.
        self.env.take_ownership();
        let mut said = [None, None];
        self.added.clear();
        self.apart = None;
        self.steps = [0; 2];
        for d in &decls {
            let e = self.env.check_decl(d).map_err(|e| why("kernel", &e)).ok()?;
            self.added.push(e.clone());
            let first = self.env.take_ownership().first().map(|d| format!("{}: {}", d.code, d.message));
            let second = self.second.add(&e).err().and_then(|e| e.first().map(|d| format!("{}: {}", d.code, d.message)));
            self.steps = [self.steps[0] + self.env.steps(), self.steps[1] + self.second.steps()];
            if second.is_some() {
                let _ = self.second.assume(&e);
            }
            if first.is_none() != second.is_none() && self.apart.is_none() {
                self.apart = Some(format!("of `{}` the first says {first:?}, the second {second:?}", d.name()));
            }
            said = [said[0].take().or(first), said[1].take().or(second)];
        }
        Some(said)
    }

    fn decls(&self) -> HashMap<Name, Decl> {
        let mut all = HashMap::new();
        for d in self.env.decls() {
            if let Decl::Data(data) = d {
                all.extend(data.ctors.iter().map(|c| (format!("{}.{}", data.name, c.name).into(), d.clone())));
            }
            all.insert(d.name().clone(), d.clone());
        }
        all
    }
}

/// The library with what keeps functions, for both checkers.
fn base() -> Base {
    let mut b = Base {
        globals: Globals::with_builtins(),
        env: Env::new().with_ownership_aside(),
        second: Rechecker::new(),
        added: Vec::new(),
        steps: [0; 2],
        apart: None,
    };
    for (i, name) in (0..).zip(["builtins", "std", "eq", "vec", "fun", "chan", "option", "list"]) {
        let src = read(&repo().join(format!("std/{name}.vow")));
        assert_eq!(b.add(i, &src, true), Some([None, None]), "{name}");
    }
    b
}

fn number(name: &str, or: u64) -> u64 {
    std::env::var(name).ok().and_then(|n| n.parse().ok()).unwrap_or(or)
}

/// `want` random programs, each run and given to both checkers.
const DAMAGE: u32 = 7;

/// Says less in `all` than what is so, in one of some ways.
fn damage(all: &mut Vec<Limit>, way: u32, below: &mut dyn FnMut(usize) -> usize) {
    const DOES: [Does; 5] = [Does::Borrow, Does::Keep, Does::Lend, Does::Give, Does::Hand];
    match way {
        0 => return all.clear(),
        1 => return all.retain(|_| below(2) == 0),
        2 if !all.is_empty() => {
            all.remove(below(all.len()));
            return;
        }
        _ => {}
    }
    for l in all {
        if below(2) == 0 {
            continue;
        }
        match way {
            3 => l.with = Some(With::Type(below(3) as u32)),
            4 => l.with = Some(With::Also(below(3) as u32, Not { does: DOES[below(5)], at: Nth::ANY, of: Nth::ANY })),
            5 => (l.not.at.on, l.not.of.on) = (below(2) == 0, false),
            _ => l.not.does = DOES[below(5)],
        }
    }
}

fn try_programs(want: usize, seed: u64, keeps: bool, joins: bool) -> Counts {
    let (counts, wrong) = vow_kernel::with_big_stack(move || {
        let bases = [false, true].map(|procs| {
            let mut base = base();
            assert_eq!(base.add(8, &written(HEAD, procs), false), Some([None, None]));
            assert_eq!(base.add(9, &written(KEEPERS, procs), true), Some([None, None]));
            let all = base.decls();
            (base, all)
        });
        let mut maker =
            Maker { seed: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1, names: 0, parts: 0, keeps, deeper: 0, procs: false, joins, mild: false };
        let (mut counts, mut wrong) = (Counts::default(), Vec::new());
        let mut stat = std::collections::BTreeMap::new();
        while counts.made < want && wrong.len() < 5 {
            maker.procs = keeps && counts.made % 2 == 1;
            maker.deeper = number("VOW_DEEPER", counts.made as u64 / 2 % 3) as usize;
            let Some(src) = (if number("VOW_CHAIN", 0) == 1 { Some(maker.chain()) } else { maker.program() }) else { continue };
            let (base, all) = &bases[usize::from(maker.procs)];
            counts.made += 1;
            let mut b = base.clone();
            let Some([first, second]) = b.add(10, &src, false) else {
                counts.other += 1;
                if std::env::var_os("VOW_WHY").is_some() {
                    println!("SRC {}", src.replace('\n', " "));
                }
                continue;
            };
            let mut decls = all.clone();
            decls.extend(b.added.iter().map(|d| (d.name().clone(), d.clone())));
            let members = b.added.iter().filter(|d| matches!(d, Decl::Rec(_))).flat_map(|d| d.fns());
            decls.extend(members.map(|f| (f.name.clone(), Decl::Fn(f.clone()))));
            let freed = Run { decls: &decls, texts: Vec::new(), kept: Vec::new(), steps: 0 }.frees_too_early();
            let types = b.added.iter().flat_map(|d| d.fns()).any(|f| f.limits.iter().filter_map(|l| if let Some(With::Type(t)) = l.with { Some(t) } else { None }).collect::<std::collections::BTreeSet<_>>().len() > 1);
            let claimed = b.added.iter().flat_map(|d| d.fns()).any(|f| f.assumes.len() > 1);
            *stat.entry(("lists with two types", types, "assumes of two", claimed, "freed", freed, "refused", first.is_some())).or_insert(0usize) += 1;
            if let Some(i) = src.find("rec {\n") {
                let (head, rest) = src.split_at(i + 6);
                let end = rest.find("\n}").unwrap();
                let (two, tail) = rest.split_at(end);
                let (x, y) = two.split_once('\n').unwrap();
                let other = format!("{head}{y}\n{x}{tail}");
                let mut c = base.clone();
                let said = c.add(10, &other, false);
                let lists = |b: &Base| { let mut all: Vec<_> = b.added.iter().flat_map(|d| d.fns()).map(|f| (f.name.to_string(), format!("{:?}", f.limits.iter().map(|l| (l.param, l.not, l.with)).collect::<Vec<_>>()))).collect(); all.sort(); all };
                *stat.entry(("group turned", lists(&b) == lists(&c), "", false, "", false, "", false)).or_insert(0usize) += 1;
                if number("FREED_ONLY", 0) == 0 && lists(&b) != lists(&c) || number("FREED_ONLY", 0) == 0 && said.as_ref().map(|s| [s[0].is_some(), s[1].is_some()]) != Some([first.is_some(), second.is_some()]) { wrong.push(format!("another list in another order\n{:?}\n{:?}\n{src}", lists(&b), lists(&c))); }
            }
            // What is wrong stays so for the second checker, whatever the lists say.
            for way in 0..if freed { DAMAGE } else { 0 } {
                let mut second = base.second.clone();
                let refuses = b.added.iter().any(|d| {
                    let mut d = d.clone();
                    match &mut d {
                        Decl::Fn(f) => damage(&mut f.limits, way, &mut |n| maker.below(n)),
                        Decl::Rec(r) => std::iter::once(&mut r.first)
                            .chain(&mut r.rest)
                            .for_each(|f| damage(&mut f.limits, way, &mut |n| maker.below(n))),
                        _ => {}
                    }
                    second.add(&d).is_err()
                });
                counts.damaged += 1;
                if !refuses && number("FREED_ONLY", 0) == 0 {
                    wrong.push(format!("the second checker takes it with lists damaged in the way {way}\n{src}"));
                }
            }
            match (&first, &second) {
                (None, None) => counts.accepted += 1,
                (Some(_), Some(_)) if freed => counts.caught += 1,
                (Some(_), Some(_)) => counts.careful += 1,
                _ => counts.apart += 1,
            }
            if freed && (first.is_none() || second.is_none()) {
                wrong.push(format!("it uses what was freed: the first says {first:?}, the second {second:?}\n{src}"));
            } else if number("FREED_ONLY", 0) == 1 {
            } else if let Some(apart) = b.apart.take().or_else(|| first.clone().filter(|f| f.starts_with("E2549"))) {
                wrong.push(format!("{apart}\n{src}"));
            }
        }
        for (k, n) in &stat { println!("{n:6} {k:?}"); }
        (counts, wrong)
    });
    println!("{counts:?}");
    assert!(wrong.is_empty(), "{counts:?}\n\n{}", wrong.join("\n\n"));
    counts
}

#[test]
fn random() {
    try_programs(number("VOW_HIDDEN", 3_000) as usize, number("VOW_SEED", 1), true, number("VOW_JOINS", 1) == 1);
}
#[test]
fn dump() {
    vow_kernel::with_big_stack(|| {
        let mut b = base();
        let src = std::fs::read_to_string(std::env::var("FILE").unwrap()).unwrap();
        let procs = number("PROCS", 0) == 1;
        for (t, x) in [(HEAD, false), (KEEPERS, true)] { b.add(9, &written(t, procs), x); }
        println!("{:?}", b.add(10, &src, false));
        for d in &b.added { for f in d.fns() { println!("{} {:#?}", f.name, f.limits.iter().map(|l| format!("{} {:?} {:?}", l.param, l.not, l.with)).collect::<Vec<_>>()); } }
    });
}
