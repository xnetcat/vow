#![allow(dead_code, unused_imports, clippy::all)]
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
            Ty::Fun(a, b) | Ty::Two(a, b) => a.small() && b.small(),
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
            Ty::All(w, _) if w == v => self.clone(),
            Ty::All(w, b) => Ty::All(w.clone(), Rc::new(b.put(v, x))),
        }
    }

    fn show(&self) -> String {
        match self {
            Ty::Name(n) => n.clone(),
            Ty::Text(_) => "Str".into(),
            Ty::Two(a, b) => format!("Two({}, {})", a.show(), b.show()),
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
                            params.push(format!("ghost {v}: Type"));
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
    txs: Vec<(String, Ty)>,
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
        if passed && *goal == f() && !s.texts.is_empty() && !self.one_in(4) {
            let text = &s.texts[self.below(s.texts.len())];
            return Some(format!("fn(n: i64) => Str.len({text}) + n"));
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
            Ty::Name(_) | Ty::Text(_) => {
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
                let (s, params, rest, owned) = self.params(s, goal);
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

    /// One that makes a text and calls what it is given with things that may borrow that.
    fn caller(&mut self, s: &Scope, of: &[Ty]) -> Option<(String, Ty, String)> {
        let ps: Vec<Ty> = (0..2 + self.below(3)).map(|_| of[self.below(of.len())].clone()).collect();
        let body = ps.iter().rev().fold(name("i64"), |t, p| fun(p.clone(), t));
        let (mut ty, mut params, mut inner) = (name("i64"), Vec::new(), s.clone());
        let extra: Vec<Ty> = (0..self.below(3)).map(|_| of[self.below(of.len())].clone()).collect();
        let at = self.below(extra.len() + 1);
        let mut all = extra;
        all.insert(at, body.clone());
        let mut b = String::new();
        for (i, p) in all.iter().enumerate() {
            let x = self.fresh("x");
            if i == at { b.clone_from(&x); }
            params.push(format!("{x}: {}", p.show()));
            inner.vars.push((x, p.clone()));
        }
        for p in all.iter().rev() { ty = fun(p.clone(), ty); }
        let n = self.fresh("h");
        let text = self.fresh("s");
        inner.texts.push(text.clone());
        let call = (0..4).find_map(|_| self.call(&inner, &b, &body, &name("i64"), 3))?;
        Some((n.clone(), ty, format!("fn {n}({}) -> i64 {{ let {text} = Str.from_i64(1); let r = {call}; Str.drop({text}); r }}", params.join(", "))))
    }

    /// One that gives what it gets, and functions of its own, to such a one.
    fn user(&mut self, s: &Scope, of: &[Ty]) -> Option<(String, Ty, String)> {
        let all: Vec<Ty> = (0..1 + self.below(3)).map(|_| of[self.below(of.len())].clone()).collect();
        let (mut ty, mut params, mut inner) = (name("i64"), Vec::new(), s.clone());
        for p in &all {
            let x = self.fresh("x");
            params.push(format!("{x}: {}", p.show()));
            inner.vars.push((x, p.clone()));
        }
        for p in all.iter().rev() { ty = fun(p.clone(), ty); }
        let n = self.fresh("h");
        let at = self.below(self.txs.len()); let (x, t) = self.txs.get(at).cloned()?;
        let call = (0..4).find_map(|_| self.call(&inner, &x, &t, &name("i64"), 4))?;
        Some((n.clone(), ty, format!("fn {n}({}) -> i64 {{ {call} }}", params.join(", "))))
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
                Ty::All(v, b) => {
                    // Mostly what is wanted.
                    let given = match self.below(5) {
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
            let (k, n) = (to(f()), name("i64"));
            let kk = to(k.clone()); let a = name("A");
            let body = |ps: &[Ty]| ps.iter().rev().fold(name("i64"), |t, p| fun(p.clone(), t));
            let txs = [
                ("tx", to(body(&[f(), k.clone()]))),
                ("xt", to(body(&[k.clone(), n.clone(), f()]))),
                ("txk", to(body(&[kk.clone(), k.clone()]))),
                ("on", body(&[f(), k.clone(), body(&[f(), k.clone()])])),
                ("sam", body(&[k.clone(), body(&[k.clone(), k.clone()])])),
                ("tx3", to(body(&[f(), f(), k.clone()]))),
                ("gtx", of("A", body(&[a.clone(), to(a.clone()), body(&[a.clone(), to(a.clone())])]))),
            ];
            self.txs = Vec::new();
            for (x, ty) in txs {
                if self.one_in(2) {
                    self.txs.push((x.into(), ty.clone()));
                    common.vars.push((x.into(), ty));
                }
            }
            for _ in 0..1 + self.below(4 + 2 * self.deeper) {
                let made = match self.below(5) {
                    0 | 1 => self.caller(&common, &[f(), k.clone(), kk.clone(), n.clone(), fun(f(), k.clone()), body(&[f(), k.clone()])]),
                    2 | 3 => self.user(&common, &[f(), k.clone(), kk.clone(), body(&[f(), k.clone()]), body(&[k.clone(), n.clone(), f()]), body(&[k.clone(), k.clone()])]),
                    _ => self.helper(&common),
                };
                if let Some((x, ty, src)) = made {
                    self.txs.push((x.clone(), ty.clone()));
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

const TXS: &str = "fn tx(b: §(e: §(n: i64) -> i64, l: §(f: §(n: i64) -> i64) -> i64) -> i64) -> i64 { let s = Str.from_i64(5); let r = b(fn(n: i64) => Str.len(s) + n, stow); Str.drop(s); r }
fn xt(b: §(l: §(f: §(n: i64) -> i64) -> i64, m: i64, e: §(n: i64) -> i64) -> i64) -> i64 { let s = Str.from_i64(5); let r = b(stow, 1, fn(n: i64) => Str.len(s) + n); Str.drop(s); r }
fn txk(b: §(e: §(g: §(f: §(n: i64) -> i64) -> i64) -> i64, l: §(f: §(n: i64) -> i64) -> i64) -> i64) -> i64 { let s = Str.from_i64(5); let r = b(fn(g: §(f: §(n: i64) -> i64) -> i64) => g(fn(n: i64) => Str.len(s) + n), stow); Str.drop(s); r }
fn on(e: §(n: i64) -> i64, l: §(f: §(n: i64) -> i64) -> i64, b: §(e: §(n: i64) -> i64, l: §(f: §(n: i64) -> i64) -> i64) -> i64) -> i64 { b(e, l) }
fn sam(g: §(f: §(n: i64) -> i64) -> i64, b: §(x: §(f: §(n: i64) -> i64) -> i64, y: §(f: §(n: i64) -> i64) -> i64) -> i64) -> i64 { b(g, g) }
fn tx3(b: §(e: §(n: i64) -> i64, x: §(n: i64) -> i64, l: §(f: §(n: i64) -> i64) -> i64) -> i64) -> i64 { let s = Str.from_i64(5); let r = b(fn(n: i64) => Str.len(s) + n, fn(n: i64) => n, stow); Str.drop(s); r }
fn gtx(ghost T: Type, x: T, k: §(x: T) -> i64, b: §(x: T, k: §(x: T) -> i64) -> i64) -> i64 { b(x, k) }
";

const HEAD: &str = "λ FF(b: Bool) -> Type { if b { §(n: i64) -> i64 } else { i64 } }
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
}

impl Base {
    /// Declares `src`; what the two ownership checkers say about it, by their codes. `None` if something else is wrong.
    fn add(&mut self, file: u32, src: &str, builtin: bool) -> Option<[Option<String>; 2]> {
        let decls = parse_file(&mut self.globals, file, src, &ParseOptions { allow_builtin: builtin, visible: None })
            .map_err(|e| why("parse", &e))
            .ok()?;
        let mut said = [None, None];
        self.added.clear();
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
const DAMAGE: u32 = 13;

/// Says less in `all` than what is so, in one of some ways.
fn damage(all: &mut Vec<Limit>, way: u32, below: &mut dyn FnMut(usize) -> usize) {
    const DOES: [Does; 5] = [Does::Borrow, Does::Keep, Does::Lend, Does::Give, Does::Hand];
    match way {
        0 => return all.clear(),
        1 => return all.retain(|_| below(2) == 0),
        7 => {
            let hand = |l: &Limit| l.not.does == Does::Hand || matches!(l.with, Some(With::Also(_, n)) if n.does == Does::Hand);
            let n = all.iter().filter(|l| hand(l)).count();
            if n > 0 {
                let (k, mut i) = (below(n), 0);
                all.retain(|l| { let h = hand(l); i += usize::from(h); !(h && i == k + 1) });
            }
            return;
        }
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
            8 => {
                if l.not.does == Does::Hand { std::mem::swap(&mut l.not.at, &mut l.not.of); }
                if let Some(With::Also(_, n)) = &mut l.with { if n.does == Does::Hand { std::mem::swap(&mut n.at, &mut n.of); } }
            }
            9 => if let Some(With::Also(_, n)) = &mut l.with { (n.at.on, n.of.on) = (false, false); },
            10 => if let Some(With::Also(k, _)) = &mut l.with { *k = below(4) as u32; },
            11 => if l.not.does == Does::Hand { if below(2) == 0 { l.not.at.n = below(3) as u32 } else { l.not.of.n = below(3) as u32 } },
            12 => if l.with.is_none() { l.with = Some(With::Also(below(4) as u32, Not { does: DOES[below(5)], at: Nth { n: below(3) as u32, on: false }, of: Nth { n: below(3) as u32, on: false } })); },
            5 => (l.not.at.on, l.not.of.on) = (below(2) == 0, false),
            _ => l.not.does = DOES[below(5)],
        }
    }
}

fn try_programs(want: usize, seed: u64, keeps: bool) -> Counts {
    let (counts, wrong) = vow_kernel::with_big_stack(move || {
        let bases = [false, true].map(|procs| {
            let mut base = base();
            assert_eq!(base.add(8, &written(HEAD, procs), false), Some([None, None]));
            assert_eq!(base.add(9, &written(KEEPERS, procs), true), Some([None, None]));
            assert_eq!(base.add(9, &written(TXS, procs), false), Some([None, None]));
            let all = base.decls();
            (base, all)
        });
        let mut maker = Maker { seed: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1, names: 0, parts: 0, keeps, deeper: 0, procs: false, txs: Vec::new() };
        let (mut counts, mut wrong) = (Counts::default(), Vec::new());
        let mut stat = std::collections::BTreeMap::new();
        while counts.made < want && wrong.len() < 5 {
            maker.procs = keeps && counts.made % 2 == 1;
            maker.deeper = number("VOW_DEEPER", counts.made as u64 / 2 % 3) as usize;
            let Some(src) = maker.program() else { continue };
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
            let freed = Run { decls: &decls, texts: Vec::new(), kept: Vec::new(), steps: 0 }.frees_too_early();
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
                if !refuses {
                    wrong.push(format!("the second checker takes it with lists damaged in the way {way}\n{src}"));
                }
            }
            let hands = b.added.iter().flat_map(|d| d.fns()).flat_map(|f| f.limits.iter()).filter(|l| l.not.does == Does::Hand || matches!(l.with, Some(With::Also(_, n)) if n.does == Does::Hand)).count();
            *stat.entry(("with hand", hands > 0, freed, first.is_none())).or_insert(0usize) += 1;
            if first.is_none() && second.is_none() {
                let mut second = base.second.clone();
                for d in &b.added {
                    if let Decl::Fn(f) = d {
                        if f.assumes.is_empty() {
                            for j in 0..f.limits.len() {
                                let mut g = f.clone();
                                let gone = g.limits.remove(j);
                                let needed = second.clone().add(&Decl::Fn(g)).is_err();
                                *stat.entry((if gone.not.does == Does::Hand || matches!(gone.with, Some(With::Also(_, n)) if n.does == Does::Hand) { "entry hand" } else { "entry" }, needed, false, true)).or_insert(0) += 1;
                                if !needed && number("LOOSE", 0) > 0 { println!("LOOSE {gone:?}\n{src}\n"); }
                            }
                        }
                    }
                    let _ = second.add(d);
                }
            }
            if !freed && first.is_some() && src.len() < number("SHORT", 0) as usize { println!("CAREFUL {first:?}\n{src}\n"); }
            match (&first, &second) {
                (None, None) => counts.accepted += 1,
                (Some(_), Some(_)) if freed => counts.caught += 1,
                (Some(_), Some(_)) => counts.careful += 1,
                _ => counts.apart += 1,
            }
            if freed && (first.is_none() || second.is_none()) {
                wrong.push(format!("it uses what was freed: the first says {first:?}, the second {second:?}\n{src}"));
            } else if first.is_none() != second.is_none() || first.as_ref().is_some_and(|f| f.starts_with("E2549")) {
                wrong.push(format!("the first says {first:?}, the second {second:?}\n{src}"));
            }
        }
        println!("{stat:?}");
        (counts, wrong)
    });
    println!("{counts:?}");
    assert!(wrong.is_empty(), "{counts:?}\n\n{}", wrong.join("\n\n"));
    counts
}

#[test]
fn random() {
    try_programs(number("VOW_HIDDEN", 3_000) as usize, number("VOW_SEED", 1), number("VOW_KEEPS", 1) == 1);
}
#[test]
fn dump() {
    vow_kernel::with_big_stack(|| {
        let mut b = base();
        let src = std::fs::read_to_string(std::env::var("FILE").unwrap()).unwrap();
        let procs = number("PROCS", 0) == 1;
        for (t, x) in [(HEAD, false), (KEEPERS, true), (TXS, false)] { b.add(9, &written(t, procs), x); }
        println!("{:?}", b.add(10, &src, false));
        for d in &b.added { for f in d.fns() { println!("{} {:#?}", f.name, f.limits.iter().map(|l| format!("{} {:?} {:?}", l.param, l.not, l.with)).collect::<Vec<_>>()); } }
    });
}

/// `compile` is set behind the back of the kernel: the second checker has to find by itself whose list says more.
#[test]
fn compiled() {
    vow_kernel::with_big_stack(|| {
        let base = { let mut b = base(); b.add(9, &written(HEAD, false), false); b.add(9, &written(KEEPERS, false), true); b };
        let ty = "(b: (x: (f: (n: i64) -> i64) -> i64, y: (f: (n: i64) -> i64) -> i64) -> i64)";
        let (l, c) = ("fn(g: (n: i64) -> i64) => g(1) + Str.len(s)", "fn(g: (n: i64) -> i64) => g(1)");
        let call = |x: &str, y: &str| format!("b({x}, {y})");
        let all = [call(c, c), call(l, "stow"), call("stow", l), call("stow", c), call(l, c), format!("{} + {}", call(l, c), call(c, "stow")), format!("{} + {}", call("stow", c), call(c, l)),
            format!("{} + {} + {} + {}", call(l, c), call(c, "stow"), call("stow", c), call(c, l))];
        for (i, a) in all.iter().enumerate() {
            let mut line = String::new();
            for (j, z) in all.iter().enumerate() {
                let f = |n: &str, e: &str| format!("fn {n}{ty} -> i64 {{ let s = Str.from_i64(5); let r = {e}; Str.drop(s); 1 }}\n");
                let src = f("fa", a) + &f("fb", z) + &format!("fn sm{ty} -> Eq(i64, fa(b), fb(b)) {{ refl(i64, 1) }}");
                let mut b = base.clone();
                let said = b.add(10, &src, false);
                assert!(matches!(&said, Some([None, None])), "{said:?} {src}");
                let mut second = base.second.clone();
                for d in &b.added[..2] { second.add(d).unwrap(); }
                let Decl::Fn(mut g) = b.added[2].clone() else { panic!() };
                g.compile = true;
                let sec = second.add(&Decl::Fn(g)).err().map(|e| e[0].code);
                let first = base.clone().add(10, &src.replace("fn sm", "compile fn sm"), false);
                let first = if first.is_none() { "no" } else { "ok" };
                line += &format!("{first}/{} ", sec.unwrap_or("ok"));
            }
            println!("{i}: {line}");
        }
    });
}
