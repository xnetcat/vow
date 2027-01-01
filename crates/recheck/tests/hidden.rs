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
            let mut lent = None;
            let with = match with {
                Kept::Number => Value::Int(1),
                Kept::Lent => {
                    lent = Some(self.texts.len());
                    self.texts.push(true);
                    Value::Named("view".into(), vec![Value::Text(self.texts.len() - 1)])
                }
                Kept::Value(v) => v,
            };
            said = self.apply(f, with).err();
            // One that was lent is gone after the call.
            if let Some(text) = lent {
                self.texts[text] = false;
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
    /// Whether the program is about functions that get one that borrows and one that keeps, and about what does something in any case and also
    /// under a condition.
    joins: bool,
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
                let before = s.vars.len();
                let (s, params, rest, owned) = self.params(s, goal);
                if let (true, true, Some((x, ty))) = (self.joins && self.one_in(2), rest == name("i64"), s.vars.get(before)) {
                    if matches!(ty, Ty::Fun(..)) {
                        if let Some(body) = self.twice(&s, x, ty) {
                            return Some(format!("fn({}) => {{ {}{body} }}", params.join(", "), owned.concat()));
                        }
                    }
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
fn tx(b: §(e: §(n: i64) -> i64, l: §(f: §(n: i64) -> i64) -> i64) -> i64) -> i64 { let s = Str.from_i64(5); let r = b(fn(n: i64) => Str.len(s) + n, stow); Str.drop(s); r }
fn xt(b: §(l: §(f: §(n: i64) -> i64) -> i64, m: i64, e: §(n: i64) -> i64) -> i64) -> i64 { let s = Str.from_i64(5); let r = b(stow, 1, fn(n: i64) => Str.len(s) + n); Str.drop(s); r }
fn txk(b: §(e: §(g: §(f: §(n: i64) -> i64) -> i64) -> i64, l: §(f: §(n: i64) -> i64) -> i64) -> i64) -> i64 {
  let s = Str.from_i64(5); let r = b(fn(g: §(f: §(n: i64) -> i64) -> i64) => g(fn(n: i64) => Str.len(s) + n), stow); Str.drop(s); r }
fn on(e: §(n: i64) -> i64, l: §(f: §(n: i64) -> i64) -> i64, b: §(e: §(n: i64) -> i64, l: §(f: §(n: i64) -> i64) -> i64) -> i64) -> i64 { b(e, l) }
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
            Maker { seed: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1, names: 0, parts: 0, keeps, deeper: 0, procs: false, joins };
        let (mut counts, mut wrong) = (Counts::default(), Vec::new());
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
            let members = b.added.iter().filter(|d| matches!(d, Decl::Rec(_))).flat_map(|d| d.fns());
            decls.extend(members.map(|f| (f.name.clone(), Decl::Fn(f.clone()))));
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
            match (&first, &second) {
                (None, None) => counts.accepted += 1,
                (Some(_), Some(_)) if freed => counts.caught += 1,
                (Some(_), Some(_)) => counts.careful += 1,
                _ => counts.apart += 1,
            }
            if freed && (first.is_none() || second.is_none()) {
                wrong.push(format!("it uses what was freed: the first says {first:?}, the second {second:?}\n{src}"));
            } else if let Some(apart) = b.apart.take().or_else(|| first.clone().filter(|f| f.starts_with("E2549"))) {
                wrong.push(format!("{apart}\n{src}"));
            }
        }
        (counts, wrong)
    });
    println!("{counts:?}");
    assert!(wrong.is_empty(), "{counts:?}\n\n{}", wrong.join("\n\n"));
    assert!(counts.accepted > want / 20 && counts.caught > want / 100, "too few of a kind: {counts:?}");
    counts
}

#[test]
fn no_program_that_is_accepted_uses_what_was_freed() {
    try_programs(number("VOW_HIDDEN", 3_000) as usize, number("VOW_SEED", 1), false, false);
}

/// The same with functions that are kept, for which the program is wrong if they borrow.
#[test]
fn no_program_that_is_accepted_keeps_what_borrows() {
    try_programs(number("VOW_HIDDEN", 3_000) as usize, number("VOW_SEED", 1), true, false);
}

/// The same with functions that get one that borrows and one that keeps, and with such that do something in any case and also if another one does.
#[test]
fn no_program_that_is_accepted_brings_them_together() {
    try_programs(number("VOW_HIDDEN", 3_000) as usize, number("VOW_SEED", 1), true, true);
}

// ----- single programs --------------------------------------------------------------------

/// The cases of hidden.txt: each with its group, whether both refuse it, whether its neighbour is right, its name and the program.
fn cases() -> Vec<(String, bool, bool, String)> {
    let mut all = Vec::new();
    for group in include_str!("hidden.txt").split("#### ").skip(2) {
        let (head, cases) = group.split_once("//// ").expect("a case");
        let (title, head) = head.split_once('\n').expect("a line");
        for case in cases.split("//// ") {
            let (name, body) = case.split_once('\n').expect("a line");
            let refused = name.starts_with("refused");
            assert!(refused || name.starts_with("ok "), "{name}");
            all.push((format!("{title}: {name}"), refused, refused && !name.starts_with("refused: alone "), format!("{head}{body}")));
        }
    }
    all
}

/// The function that borrows is the only thing that is wrong in them: with one that borrows nothing both checkers accept the same program.
#[test]
fn programs_that_hide_a_function() {
    let wrong = vow_kernel::with_big_stack(|| {
        let base = base();
        let mut wrong = Vec::new();
        for (name, refused, near, src) in cases() {
            let said = base.clone().add(9, &with_functions(&src), false);
            if !matches!((&said, refused), (Some([None, None]), false) | (Some([Some(_), Some(_)]), true))
                || format!("{said:?}").contains("E2549")
            {
                wrong.push(format!("{name}: {said:?}"));
            }
            if near {
                let said = base.clone().add(9, &with_functions(&src.replace("$L", "fn(n: i64) => n")), false);
                if said != Some([None, None]) {
                    wrong.push(format!("{name}, with a function that borrows nothing: {said:?}"));
                }
            }
        }
        wrong
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The second checker believes none of what the kernel writes down: a body that assumes more than its declaration says is refused.
#[test]
fn what_a_body_assumes_cannot_be_left_out() {
    let (tried, wrong) = vow_kernel::with_big_stack(|| {
        let base = base();
        let (mut tried, mut wrong) = (0, Vec::new());
        for (name, _, _, src) in cases() {
            let mut b = base.clone();
            if b.add(9, &with_functions(&src), false).is_none() {
                continue;
            }
            let mut second = base.second.clone();
            for d in &b.added {
                let marks: Vec<usize> = d.fns().map(|f| f.assumes.len()).collect();
                for (i, j) in marks.iter().enumerate().flat_map(|(i, n)| (0..*n).map(move |j| (i, j))) {
                    let with = |change: &dyn Fn(&mut Vec<Assumed>)| {
                        let mut d = d.clone();
                        match &mut d {
                            Decl::Fn(f) => change(&mut f.assumes),
                            Decl::Rec(r) if i == 0 => change(&mut r.first.assumes),
                            Decl::Rec(r) => change(&mut r.rest[i - 1].assumes),
                            _ => unreachable!(),
                        }
                        second.clone().add(&d).is_err_and(|e| e[0].code == "E4107")
                    };
                    let less = with(&|a| _ = a.remove(j));
                    let weaker =
                        with(&|a| a[j].what = NoFunction::Itself) || d.fns().nth(i).expect("there").assumes[j].what == NoFunction::Itself;
                    tried += 1;
                    if !less || !weaker {
                        wrong.push(format!("{name}: `{}`, {j}: {less} {weaker}", d.name()));
                    }
                }
                let _ = second.assume(d);
            }
        }
        (tried, wrong)
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(tried > 50, "{tried}");
}

/// Nor what it writes down of the functions that may not be given: a list that says less than the body needs is refused.
#[test]
fn what_a_body_keeps_cannot_be_left_out() {
    let (tried, wrong) = vow_kernel::with_big_stack(|| {
        let base = base();
        let (mut tried, mut wrong) = (0, Vec::new());
        // Where something is so in any case and also under a condition, two entries can be for three conditions, and one of them is enough.
        for (name, _, _, src) in cases().into_iter().filter(|c| !c.0.contains("in any case")) {
            let mut b = base.clone();
            if b.add(9, &with_functions(&src), false).is_none() {
                continue;
            }
            let mut second = base.second.clone();
            for d in &b.added {
                let lists: Vec<Vec<Limit>> = d.fns().map(|f| f.limits.clone()).collect();
                // One that is refused anyway says nothing here. And where a type is assumed to be none of functions, what is said for the case
                // that it is one can be left out.
                let counts = second.clone().add(d).is_ok() && d.fns().all(|f| f.assumes.is_empty());
                for (i, j) in lists.iter().enumerate().flat_map(|(i, l)| (0..l.len()).map(move |j| (i, j))) {
                    let with = |change: &dyn Fn(&mut Vec<Limit>)| {
                        let mut d = d.clone();
                        match &mut d {
                            Decl::Fn(f) => change(&mut f.limits),
                            Decl::Rec(r) if i == 0 => change(&mut r.first.limits),
                            Decl::Rec(r) => change(&mut r.rest[i - 1].limits),
                            _ => unreachable!(),
                        }
                        second.clone().add(&d).is_err_and(|e| e[0].code == "E4107")
                    };
                    // Left out, of another parameter, of less parameters of what is given, and only under a condition.
                    let mut said = vec![with(&|l| _ = l.remove(j)), with(&|l| l[j].param += 1)];
                    if let (Nth { n, on: true }, true) = (lists[i][j].not.at, lists[i][j].not != Not::BORROW) {
                        said.push(with(&|l| l[j].not.at.n = n + 1));
                    }
                    if lists[i][j].with.is_none() {
                        said.push(with(&|l| l[j].with = Some(With::Type(99))));
                    }
                    tried += usize::from(counts);
                    if counts && said.contains(&false) {
                        wrong.push(format!("{name}: `{}`, {:?}: {said:?}", d.name(), lists[i][j]));
                    }
                }
                let _ = second.assume(d);
            }
        }
        (tried, wrong)
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(tried > 100, "{tried}");
}

/// Builtins that have a result of a type which they do not know, and give a part of what they were given: with a function for that type it
/// could hold another argument. Whoever calls one with a `T` is asked for it, as it is where a parameter is called.
const COMPUTED: [&str; 2] = ["fun.call", "fun.run"];
/// The same, and the result is an element that was put in before. A function that borrows is refused there, so an element holds nothing.
const ELEMENTS: [&str; 3] = ["Array.get", "arc.at", "vec.at"];
/// Those that are given a function at run time. The first two keep it, and only `fun.call` and `fun.run` give back what it gives. `task.threads`
/// gives a number.
const TAKES: [&str; 3] = ["fun.new", "fun.once", "task.threads"];
/// Those that could be given a function, as what they take or as a `T`, and do not keep it. `fun.call` and `fun.run` give it to a function that
/// was stored, which keeps nothing. `task.threads` waits for its threads. All others keep it, for both checkers.
const CALLS: [&str; 3] = ["fun.call", "fun.run", "task.threads"];

/// The declarations of the modules of the library that have builtins, in order, as far as the builtins need them.
fn with_all_builtins() -> Base {
    fn visit(name: &str, order: &mut Vec<(String, String)>) {
        if order.iter().any(|(n, _)| n == name) {
            return;
        }
        let src = read(&repo().join(format!("std/{name}.vow")));
        assert!(!src.is_empty(), "{name}");
        for line in src.lines() {
            if let Some(of) = line.strip_prefix("import \"std/").and_then(|l| l.split_once(".vow")) {
                visit(of.0, order);
            }
        }
        order.push((name.into(), src));
    }
    let mut order = Vec::new();
    ["builtins", "std", "operators"].iter().for_each(|m| visit(m, &mut order));
    let files = vow_files(&repo().join("std"));
    for file in files.iter().filter(|f| read(f).lines().any(|l| l.starts_with("builtin "))) {
        let name = file.strip_prefix(repo().join("std")).expect("in std").with_extension("");
        visit(&name.to_string_lossy().replace('\\', "/"), &mut order);
    }
    let mut globals = Globals::with_builtins();
    let parsed: Vec<Decl> = (0..)
        .zip(&order)
        .flat_map(|(i, (name, src))| {
            parse_file(&mut globals, i, src, &ParseOptions { allow_builtin: true, visible: None })
                .unwrap_or_else(|d| panic!("{name}: {d:?}"))
        })
        .collect();
    // A name that is written in a declaration is that of one before it.
    let mut wanted = std::collections::HashSet::new();
    let mut needed: Vec<Decl> = Vec::new();
    for d in parsed.into_iter().rev() {
        let given = matches!(d, Decl::Extern(_) | Decl::TypeConst(_) | Decl::Data(_));
        if given || vow_core::later::brings(&d).iter().any(|n| wanted.contains(&n.to_string())) {
            let text = format!("{d:?}");
            wanted.extend(text.split("Global { name: \"").skip(1).map(|t| t.split('"').next().unwrap_or_default().to_string()));
            needed.push(d);
        }
    }
    let mut b = Base { globals, env: Env::new(), second: Rechecker::new(), added: Vec::new(), steps: [0; 2], apart: None };
    for d in needed.iter().rev() {
        let d = b.env.check_decl(d).unwrap_or_else(|e| panic!("{}: {e:?}", d.name()));
        b.second.assume(&d).unwrap_or_else(|e| panic!("{}: {e:?}", d.name()));
    }
    b
}

fn vow_files(dir: &std::path::Path) -> Vec<std::path::PathBuf> {
    let mut all = Vec::new();
    for e in std::fs::read_dir(dir).expect("a folder").flatten() {
        let p = e.path();
        if p.is_dir() {
            all.extend(vow_files(&p));
        } else if p.extension().is_some_and(|x| x == "vow") {
            all.push(p);
        }
    }
    all.sort();
    all
}

/// What a type is made with: a variable, a global, or an arrow.
fn head(t: &TermRef) -> TermRef {
    match &**t {
        Term::App { fun, .. } => head(fun),
        _ => t.clone(),
    }
}

/// All builtins of the library. A builtin has no body that was checked, so neither checker trusts one that is in no list of its own. A new one
/// that gives a `T` fails here until somebody has looked at what it does.
#[test]
fn what_is_known_of_each_builtin() {
    let (number, asked, gives, takes, calls) = vow_kernel::with_big_stack(|| {
        let b = with_all_builtins();
        let (mut asked, mut gives, mut takes, mut calls) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let decls = b.env.decls();
        let builtins: Vec<_> = decls.iter().filter_map(|d| if let Decl::Extern(e) = d { Some(e) } else { None }).collect();
        for e in &builtins {
            let name = e.name.to_string();
            if matches!(&*head(&e.ret), Term::Var { .. }) {
                gives.push(name.clone());
            }
            let function = |t: &TermRef| match &*head(t) {
                Term::Global { name, .. } => **name == *vow_core::builtins::PROC,
                h => matches!(h, Term::Pi { .. }),
            };
            if e.params.iter().any(|p| p.mult != Mult::Ghost && function(&p.ty)) {
                takes.push(name.clone());
            }
            // A declaration that only calls it assumes of its own types what the builtin may not be called with.
            let (span, n) = (e.span, u32::try_from(e.params.len()).expect("few"));
            let body = (0..n).fold(Rc::new(Term::Global { name: e.name.clone(), span }), |fun, i| {
                Rc::new(Term::App { fun, arg: Rc::new(Term::Var { idx: n - 1 - i, span }), span })
            });
            let caller = vow_core::FnDecl {
                kind: e.kind,
                name: "calls.it".into(),
                params: e.params.clone(),
                ret: e.ret.clone(),
                lends: e.lends.clone(),
                body,
                export: false,
                compile: false,
                constant: false,
                decreases: None,
                ends: vow_core::Ends::Unsaid,
                member: None,
                assumes: Vec::new(),
                limits: Vec::new(),
                span,
            };
            let d = b.env.clone().check_decl(&Decl::Fn(caller)).unwrap_or_else(|d| panic!("{name}: {d:?}"));
            b.second.clone().add(&d).unwrap_or_else(|d| panic!("{name}: {d:?}"));
            let Decl::Fn(mut f) = d else { unreachable!() };
            // Each parameter that could be a function may not be one that borrows, if the builtin keeps it.
            let could = |p: &vow_core::Param| p.mult != Mult::Ghost && matches!(&*head(&p.ty), Term::Var { .. } | Term::Pi { .. });
            let kept = |i: usize| f.limits.iter().any(|l| l.param as usize == i && l.not == Not::BORROW && l.with.is_none());
            let could: Vec<usize> = e.params.iter().enumerate().filter(|(_, p)| could(p)).map(|(i, _)| i).collect();
            if !could.iter().all(|i| kept(*i)) {
                assert!(!could.iter().any(|i| kept(*i)), "{name}: some of them");
                calls.push(name.clone());
            } else if !could.is_empty() {
                let mut f = f.clone();
                f.limits.clear();
                let second = b.second.clone().add(&Decl::Fn(f));
                assert!(second.is_err_and(|e| e[0].code == "E4107"), "{name}: the second checker does not know that it keeps them");
            }
            if f.assumes.is_empty() {
                continue;
            }
            assert!(f.assumes.iter().all(|a| a.what == NoFunction::Itself), "{name}");
            asked.push(name.clone());
            f.assumes.clear();
            let second = b.second.clone().add(&Decl::Fn(f));
            assert!(second.is_err_and(|e| e[0].code == "E4107"), "{name}: the second checker believes it");
        }
        (builtins.len(), asked, gives, takes, calls)
    });
    let sorted = |mut all: Vec<String>| {
        all.sort();
        all
    };
    assert!(number > 400, "{number}");
    assert_eq!(sorted(asked), COMPUTED);
    assert_eq!(sorted(gives), sorted([&COMPUTED[..], &ELEMENTS].concat().iter().map(|s| (*s).to_string()).collect()));
    assert_eq!(sorted(takes), TAKES);
    assert_eq!(sorted(calls), CALLS);
}

/// Types that are big when they are written out, given to code that assumes something of them. The steps are those of the kernel and of the
/// second checker, for all declarations together.
#[test]
fn a_big_type_costs_no_more_than_its_declarations() {
    let num = |n: usize, one: &dyn Fn(usize) -> String| (0..n).map(one).collect::<Vec<_>>();
    let keep = "type Box(T: Type) { box(x: T) } type Two(A: Type, B: Type) { two(a: A, b: B) } \
                fn g(ghost T: Type, k: (f: $F) -> T, use: (r: T) -> i64) -> i64 $<k($L); T; use(r)>$";
    let run = |ps: &str, t: &str| format!("fn run({ps}k: (f: $F) -> {t}, use: (r: {t}) -> i64) -> i64 {{ g({t}, k, use) }}");
    // Each has all the others twice, or `n` times with one parameter less.
    let twice = |n: usize, last: &str, t: &str| {
        let all = num(n, &|i| format!("type D{}(T: Type) {{ d(a: D{i}(T), b: D{i}(Box(T))) }}", i + 1)).join(" ");
        format!("type D0(T: Type) {{ d(f: {last}, x: T) }} {all} {}", run("", &format!("D{n}({t})")))
    };
    let fewer = |n: usize, t: &str| {
        let ps = num(n, &|i| format!("A{i}: Type")).join(", ");
        let one = |i: usize| {
            let fields =
                num(n, &|j| format!("f{j}: E{i}({})", num(n, &|q| if q == j { "i64".into() } else { format!("A{q}") }).join(", ")));
            format!("type E{}({ps}) {{ e({}) }}", i + 1, fields.join(", "))
        };
        format!(
            "type E0({ps}) {{ e(x: A0) }} {} {}",
            num(n, &one).join(" "),
            run("", &format!("E{n}({})", num(n, &|_| t.into()).join(", ")))
        )
    };
    let numbers = |n: usize| {
        let all = num(n, &|i| format!("type N{}(n: i64) {{ d(a: N{i}(n + 1), b: N{i}(n + 2)) }}", i + 1)).join(" ");
        format!(
            "fn G(n: i64) -> Type {{ if n == 1000 {{ $F }} else {{ i64 }} }} type N0(n: i64) {{ d(x: G(n)) }} {all} {}",
            run("", &format!("N{n}(1)"))
        )
    };
    let choices = |n: usize| {
        let all =
            num(n, &|i| format!("fn M{}(b: (i: i64) -> Bool) -> Type {{ if b({i}) {{ M{i}(b) }} else {{ Two(M{i}(b), i64) }} }}", i + 1))
                .join(" ");
        format!("fn M0(b: (i: i64) -> Bool) -> Type {{ i64 }} {all} {}", run("b: (i: i64) -> Bool, ", &format!("M{n}(b)")))
    };
    let cases = [
        ("ok", twice(40, "i64", "i64"), 10_000),
        ("E4107", twice(40, "i64", "$F"), 10_000),
        ("E4107", twice(40, "$F", "i64"), 10_000),
        ("ok", fewer(12, "i64"), 60_000),
        ("E4107", fewer(12, "$F"), 60_000),
        ("ok", choices(8), 10_000),
        // Nobody writes one like this, and it has more parts than are looked at.
        ("E4107", choices(40), 100_000),
        ("E4107", numbers(40), 120_000),
    ];
    let wrong = vow_kernel::with_big_stack(move || {
        let base = base();
        let mut wrong = Vec::new();
        for (i, (want, src, most)) in cases.iter().enumerate() {
            let mut b = base.clone();
            let said = b.add(9, &with_functions(&format!("{keep} {src}")), false).expect("well typed");
            let steps = b.steps;
            if said.iter().any(|s| s.is_some() != (*want != "ok")) || steps.iter().any(|s| s > most) {
                wrong.push(format!("{i}: {steps:?} {said:?}"));
            }
        }
        wrong
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A proc is given many functions and hands all of them on at once, so that each could get to each other one. The list stays about as long as the
/// declaration, and behind a number of them it makes no difference between them.
#[test]
fn a_list_grows_no_faster_than_its_declaration() {
    let lengths = vow_kernel::with_big_stack(|| {
        let base = base();
        [40, 80, 160, 320].map(|n| {
            let all = |one: &dyn Fn(usize) -> String| (0..n).map(one).collect::<Vec<_>>().join(", ");
            let params = all(&|i| format!("f{i}: proc(h: $F) -> i64"));
            let src = format!("proc a({params}, k: proc({params}) -> i64) -> i64 {{ k({}) }}", all(&|i| format!("f{i}")));
            let mut b = base.clone();
            assert_eq!(b.add(9, &with_functions(&src), false), Some([None, None]));
            b.added.iter().flat_map(|d| d.fns()).map(|f| f.limits.len()).sum::<usize>()
        })
    });
    assert!(lengths[3] <= 320 * 4 * 65 && lengths[3] < lengths[2] * 3, "{lengths:?}");
}

/// The least list does not depend on what the body does first, nor on which member of a group stands first.
#[test]
fn the_list_is_the_same_in_every_order() {
    let keep = "fn keep(f: $F) -> i64 { let v = vec.push(vec.new($F), f); let n = vec.len(v); vec.drop(v); n }";
    let h = |body: &str| {
        format!("fn h(x: $F, b: (e: $F, l: (f: $F) -> i64) -> i64, k: (f: $F) -> i64, j: (f: $F) -> i64) -> i64 {{ b(x, fn(f: $F) => {body}) }}")
    };
    let one = |a: &str, b: &str| {
        format!("proc {a}(n: i64, x: $F, b: proc(e: $F, l: $K) -> i64, k: $K) -> i64 {{ if n <= 0 {{ {b} }} else {{ b(x, proc(f: $F) => {{ let r = k(f); r + q(n, f, k) }}) }} }}")
    };
    let q = "proc q(n: i64, f: $F, k: $K) -> i64 { let r = keep(f); if n <= 0 { r } else { let g = p(n - 1, f, proc(e: $F, l: $K) => l(e), k); r + g } }";
    let p = one("p", "b(x, keep)");
    let groups = [
        [h("keep(f) + k(f) + j(f)"), h("k(f) + keep(f) + j(f)"), h("j(f) + k(f) + keep(f)")].to_vec(),
        [format!("rec {{\n{p}\n{q}\n}}"), format!("rec {{\n{q}\n{p}\n}}")].to_vec(),
    ];
    let lists = vow_kernel::with_big_stack(move || {
        let mut base = base();
        assert_eq!(base.add(9, &with_functions(keep), false), Some([None, None]));
        groups.map(|all| {
            let list = |src: &String| {
                let mut b = base.clone();
                assert_eq!(b.add(10, &with_functions(src), false), Some([None, None]), "{src}");
                let fns = b.added.iter().flat_map(|d| d.fns());
                let mut lists: Vec<_> = fns
                    .map(|f| {
                        (f.name.to_string(), f.limits.iter().map(|l| format!("{} {:?} {:?}", l.param, l.not, l.with)).collect::<Vec<_>>())
                    })
                    .collect();
                lists.sort();
                lists
            };
            all.iter().map(list).collect::<Vec<_>>()
        })
    });
    for all in lists {
        assert!(all[0].iter().all(|f| !f.1.is_empty()) && all.iter().all(|l| *l == all[0]), "{all:#?}");
    }
}

/// Programs of a few KB in which much could meet: many functions that take many functions are all given to one, and what comes out is given
/// on, many times. Each pair counts, in both checkers, and none is looked at again and again.
#[test]
fn what_could_meet_is_not_gone_through_in_pairs() {
    let (p, calls) = (20, 200);
    let list = |one: &dyn Fn(usize) -> String| (0..p).map(one).collect::<Vec<_>>().join(", ");
    let sum = |one: &dyn Fn(usize) -> String| (0..calls).map(one).collect::<Vec<_>>().join(" + ");
    let ty = format!("({}) -> i64", list(&|j| format!("a{j}: (f: $F) -> i64")));
    let t = "(k: (f: $F) -> i64, g: $F) -> i64";
    let given = list(&|i| format!("b{i}: {ty}"));
    let own = list(&|i| format!("p{i}: {ty}"));
    let names = list(&|i| format!("p{i}"));
    let head = format!("h: ({given}) -> {t}, u: (x: {t}, y: {t}) -> i64");
    let programs = [
        // The same two, again and again.
        format!("fn a({head}, {own}) -> i64 {{ let q = h({names}); {} }}", sum(&|_| "u(q, q)".into())),
        // In a lambda, where all are parameters of that, and in one where they are from around it.
        format!(
            "fn a(go: (f: ({head}, {own}) -> i64) -> i64) -> i64 {{ go(fn({head}, {own}) => {{ let q = h({names}); {} }}) }}",
            sum(&|_| "u(q, q)".into())
        ),
        format!(
            "fn a({head}, go: (f: (n: i64) -> i64) -> i64, {own}) -> i64 {{ go(fn(n: i64) => {{ let q = h({names}); {} }}) }}",
            sum(&|_| "u(q, q)".into())
        ),
        // Each time others.
        format!(
            "fn a(h: (b: {ty}, n: i64) -> {t}, u: (x: {t}, y: {t}) -> i64, {own}) -> i64 {{ {} }}",
            sum(&|i| format!("u(h(p{}, {i}), h(p{}, {i}))", i % p, i / p % p))
        ),
    ];
    let steps = vow_kernel::with_big_stack(move || {
        let base = base();
        programs.map(|src| {
            let mut b = base.clone();
            assert_eq!(b.add(9, &with_functions(&src), false), Some([None, None]), "{}", &src[..200]);
            b.steps
        })
    });
    println!("{steps:?}");
    assert!(steps.iter().all(|[kernel, second]| *kernel < 3_000_000 && *second < 5_000_000), "{steps:?}");
}
