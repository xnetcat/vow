//! Whether a program does the same after a fix. The rules look at the text, where a moved or renamed variable can mean another one than
//! before. This looks at what the kernel makes of each declaration, where a variable is a binder and not a name, and does not know
//! what a rule had in mind.
//!
//! Both terms are brought into one form, and have to be equal in it. The form leaves out only what cannot be seen when the program runs:
//!
//! - ghosts, proofs, names of variables and places in the text;
//! - where a value without an effect is computed: a `let` of one is written out where it is used, and is gone where nobody does. So a
//!   value may move out of a loop and an unused one may go, and a call of a proc may do neither;
//! - how statements are nested: `{ a; b }; c` is `a; b; c`, and `f(g(x))` is `let y = g(x); f(y)`, for operands are computed first, from the left;
//! - copies: `T.clone(x)` is `x`, for the clones of the library and those that rebuild their argument part by part. Another function
//!   with such a name is a function;
//! - the branch of an `if` that a fix takes out ([`Claim`]), when its condition has no effect. That the branch never runs, the checkers have accepted before.
//!
//! A value can also end the program: the test of a sum, a difference or a product that nothing shows to fit (docs/LANGUAGE.md 5.13). A `fn` ends
//! and calls no proc, so nothing else in it can. What reaches such a test, itself or through a `fn` that it calls or passes on, is no value without an
//! effect: it stays, in its place among the others. Memory and the stack can run out, and that is not looked at: a program may need less after a fix.
//!
//! What is not known counts as an effect, and what is too large as different.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::rc::Rc;

use vow_core::builtins::{I64, OVERFLOWING, PROC, UNIT};
use vow_core::{Decl, FnDecl, FnKind, Mult, Name, Param, Run, Term};
use vow_kernel::Env;

/// A fix says of the `if` at these bytes that its condition is always this.
pub type Claim = (Range<usize>, bool);

/// The steps for one declaration. Those of the library need up to some ten thousand.
const MAX_STEPS: usize = 2_000_000;

/// A term in the common form: equal ones have the same number.
type Id = usize;

#[derive(Clone, PartialEq, Eq, Hash)]
enum Node {
    /// What is not there when the program runs.
    Erased,
    /// Different from everything.
    Unknown(usize),
    /// A variable, by the number of those around it.
    Var(usize),
    Global(Name),
    Universe,
    Int(i64),
    Float(u64),
    Str(Rc<[u8]>),
    App(Id, Vec<Id>),
    /// A function, by its kind and its body, or its type, by the parameter and the result.
    Lam(Id, Id),
    Pi(Mult, Id, Id),
    /// What happens one after the other, each a variable for what follows, and the value at the end.
    Seq(Vec<Id>, Id),
    /// A step that does not run where it stands.
    Marked(Run, Id),
    Match(Id, Vec<(Name, usize, Id)>),
    Loop(Vec<Id>, Id),
    Continue(Vec<Id>),
    Break(Id),
    /// The parts of a declaration.
    Parts(Vec<Id>),
    Text(String),
}

/// What a variable is.
#[derive(Clone)]
enum Bound<'t> {
    Erased,
    /// A value that is only known when the program runs. `calls`: whether a call of it can have an effect. `function`: whether it is a function
    /// that somebody else gives, and so may end the program. `copies`: it is asked to be a clone.
    Var {
        level: usize,
        calls: bool,
        function: bool,
        copies: bool,
    },
    /// A value without an effect, which stands where it is used. What it is there depends on the number of variables around that place.
    Value {
        term: &'t Term,
        scope: Scope<'t>,
        known: Rc<RefCell<HashMap<usize, Id>>>,
    },
    /// The same of a term whose operands are these, because one of them does something and comes before it.
    Made {
        term: &'t Term,
        operands: Rc<Vec<Bound<'t>>>,
        scope: Scope<'t>,
    },
}

/// The variables in scope, the last one first.
type Scope<'t> = Option<Rc<Link<'t>>>;

struct Link<'t> {
    bound: Bound<'t>,
    rest: Scope<'t>,
}

fn with<'t>(scope: &Scope<'t>, bound: Bound<'t>) -> Scope<'t> {
    Some(Rc::new(Link { bound, rest: scope.clone() }))
}

fn at<'s, 't>(scope: &'s Scope<'t>, idx: u32) -> Option<&'s Bound<'t>> {
    let mut link = scope.as_ref()?;
    for _ in 0..idx {
        link = link.rest.as_ref()?;
    }
    Some(&link.bound)
}

/// A sum with a proof that it fits is the same as one that is tested: a change can only let the checker find the proof, or lose it.
fn tested(name: &Name) -> Name {
    OVERFLOWING.iter().find(|o| *o.exact == **name).map_or_else(|| name.clone(), |o| o.or_stop.into())
}

/// Whether two programs do the same.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Yes,
    No,
    /// They would, if every sum in them did fit.
    UnlessItStops,
    /// They do, and a comment of the text would be gone or behind another one.
    ButForAComment,
}

/// Which sums count as something that can end the program.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Stops {
    /// Those with a test. One with a proof is a value like others.
    Tested,
    /// Those with a proof, too: a change can let the checker find a proof or lose it, and then all sums have to stay where they are.
    All,
    None,
}

/// A call as its function and all its arguments.
fn spine(mut t: &Term) -> (&Term, Vec<&Term>) {
    let mut args = Vec::new();
    while let Term::App { fun, arg, .. } = t {
        args.push(&**arg);
        t = fun;
    }
    args.reverse();
    (t, args)
}

/// Whether a function of the type `ty` is a proc.
fn is_proc(mut ty: &Term) -> bool {
    while let Term::Pi { cod, .. } = ty {
        ty = cod;
    }
    matches!(spine(ty).0, Term::Global { name, .. } if **name == *PROC)
}

/// The two programs, and all that is known of their declarations.
pub struct Same<'e> {
    /// After the change first: a proc that has become a `fn` has no effect, and had none.
    envs: [&'e Env; 2],
    /// What the names have that the declaration `after` has for itself.
    suffix: String,
    /// The numbers of the files that are not of the library.
    own: HashSet<u32>,
    nodes: RefCell<HashMap<Node, Id>>,
    /// Which parameters of a global exist when the program runs.
    params: RefCell<HashMap<Name, Rc<Vec<bool>>>>,
    clones: RefCell<HashMap<(Name, Stops), bool>>,
    stops: Cell<Stops>,
    /// Whether a call of a `fn` can come to a sum with a test.
    stopping: RefCell<HashMap<Name, bool>>,
    unknown: Cell<usize>,
    steps: Cell<usize>,
}

impl<'e> Same<'e> {
    pub fn new(before: &'e Env, after: &'e Env, own: HashSet<u32>) -> Same<'e> {
        Same {
            envs: [after, before],
            suffix: String::new(),
            own,
            nodes: RefCell::default(),
            params: RefCell::default(),
            clones: RefCell::default(),
            stops: Cell::new(Stops::Tested),
            stopping: RefCell::default(),
            unknown: Cell::new(0),
            steps: Cell::new(0),
        }
    }

    /// The names of a copy that is looked at next end with this.
    pub fn renamed(&mut self, suffix: String) {
        self.suffix = suffix;
    }

    /// Whether the declarations `after` do what `before` did, for which `claims` hold.
    pub fn all(&self, before: &[&Decl], after: &[&Decl], claims: &[Claim]) -> Answer {
        if before.len() != after.len() {
            return Answer::No;
        }
        let same = |stops: Stops, b: &Decl, a: &Decl| {
            self.stops.set(stops);
            self.whole(b, claims) == self.whole(a, &[])
        };
        let mut answer = Answer::Yes;
        for (b, a) in before.iter().zip(after) {
            if same(Stops::Tested, b, a) || same(Stops::All, b, a) {
                continue;
            }
            if !same(Stops::None, b, a) {
                return Answer::No;
            }
            answer = Answer::UnlessItStops;
        }
        answer
    }

    /// The name that `name` has in the original.
    fn original(&self, name: &Name) -> Name {
        match name.split_once(self.suffix.as_str()) {
            Some((front, rest)) if !self.suffix.is_empty() && !rest.starts_with(|c: char| c.is_ascii_digit()) => {
                format!("{front}{rest}").into()
            }
            _ => name.clone(),
        }
    }

    fn whole(&self, d: &Decl, claims: &[Claim]) -> Id {
        let own = One { all: self, claims };
        let scope = None;
        let id = match d {
            Decl::Fn(f) => own.function(f),
            Decl::Rec(r) => Node::Parts(r.members().map(|f| self.node(own.function(f))).collect()),
            Decl::Data(d) => {
                let (mut parts, scope, level) = own.params(&d.params, scope, 0, true);
                parts.push(self.text(format!("{} {:?}", self.original(&d.name), d.sort)));
                for c in &d.ctors {
                    parts.push(self.text(c.name.to_string()));
                    parts.extend(own.params(&c.fields, scope.clone(), level, true).0);
                }
                Node::Parts(parts)
            }
            Decl::Extern(e) => {
                let (mut parts, scope, level) = own.params(&e.params, scope, 0, true);
                parts.push(own.term(&e.ret, &scope, level));
                parts.push(self.text(format!("{} {:?} {:?}", self.original(&e.name), e.kind, e.link)));
                Node::Parts(parts)
            }
            Decl::TypeConst(t) => {
                let mut parts = own.params(&t.params, scope, 0, true).0;
                parts.push(self.text(format!("{} {:?}", self.original(&t.name), t.sort)));
                Node::Parts(parts)
            }
            Decl::Axiom(a) => Node::Parts(vec![self.text(self.original(&a.name).to_string()), own.term(&a.ty, &scope, 0)]),
        };
        self.node(id)
    }

    fn node(&self, n: Node) -> Id {
        let mut nodes = self.nodes.borrow_mut();
        let next = nodes.len();
        *nodes.entry(n).or_insert(next)
    }

    fn text(&self, s: String) -> Id {
        self.node(Node::Text(s))
    }

    fn unknown(&self) -> Id {
        self.unknown.set(self.unknown.get() + 1);
        self.node(Node::Unknown(self.unknown.get()))
    }

    fn declared(&self, name: &str) -> Option<&'e Decl> {
        self.envs.iter().find_map(|e| e.decl(name))
    }

    fn function(&self, name: &str) -> Option<&'e FnDecl> {
        self.declared(name)?.fns().find(|f| *f.name == *name)
    }

    fn signature(&self, name: &str) -> Option<&'e [Param]> {
        match self.declared(name)? {
            Decl::Extern(e) => Some(&e.params),
            _ => Some(&self.function(name)?.params),
        }
    }

    /// Whether a call of the global `name` can have an effect.
    fn calls(&self, name: &str) -> bool {
        match self.declared(name) {
            Some(Decl::Extern(e)) => e.kind == FnKind::Proc,
            Some(d) => d.fns().any(|f| *f.name == *name && f.kind == FnKind::Proc),
            None => self.envs.iter().find_map(|e| e.global_type(name)).is_none_or(|t| is_proc(&t)),
        }
    }

    /// Whether a value of the type `ty` is a function. No data has one in it when a program runs (`E3003`).
    fn is_function(&self, ty: &Term) -> bool {
        match spine(ty).0 {
            Term::Global { name, .. } => **name == *PROC || self.function(name).is_some(),
            Term::Type { .. } | Term::Own { .. } | Term::Eq { .. } | Term::Var { .. } => false,
            _ => true,
        }
    }

    /// Whether a call of the `fn` `name` can end the program, when the functions that are passed to it cannot.
    fn stops(&self, name: &Name) -> bool {
        let is = |tests: &dyn Fn(&vow_core::builtins::Overflowing) -> bool| OVERFLOWING.iter().any(tests);
        match self.stops.get() {
            Stops::None => return false,
            Stops::All if is(&|o| *o.exact == **name) => return true,
            _ => {}
        }
        if let Some(k) = self.stopping.borrow().get(name) {
            return *k;
        }
        let (mut seen, mut todo) = (HashSet::from([name.clone()]), vec![name.clone()]);
        let mut found = false;
        while let Some(next) = todo.pop() {
            if is(&|o| *o.or_stop == *next) || self.stopping.borrow().get(&next) == Some(&true) {
                found = true;
                break;
            }
            let Some(f) = self.function(&next).filter(|f| !super::rules::proves(&f.ret)) else { continue };
            let mut named = Vec::new();
            if !self.named(&f.body, &mut named) {
                found = true;
                break;
            }
            todo.extend(named.into_iter().filter(|n| seen.insert(n.clone())));
        }
        let mut stopping = self.stopping.borrow_mut();
        if found {
            stopping.insert(name.clone(), true);
        } else {
            stopping.extend(seen.into_iter().map(|n| (n, false)));
        }
        found
    }

    /// Adds to `out` the globals in the parts of `t` that run. `false` when there is a part of which that is not known.
    fn named(&self, t: &Term, out: &mut Vec<Name>) -> bool {
        match t {
            Term::Global { name, .. } => {
                out.push(name.clone());
                true
            }
            Term::App { .. } => {
                let (head, args) = spine(t);
                let runs = if let Term::Global { name, .. } = head { self.runs(name) } else { Rc::default() };
                let mut args = args.into_iter().enumerate().filter(|(i, _)| runs.get(*i).copied().unwrap_or(true));
                self.named(head, out) && args.all(|(_, a)| self.named(a, out))
            }
            Term::Let { mult, val, body, .. } => (*mult == Mult::Ghost || self.named(val, out)) && self.named(body, out),
            Term::Match { scrut, arms, .. } => self.named(scrut, out) && arms.iter().all(|a| self.named(&a.body, out)),
            Term::Lam { body, .. } => self.named(body, out),
            Term::EqElim { base, .. } => self.named(base, out),
            Term::Loop { vars, body, .. } => {
                vars.iter().filter(|v| v.mult != Mult::Ghost).all(|v| self.named(&v.init, out)) && self.named(body, out)
            }
            Term::Continue { args, .. } => args.iter().all(|a| self.named(a, out)),
            Term::Break { value, .. } => self.named(value, out),
            Term::Var { .. } | Term::Type { .. } | Term::Own { .. } | Term::Pi { .. } | Term::Eq { .. } => true,
            Term::Int { .. } | Term::Float { .. } | Term::Str { .. } | Term::Refl { .. } | Term::Auto { .. } => true,
            Term::Hole { .. } | Term::Field { .. } | Term::LeftOut { .. } | Term::ByType { .. } => false,
        }
    }

    /// Whether the arguments of the global `name` exist when the program runs. A type does, for it says how a value is laid out.
    fn runs(&self, name: &Name) -> Rc<Vec<bool>> {
        if let Some(k) = self.params.borrow().get(name) {
            return k.clone();
        }
        let mut all = Vec::new();
        let mut ty = self.envs.iter().find_map(|e| e.global_type(name));
        while let Some(Term::Pi { mult, dom, cod, .. }) = ty.as_deref() {
            all.push(*mult != Mult::Ghost || matches!(**dom, Term::Type { .. } | Term::Own { .. }));
            let next = cod.clone();
            ty = Some(next);
        }
        let all = Rc::new(all);
        self.params.borrow_mut().insert(name.clone(), all.clone());
        all
    }

    /// Whether the function `name` gives its first argument again, when the functions that it is given do that for the parts.
    fn copies(&self, name: &Name) -> bool {
        if !name.ends_with(".clone") {
            return false;
        }
        // A clone with a sum in it is one only where that cannot end the program.
        let key = (name.clone(), self.stops.get());
        if let Some(k) = self.clones.borrow().get(&key) {
            return *k;
        }
        let total = |d: &Decl| match d {
            Decl::Extern(e) => e.kind == FnKind::Total,
            d => d.fns().all(|f| f.kind == FnKind::Total),
        };
        let Some(d) = self.declared(name).filter(|d| total(d)) else { return false };
        if !self.own.contains(&d.span().file) {
            return true;
        }
        // It ends, so it may be taken for one where it calls itself for a part.
        self.clones.borrow_mut().insert(key.clone(), true);
        let is = self.function(name).is_some_and(|f| self.rebuilds(f));
        self.clones.borrow_mut().insert(key, is);
        is
    }

    /// Whether the body of `f` is its first argument, or a `match` on that which makes each constructor again.
    fn rebuilds(&self, f: &FnDecl) -> bool {
        let own = One { all: self, claims: &[] };
        let (mut scope, mut first): (Scope, Option<usize>) = (None, None);
        for (level, p) in f.params.iter().enumerate() {
            let function = p.mult != Mult::Ghost && matches!(*p.ty, Term::Pi { .. }) && !is_proc(&p.ty);
            if p.mult == Mult::Ref && first.is_none() {
                first = Some(level);
            } else if p.mult != Mult::Ghost && !function {
                return false;
            }
            scope = with(&scope, Bound::Var { level, calls: !function, function: false, copies: function });
        }
        let level = f.params.len();
        let Some(first) = first.map(|l| self.node(Node::Var(l))) else { return false };
        let body = own.term(&f.body, &scope, level);
        if body == first {
            return true;
        }
        let nodes = self.nodes.borrow();
        let by_id: HashMap<Id, &Node> = nodes.iter().map(|(n, i)| (*i, n)).collect();
        let Some(Node::Match(scrut, arms)) = by_id.get(&body) else { return false };
        *scrut == first
            && arms.iter().all(|(ctor, n, body)| {
                let made = |g: &Id| matches!(by_id.get(g), Some(Node::Global(name)) if name.rsplit('.').next() == Some(ctor));
                match by_id.get(body) {
                    Some(Node::App(g, args)) if made(g) && args.len() >= *n => {
                        // A field that is no part of the program is one that the kernel checks.
                        let same = |(i, a): (usize, &Id)| match by_id.get(a) {
                            Some(Node::Var(l)) => *l == level + i,
                            Some(Node::Erased) => true,
                            _ => false,
                        };
                        args[args.len() - n..].iter().enumerate().all(same)
                    }
                    Some(Node::Global(_)) => *n == 0 && made(body),
                    _ => false,
                }
            })
    }
}

/// One declaration.
struct One<'s, 'e> {
    all: &'s Same<'e>,
    claims: &'s [Claim],
}

impl One<'_, '_> {
    /// The nodes of parameters, the scope behind them, and how many variables it has.
    fn params<'t>(&self, params: &'t [Param], mut scope: Scope<'t>, mut level: usize, named: bool) -> (Vec<Id>, Scope<'t>, usize) {
        let mut out = Vec::new();
        for p in params {
            let ty = self.term(&p.ty, &scope, level);
            out.push(self.all.text(if named { format!("{} {:?}", p.name, p.mult) } else { format!("{:?}", p.mult) }));
            out.push(ty);
            scope = with(&scope, Bound::Var { level, calls: is_proc(&p.ty), function: self.all.is_function(&p.ty), copies: false });
            level += 1;
        }
        (out, scope, level)
    }

    fn function(&self, f: &FnDecl) -> Node {
        self.all.steps.set(0);
        // `proc` and `fn` are different where they are used: there the checkers have seen the change.
        let (mut parts, scope, level) = self.params(&f.params, None, 0, false);
        parts.push(self.term(&f.ret, &scope, level));
        // A proof does not run, and says nothing but its type.
        parts.push(if super::rules::proves(&f.ret) { self.all.node(Node::Erased) } else { self.term(&f.body, &scope, level) });
        // `main` without a result gives the status 0 at its end, and a copy with another name does not.
        if &*self.all.original(&f.name) == "main" {
            let mut steps = Vec::new();
            let (value, after) = self.steps(&f.body, &scope, level, &mut steps);
            let is = |name: &str| matches!(&*f.ret, Term::Global { name: n, .. } if **n == *name);
            if is(UNIT) || (is(I64) && self.bound(&value, after) == self.all.node(Node::Int(0))) {
                let end = self.all.node(Node::Erased);
                parts.truncate(parts.len() - 2);
                parts.push(self.all.node(Node::Seq(steps, end)));
            }
        }
        parts.push(self.all.text(format!("{} {} {}", self.all.original(&f.name), f.export, f.constant)));
        Node::Parts(parts)
    }

    /// Whether a call of the function `t` can end the program. Of what is no function this says nothing.
    fn stops(&self, t: &Term, scope: &Scope) -> bool {
        match t {
            _ if self.all.stops.get() == Stops::None => false,
            Term::Global { name, .. } => self.all.stops(name),
            Term::Lam { dom, body, .. } => {
                let var = Bound::Var { level: 0, calls: is_proc(dom), function: self.all.is_function(dom), copies: false };
                self.acts(body, &with(scope, var))
            }
            Term::Var { idx, .. } => match at(scope, *idx) {
                Some(Bound::Var { function, .. }) => *function,
                Some(Bound::Value { term, scope, .. }) => self.stops(term, scope),
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether `t` has an effect, can end the program or may not end, in `scope`.
    fn acts(&self, t: &Term, scope: &Scope) -> bool {
        self.all.steps.set(self.all.steps.get() + 1);
        if self.all.steps.get() > MAX_STEPS {
            return true;
        }
        let var = |ty: Option<&Term>| Bound::Var {
            level: 0,
            calls: ty.is_none_or(is_proc),
            function: ty.is_some_and(|t| self.all.is_function(t)),
            copies: false,
        };
        match t {
            Term::App { .. } | Term::Match { .. } => {
                self.acts_itself(t, scope) || self.operands(t).into_iter().any(|o| self.acts(o, scope))
            }
            Term::Let { mult, ty, val, body, run, .. } => {
                *run != Run::Here || (*mult != Mult::Ghost && self.acts(val, scope)) || self.acts(body, &with(scope, var(ty.as_deref())))
            }
            Term::EqElim { base, .. } => self.acts(base, scope),
            // Making a function calls nothing.
            Term::Lam { .. } | Term::Pi { .. } | Term::Eq { .. } | Term::Refl { .. } | Term::Auto { .. } => false,
            Term::Var { .. } | Term::Global { .. } | Term::Type { .. } | Term::Own { .. } => false,
            Term::Int { .. } | Term::Float { .. } | Term::Str { .. } => false,
            _ => true,
        }
    }

    /// The same of `t` without its operands.
    fn acts_itself(&self, t: &Term, scope: &Scope) -> bool {
        match t {
            Term::App { .. } => {
                let head = spine(t).0;
                let calls = match head {
                    Term::Global { name, .. } => self.all.calls(name),
                    Term::Var { idx, .. } => self.calls(at(scope, *idx)),
                    _ => true,
                };
                calls || self.stops(head, scope) || self.operands(t).into_iter().any(|a| self.stops(a, scope))
            }
            Term::Match { arms, eq_name, .. } => arms.iter().any(|a| {
                let mut inner = scope.clone();
                for _ in 0..a.binders.len() + usize::from(eq_name.is_some()) {
                    inner = with(&inner, Bound::Var { level: 0, calls: true, function: false, copies: false });
                }
                self.acts(&a.body, &inner)
            }),
            _ => true,
        }
    }

    /// Whether a call of `b` can have an effect.
    fn calls(&self, b: Option<&Bound>) -> bool {
        match b {
            Some(Bound::Var { calls, .. }) => *calls,
            Some(Bound::Value { term, scope, .. }) => match term {
                Term::Global { name, .. } => self.all.calls(name),
                Term::Var { idx, .. } => self.calls(at(scope, *idx)),
                _ => true,
            },
            _ => true,
        }
    }

    /// Whether the function `t` gives its argument again.
    fn copies(&self, t: &Term, scope: &Scope, level: usize) -> bool {
        match t {
            Term::Global { name, .. } => self.all.copies(name),
            Term::Var { idx, .. } => match at(scope, *idx) {
                Some(Bound::Var { copies, .. }) => *copies,
                Some(Bound::Value { term, scope, .. }) => self.copies(term, scope, level),
                _ => false,
            },
            Term::Lam { body, .. } => {
                let inner = with(scope, Bound::Var { level, calls: true, function: false, copies: false });
                self.term(body, &inner, level + 1) == self.all.node(Node::Var(level))
            }
            _ => false,
        }
    }

    /// What the call of `head` with `args` is a copy of.
    fn copied<'t>(&self, head: &Term, args: &[&'t Term], scope: &Scope, level: usize) -> Option<&'t Term> {
        let Term::Global { name, .. } = head else {
            return match args {
                [of] if self.copies(head, scope, level) => Some(of),
                _ => None,
            };
        };
        let params = self.all.signature(name).filter(|p| p.len() == args.len() && self.all.copies(name))?;
        let of = params.iter().position(|p| p.mult == Mult::Ref)?;
        let function = |p: &Param| p.mult != Mult::Ghost && matches!(*p.ty, Term::Pi { .. });
        let whole = params.iter().zip(args).filter(|(p, _)| function(p)).all(|(_, a)| self.copies(a, scope, level));
        whole.then(|| args[of])
    }

    /// The branch of the `if` `t` that is left, and whether the equation about the condition is in scope there. `None` inside when that
    /// cannot be.
    fn claimed<'t>(&self, t: &'t Term) -> Option<Option<(&'t Term, bool)>> {
        let Term::Match { scrut, arms, eq_name, span, .. } = t else { return None };
        // Brackets around it can belong to it, and its condition is behind the word `if`.
        let (whole, condition) = (*span, scrut.span());
        let here = |r: &Range<usize>| {
            whole.start as usize <= r.start
                && r.end <= whole.end as usize
                && r.start < condition.start as usize
                && (condition.end as usize) < r.end
        };
        let (_, always) = self.claims.iter().find(|c| here(&c.0))?;
        let arm = arms.iter().find(|a| &*a.ctor == if *always { "true" } else { "false" });
        Some(arm.filter(|a| a.binders.is_empty()).map(|a| (&*a.body, eq_name.is_some())))
    }

    /// Adds what happens in `t` to `steps`. Its value, and the number of variables after it.
    fn steps<'t>(&self, t: &'t Term, scope: &Scope<'t>, level: usize, steps: &mut Vec<Id>) -> (Bound<'t>, usize) {
        let value = |t: &'t Term| Bound::Value { term: t, scope: scope.clone(), known: Rc::default() };
        match t {
            Term::Let { mult, ty, val, body, run, .. } => {
                let (calls, function) = (ty.as_ref().is_none_or(|t| is_proc(t)), ty.as_ref().is_some_and(|t| self.all.is_function(t)));
                let (bound, level) = if *mult == Mult::Ghost || (*run == Run::Here && !self.acts(val, scope)) {
                    (value(val), level)
                } else if *run == Run::Here {
                    match self.steps(val, scope, level, steps) {
                        (Bound::Var { level, copies, .. }, after) => (Bound::Var { level, calls, function, copies }, after),
                        other => other,
                    }
                } else {
                    let val = self.term(val, scope, level);
                    steps.push(self.all.node(Node::Marked(*run, val)));
                    (Bound::Var { level, calls, function, copies: false }, level + 1)
                };
                self.steps(body, &with(scope, bound), level, steps)
            }
            Term::Match { scrut, .. } if self.claimed(t).is_some() => match self.claimed(t).flatten() {
                Some((branch, true)) if !self.acts(scrut, scope) => self.steps(branch, &with(scope, Bound::Erased), level, steps),
                Some((branch, false)) if !self.acts(scrut, scope) => self.steps(branch, scope, level, steps),
                _ => {
                    steps.push(self.all.unknown());
                    (Bound::Var { level, calls: true, function: false, copies: false }, level + 1)
                }
            },
            _ if !self.acts(t, scope) => (value(t), level),
            _ => {
                let mut level = level;
                let mut bounds = Vec::new();
                for of in self.operands(t) {
                    let (bound, after) = self.steps(of, scope, level, steps);
                    bounds.push(bound);
                    level = after;
                }
                if !self.acts_itself(t, scope) {
                    return (Bound::Made { term: t, operands: bounds.into(), scope: scope.clone() }, level);
                }
                let operands = bounds.iter().map(|b| self.bound(b, level)).collect();
                steps.push(self.made(t, operands, scope, level));
                (Bound::Var { level, calls: true, function: false, copies: false }, level + 1)
            }
        }
    }

    /// What is computed before the rest of `t`, from the left, and exists when the program runs.
    fn operands<'t>(&self, t: &'t Term) -> Vec<&'t Term> {
        match t {
            Term::App { .. } => {
                let (head, args) = spine(t);
                let runs = if let Term::Global { name, .. } = head { self.all.runs(name) } else { Rc::default() };
                args.into_iter().enumerate().filter(|(i, _)| runs.get(*i).copied().unwrap_or(true)).map(|(_, a)| a).collect()
            }
            Term::Match { scrut, .. } => vec![scrut],
            Term::Loop { vars, .. } => vars.iter().filter(|v| v.mult != Mult::Ghost).map(|v| &*v.init).collect(),
            Term::Continue { args, .. } => args.iter().map(|a| &**a).collect(),
            Term::Break { value, .. } => vec![value],
            _ => Vec::new(),
        }
    }

    /// `t` as what happens in it, and its value.
    fn block<'t>(&self, t: &'t Term, scope: &Scope<'t>, level: usize) -> Id {
        let mut steps = Vec::new();
        let (value, after) = self.steps(t, scope, level, &mut steps);
        // `let x = p(); x` is `p()`.
        let last = matches!(value, Bound::Var { level, .. } if level + 1 == after);
        let value = match steps.pop_if(|_| last) {
            Some(last) => last,
            None => self.bound(&value, after),
        };
        if steps.is_empty() {
            value
        } else {
            self.all.node(Node::Seq(steps, value))
        }
    }

    /// What stands for the variable `b` where there are `level` of them.
    fn bound<'t>(&self, b: &Bound<'t>, level: usize) -> Id {
        match b {
            Bound::Erased => self.all.node(Node::Erased),
            Bound::Var { level, .. } => self.all.node(Node::Var(*level)),
            Bound::Made { term, operands, scope } => self.made(term, operands.iter().map(|o| self.bound(o, level)).collect(), scope, level),
            Bound::Value { term, scope, known } => {
                if let Some(id) = known.borrow().get(&level) {
                    return *id;
                }
                let id = self.term(term, scope, level);
                known.borrow_mut().insert(level, id);
                id
            }
        }
    }

    /// `t` in the common form, in `scope`, which has `level` variables that are there when the program runs.
    fn term<'t>(&self, t: &'t Term, scope: &Scope<'t>, level: usize) -> Id {
        let all = self.all;
        all.steps.set(all.steps.get() + 1);
        if all.steps.get() > MAX_STEPS {
            return all.unknown();
        }
        let var = |ty: &Term| Bound::Var { level, calls: is_proc(ty), function: all.is_function(ty), copies: false };
        let node = match t {
            Term::Var { idx, .. } => return at(scope, *idx).map_or_else(|| all.unknown(), |b| self.bound(b, level)),
            Term::Global { name, .. } => Node::Global(tested(&all.original(name))),
            Term::Type { .. } | Term::Own { .. } => Node::Universe,
            Term::Int { value, .. } => Node::Int(*value),
            Term::Float { bits, .. } => Node::Float(*bits),
            Term::Str { bytes, .. } => Node::Str(bytes.clone()),
            Term::Refl { .. } | Term::Auto { .. } => Node::Erased,
            Term::EqElim { base, .. } => return self.term(base, scope, level),
            Term::Eq { ty, lhs, rhs, .. } => Node::Parts([ty, lhs, rhs].map(|t| self.term(t, scope, level)).to_vec()),
            Term::Pi { mult, dom, cod, .. } => {
                let dom_id = self.term(dom, scope, level);
                Node::Pi(*mult, dom_id, self.term(cod, &with(scope, var(dom)), level + 1))
            }
            Term::Lam { mult, dom, body, .. } => {
                let kind = all.text(format!("{mult:?}"));
                Node::Lam(kind, self.term(body, &with(scope, var(dom)), level + 1))
            }
            Term::App { .. } => {
                let (head, args) = spine(t);
                if let Some(of) = self.copied(head, &args, scope, level) {
                    return self.term(of, scope, level);
                }
                return self.with_operands(t, scope, level);
            }
            Term::Let { .. } => return self.block(t, scope, level),
            Term::Match { .. } if self.claimed(t).is_some() => return self.block(t, scope, level),
            Term::Match { .. } | Term::Loop { .. } | Term::Continue { .. } | Term::Break { .. } => {
                return self.with_operands(t, scope, level)
            }
            Term::Hole { .. } | Term::Field { .. } | Term::LeftOut { .. } | Term::ByType { .. } => return all.unknown(),
        };
        all.node(node)
    }

    /// A term with operands: with a step for each of them that does something.
    fn with_operands<'t>(&self, t: &'t Term, scope: &Scope<'t>, level: usize) -> Id {
        let operands = self.operands(t);
        if operands.iter().any(|o| self.acts(o, scope)) {
            return self.block(t, scope, level);
        }
        self.made(t, operands.into_iter().map(|o| self.term(o, scope, level)).collect(), scope, level)
    }

    /// The term `t` with these for its operands.
    fn made<'t>(&self, t: &'t Term, operands: Vec<Id>, scope: &Scope<'t>, level: usize) -> Id {
        let all = self.all;
        let node = match t {
            Term::App { .. } => Node::App(self.term(spine(t).0, scope, level), operands),
            Term::Match { arms, eq_name, .. } => {
                let arm = |a: &'t vow_core::Arm| {
                    let (mut inner, mut level) = (scope.clone(), level);
                    for _ in &a.binders {
                        inner = with(&inner, Bound::Var { level, calls: true, function: false, copies: false });
                        level += 1;
                    }
                    if eq_name.is_some() {
                        inner = with(&inner, Bound::Erased);
                    }
                    (a.ctor.clone(), a.binders.len(), self.term(&a.body, &inner, level))
                };
                Node::Match(operands.first().copied().unwrap_or_else(|| all.unknown()), arms.iter().map(arm).collect())
            }
            Term::Loop { vars, body, .. } => {
                let mut operands = operands.into_iter();
                let mut init = |v: &vow_core::LoopVar| if v.mult == Mult::Ghost { None } else { operands.next() };
                let inits = vars.iter().map(|v| init(v).unwrap_or_else(|| all.node(Node::Erased))).collect();
                let (mut inner, mut level) = (scope.clone(), level);
                for v in vars {
                    let var = Bound::Var { level, calls: is_proc(&v.ty), function: all.is_function(&v.ty), copies: false };
                    inner = with(&inner, var);
                    level += 1;
                }
                Node::Loop(inits, self.term(body, &inner, level))
            }
            Term::Continue { .. } => Node::Continue(operands),
            Term::Break { .. } => Node::Break(operands.first().copied().unwrap_or_else(|| all.unknown())),
            _ => return self.term(t, scope, level),
        };
        all.node(node)
    }
}
