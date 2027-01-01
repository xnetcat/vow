//! Rule 9 of docs/LANGUAGE.md 7.2 for what is called and keeps what it is given: in a stored function, for a thread, in a channel. Its type
//! does not show this, so a declaration says which functions it may not be given (`FnDecl::limits`). This is the judge of that list. It
//! believes it only of declarations that were judged, or are being judged with this one.
//!
//! A function has up to three traits ([`Trait`]), each for a [`Reason`]: for sure, or if the function given for a parameter has one, and both
//! maybe only if some type is that of a function. [`Judge`] walks through a body and writes down each *clash*: two reasons, and when both hold
//! a function that borrows gets to where it is kept. At the end of a lambda the clashes with one of its own parameters become traits of the
//! lambda. What is left at the end of the declaration has to be in its list.
//!
//! What is stored has no trait, which is asked there, so what is read from somewhere has none. What a call gives has those of all that took
//! part in it, if its type is that of a function with such a trait.

use std::collections::BTreeSet;
use std::rc::Rc;

use vow_core::{Diag, FnDecl, Limit, Mult, Name, NoFunction, Not, Nth, Run, Sort, Span, Term, TermRef, With};

use crate::codes::{E_INTERNAL, E_OWN_FUNCTION};
use crate::env::*;
use crate::hidden::{lacking, Who};
use crate::machine::{Ctx, Entry, Machine, R};
use crate::FUEL;

/// What is without a body and known to keep nothing: `fun.call` and `fun.run` give their argument to a function that was stored, and
/// `task.threads` gives numbers to its function, and all its threads have ended when it returns. All others count as keepers.
const NO_KEEPERS: [&str; 3] = ["task.threads", "fun.run", "fun.call"];

/// The parameters of a function with this number and above are one.
const LAST: u32 = 64;

/// Any parameter of a function, and those from one on.
const ALL: Nth = from(0);

const fn from(n: u32) -> Nth {
    Nth { n: if n > LAST { LAST } else { n }, on: true }
}

/// The parameter `n` of a function.
const fn only(n: u32) -> Nth {
    if n >= LAST {
        from(n)
    } else {
        Nth { n, on: false }
    }
}

/// The parameters of a function that stand for `p` when `by` more are put before the first, or taken away for less than 0.
fn moved(p: Nth, by: i64) -> Option<Nth> {
    let n = i64::from(p.n) + by;
    if n < 0 && !p.on {
        return None;
    }
    let n = u32::try_from(n.max(0)).unwrap_or(LAST);
    Some(if p.on { from(n) } else { only(n) })
}

/// Whether `p` and `q` have a parameter in common.
fn overlap(p: Nth, q: Nth) -> bool {
    let (first, second) = if p.n <= q.n { (p, q) } else { (q, p) };
    first.on || first.n == second.n
}

/// Whether all that `part` says is said by `whole`.
fn within(part: Nth, whole: Nth) -> bool {
    if whole.on {
        part.n >= whole.n
    } else {
        part == whole
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Trait {
    /// It uses something owned or borrowed from around it.
    Borrows,
    /// It gives a function that borrows, or one that lends or keeps, to a function that it is given for this parameter.
    Lends(Nth),
    /// It keeps a function that it is given for this one, or gives it to one that could.
    Keeps(Nth),
}

/// What is asked of a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ask {
    Borrows,
    Lends(Nth),
    Keeps(Nth),
}

impl Trait {
    fn is(self, ask: Ask) -> bool {
        match (self, ask) {
            (Trait::Borrows, Ask::Borrows) => true,
            (Trait::Lends(p), Ask::Lends(q)) | (Trait::Keeps(p), Ask::Keeps(q)) => overlap(p, q),
            _ => false,
        }
    }

    /// The same of a function with `by` more parameters in front.
    fn moved(self, by: i64) -> Option<Trait> {
        Some(match self {
            Trait::Borrows => self,
            Trait::Lends(p) => Trait::Lends(moved(p, by)?),
            Trait::Keeps(p) => Trait::Keeps(moved(p, by)?),
        })
    }

    /// The same of any of its parameters.
    fn anywhere(self) -> Trait {
        match self {
            Trait::Borrows => self,
            Trait::Lends(_) => Trait::Lends(ALL),
            Trait::Keeps(_) => Trait::Keeps(ALL),
        }
    }

    /// The depth of the types of functions that can have it.
    fn depth(self) -> u8 {
        match self {
            Trait::Borrows => 1,
            Trait::Keeps(_) => 2,
            Trait::Lends(_) => 3,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Reason {
    /// What is given for the parameter at this level has the trait.
    of: Option<(u32, Trait)>,
    /// The type given for this parameter of the declaration is that of a function. Without it this is no reason.
    when: Option<u32>,
}

/// Nobody has to ask when it is so.
const ALWAYS: Reason = Reason { of: None, when: None };

impl Reason {
    /// A part of the reasons is enough to refuse.
    fn only(self, other: Reason) -> Reason {
        Reason { of: self.of, when: self.when.or(other.when) }
    }
}

/// The traits of a function, each with its reasons.
type Traits = BTreeSet<(Trait, Reason)>;

/// If both hold, a function that borrows is kept. The second is why something keeps it.
type Clash = (Reason, Reason, Span);

/// Where a variable has its type from.
enum From<'a> {
    Written(&'a TermRef),
    Field { of: Option<&'a TermRef>, ctor: &'a Name, index: u32 },
    Equation,
}

struct Var<'a> {
    name: &'a Name,
    mult: Mult,
    from: From<'a>,
    value: Option<&'a TermRef>,
    traits: Rc<Traits>,
}

struct Judge<'g, 'a> {
    globals: &'g Globals,
    m: Machine<'g>,
    f: &'a FnDecl,
    /// Whether the types of parameters are computed, and not taken as they are written.
    computes: bool,
    vars: Vec<Var<'a>>,
    /// The types of the first of them, and what each stands for, as far as they were needed.
    ctx: Ctx,
    who: Vec<Who>,
    clashes: Vec<Clash>,
    /// The levels of the variables that were used, for the lambdas around.
    used: Vec<u32>,
    lambdas: usize,
    /// How the variables of each loop are passed, and the traits of what it gives.
    loops: Vec<(Vec<Mult>, Traits)>,
}

/// What is called, as far as it was judged.
struct Head<'g> {
    /// How many arguments make a call, and how each is passed.
    params: Vec<Mult>,
    /// The type of the head, if it is a name.
    ty: TermRef,
    /// The list of a declaration with a body.
    limits: Option<&'g [vow_core::Limit]>,
}

fn lvl(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

fn parts(t: &TermRef) -> (&TermRef, Vec<&TermRef>) {
    let (mut t, mut args) = (t, Vec::new());
    while let Term::App { fun, arg, .. } = &**t {
        args.push(arg);
        t = fun;
    }
    args.reverse();
    (t, args)
}

/// How the arguments of a function of the type `ty` are passed, and what it gives after all of them, without the mark of a proc.
fn shown(ty: &TermRef) -> (Vec<Mult>, &TermRef) {
    let (mut ty, mut mults) = (ty, Vec::new());
    while let Term::Pi { mult, cod, .. } = &**ty {
        mults.push(*mult);
        ty = cod;
    }
    match &**ty {
        Term::App { fun, arg, .. } if matches!(&**fun, Term::Global { name, .. } if &**name == vow_core::builtins::PROC) => (mults, arg),
        _ => (mults, ty),
    }
}

/// `ty` without the mark of a proc.
fn unmarked(ty: TermRef) -> TermRef {
    if let Term::Pi { .. } = &*ty {
        ty
    } else {
        shown(&ty).1.clone()
    }
}

/// The type of the result of a function of the type `ty` with `n` parameters, in scope of them.
fn result(ty: &TermRef, n: usize) -> &TermRef {
    let mut ty = ty;
    for _ in 0..n {
        let Term::Pi { cod, .. } = &**ty else { break };
        ty = cod;
    }
    if let Term::Pi { .. } = &**ty {
        ty
    } else {
        shown(ty).1
    }
}

/// Whether `said` forbids all that `need` does.
pub(crate) fn says_as_much(said: &Limit, need: &Limit) -> bool {
    let not = match (said.not, need.not) {
        (Not::Lend(p), Not::Lend(q)) | (Not::Keep(p), Not::Keep(q)) => within(q, p),
        (a, b) => a == b,
    };
    let with = match (said.with, need.with) {
        (Some(With::Keeps(k, p)), Some(With::Keeps(j, q))) => k == j && within(q, p),
        (None, _) => true,
        (a, b) => a == b,
    };
    said.param == need.param && not && with
}

/// Checks that the list of `f`, whose body was accepted otherwise, says all that its body needs.
///
/// The types of parameters are first taken as they are written, which is enough for nearly all. Such a type may be another name of `i64`,
/// or a call that gives `i64`, and then more is asked than has to be: what falls short is judged once more with these types computed.
pub(crate) fn check(globals: &Globals, f: &FnDecl) -> R<()> {
    judge(globals, f, false).or_else(|e| judge(globals, f, true).map_err(|_| e))
}

fn judge(globals: &Globals, f: &FnDecl, computes: bool) -> R<()> {
    let mut j = Judge {
        computes,
        globals,
        m: Machine::new(globals, FUEL, f.span),
        f,
        vars: Vec::new(),
        ctx: Ctx::default(),
        who: Vec::new(),
        clashes: Vec::new(),
        used: Vec::new(),
        lambdas: 0,
        loops: Vec::new(),
    };
    for p in &f.params {
        j.parameter(&p.name, p.mult, &p.ty)?;
    }
    let gives = j.value(&f.body)?;
    let clashes = std::mem::take(&mut j.clashes);
    if let Some(c) = clashes.iter().find(|c| !j.is_said(c)) {
        return Err(Diag::new(E_OWN_FUNCTION, c.2, j.complaint(c)));
    }
    // What the result does has to be said as of one more parameter. What was given to `f`, its caller knows.
    for (t, r) in gives.iter().filter(|(t, r)| *t != Trait::Borrows && r.of.is_none()) {
        if !j.says(lvl(f.params.len()), *t, &[r.when.map(With::Type)]) {
            let does = if let Trait::Keeps(_) = t { "keeps" } else { "gives others to" };
            let msg = format!("`{}` gives a function that {does} functions that it is given, and does not say so", f.name);
            return Err(Diag::new(E_OWN_FUNCTION, f.body.span(), msg));
        }
    }
    Ok(())
}

impl<'g, 'a> Judge<'g, 'a> {
    /// Whether the list says that no function with the trait `which` may be given for `param`, in general or together with one of `with`.
    fn says(&self, param: u32, which: Trait, with: &[Option<With>]) -> bool {
        let has = |l: &Limit| match (l.not, which) {
            (Not::Borrow, Trait::Borrows) => true,
            (Not::Lend(p), Trait::Lends(q)) | (Not::Keep(p), Trait::Keeps(q)) => within(q, p),
            _ => false,
        };
        let when = |l: &Limit| match l.with {
            None => true,
            Some(With::Type(t)) => with.contains(&Some(With::Type(t))),
            Some(With::Keeps(k, p)) => with.iter().flatten().any(|w| matches!(w, With::Keeps(j, q) if *j == k && within(*q, p))),
        };
        // The list is in the order of the parameters. If it is not, something is not found, and the declaration is refused.
        let first = self.f.limits.partition_point(|l| l.param < param);
        self.f.limits[first..].iter().take_while(|l| l.param == param).any(|l| has(l) && when(l))
    }

    /// Whether the declaration says of its parameters that `c` is none. Of what it assumes of its types nothing is a reason.
    fn is_said(&self, (brings, keeps, _): &Clash) -> bool {
        let types = [brings.when.map(With::Type), keeps.when.map(With::Type)];
        match (brings.of, keeps.of) {
            (Some((p, t)), Some((k, Trait::Keeps(n)))) => self.says(p, t, &[Some(With::Keeps(k, n)), types[0], types[1]]),
            (Some((p, t)), _) | (None, Some((p, t))) => self.says(p, t, &types),
            (None, None) => false,
        }
    }

    fn complaint(&self, (brings, keeps, _): &Clash) -> String {
        let name = |l: u32| self.f.params.get(l as usize).map_or("_", |p| &p.name);
        let first = match brings.of {
            None => "a function that borrows, or that gives one to what it is given,".to_string(),
            Some((l, _)) => format!("the function given for `{}`, if it borrows or lends,", name(l)),
        };
        let second = match (keeps.of, keeps.when.or(brings.when)) {
            (None, None) => "is or could be kept here".to_string(),
            (Some((l, _)), _) => format!("is kept here if `{}` keeps what it is given", name(l)),
            (None, Some(l)) => format!("is kept here if a `{}` is a function", name(l)),
        };
        format!("{first} {second}, and `{}` does not say so", self.f.name)
    }

    // ----- variables ----------------------------------------------------------------

    fn bind(&mut self, name: &'a Name, mult: Mult, from: From<'a>, value: Option<&'a TermRef>, traits: Rc<Traits>) {
        self.vars.push(Var { name, mult, from, value, traits });
    }

    /// Binds what is read from somewhere.
    fn read(&mut self, name: &'a Name, mult: Mult, from: From<'a>) {
        self.bind(name, mult, from, None, Rc::default());
    }

    fn leave(&mut self, n: usize) {
        self.vars.truncate(n);
        self.ctx.e.truncate(n);
        self.who.truncate(n);
    }

    /// A parameter has each trait that its type leaves open.
    fn parameter(&mut self, name: &'a Name, mult: Mult, ty: &'a TermRef) -> R<()> {
        let (own, mut traits) = (lvl(self.vars.len()), Traits::new());
        let mut seen = ty.clone();
        if self.computes && mult != Mult::Ghost && self.order(ty) > 0 {
            self.open()?;
            let before = self.ctx.len();
            seen = self.computed(ty)?;
            self.ctx.e.truncate(before);
        }
        if mult != Mult::Ghost && self.order(&seen) > 0 {
            let mut all = vec![Trait::Borrows];
            let (mut rest, mut i) = (&seen, 0);
            while let Term::Pi { mult, dom, cod, .. } = &**rest {
                let order = if *mult == Mult::Ghost { 0 } else { self.order(dom) };
                all.extend([Trait::Keeps(only(i))].iter().filter(|_| order > 0));
                all.extend([Trait::Lends(only(i))].iter().filter(|_| order > 1));
                (rest, i) = (cod, i + 1);
            }
            // What it gives may be a function without its type showing it.
            if self.order(shown(rest).1) > 0 {
                all.extend([Trait::Keeps(from(i)), Trait::Lends(from(i))]);
            }
            traits.extend(all.iter().map(|t| (*t, Reason { of: Some((own, *t)), when: None })));
        }
        self.bind(name, mult, From::Written(ty), None, Rc::new(traits));
        Ok(())
    }

    /// `ty`, computed as far as [`Judge::order`] looks into it.
    fn computed(&mut self, ty: &TermRef) -> R<TermRef> {
        let _deeper = self.m.enter()?;
        let ty = self.m.whnf(&self.ctx, ty)?;
        Ok(match &*ty {
            Term::Pi { mult, name, dom, cod, span } => {
                let new = if *mult == Mult::Ghost { dom.clone() } else { self.computed(dom)? };
                self.ctx.push(name.clone(), dom.clone(), Mult::Ghost);
                let cod = self.computed(cod)?;
                self.ctx.pop(1);
                mk(Term::Pi { mult: *mult, name: name.clone(), dom: new, cod, span: *span })
            }
            Term::App { fun, arg, span } if matches!(&**fun, Term::Global { name, .. } if &**name == vow_core::builtins::PROC) => {
                mk(Term::App { fun: fun.clone(), arg: self.computed(arg)?, span: *span })
            }
            _ => ty,
        })
    }

    /// 0 for a type that is seen to be none of a function, 1 for that of a function of values, 2 if it takes one of these, 3 for all others
    /// and for what may become any type.
    fn order(&self, ty: &TermRef) -> u8 {
        match &**ty {
            Term::Pi { .. } => {
                let (mut ty, mut most) = (ty, 0);
                while let Term::Pi { mult, dom, cod, .. } = &**ty {
                    if *mult != Mult::Ghost {
                        most = most.max(self.order(dom));
                    }
                    ty = cod;
                }
                // It may have more parameters than it shows.
                if self.order(shown(ty).1) > 0 {
                    3
                } else {
                    (most + 1).min(3)
                }
            }
            Term::Eq { .. } | Term::Type { .. } | Term::Own { .. } => 0,
            _ => match head_of(ty) {
                Term::Global { name, .. } => match self.globals.get(name).map(|g| &g.kind) {
                    Some(Kind::Data { .. } | Kind::DataPending | Kind::BuiltinType) => 0,
                    Some(Kind::Opaque) if &**name == vow_core::builtins::I64 => 0,
                    _ => 3,
                },
                _ => 3,
            },
        }
    }

    /// Brings all variables into the scope of the machine.
    fn open(&mut self) -> R<()> {
        for l in self.ctx.len()..self.vars.len() {
            let v = &self.vars[l];
            let nothing = || sort_term(Sort::Type(0));
            let ty = match &v.from {
                From::Written(ty) => (*ty).clone(),
                From::Equation | From::Field { of: None, .. } => nothing(),
                From::Field { of: Some(of), ctor, index } => {
                    let of = self.m.whnf(&self.ctx, &self.m.shift(of, *index)?)?;
                    let (head, mut args) = spine(&of);
                    let decl = match &*head {
                        Term::Global { name, .. } => match self.globals.get(name).map(|g| &g.kind) {
                            Some(Kind::Data { decl, .. }) => decl,
                            _ => return self.confused(),
                        },
                        _ => return self.confused(),
                    };
                    let Some(field) = decl.ctors.iter().find(|c| c.name == **ctor).and_then(|c| c.fields.get(*index as usize)) else {
                        return self.confused();
                    };
                    args.extend((0..*index).rev().map(var));
                    self.m.rebind(&field.ty, &args, 0)?
                }
            };
            let def = v.value.filter(|t| !self.m.opaque_value(t)).cloned();
            self.ctx.e.push(Entry { name: v.name.clone(), ty, mult: v.mult, def });
            self.who.push(if l < self.f.params.len() { Who::Caller(lvl(l)) } else { Who::Anything });
        }
        Ok(())
    }

    fn confused<T>(&self) -> R<T> {
        Err(Diag::new(E_INTERNAL, self.f.span, "a term that the type checker should have refused"))
    }

    /// The reasons for which a value of the type `ty` is a function.
    fn function_if(&mut self, ty: &TermRef) -> R<Vec<Reason>> {
        self.open()?;
        let open = lacking(&self.m, (&mut self.ctx, &mut self.who), &self.f.assumes, ty, NoFunction::Itself)?;
        Ok(open.map_or(vec![ALWAYS], |of| of.into_iter().map(|p| Reason { of: None, when: Some(p) }).collect()))
    }

    // ----- clashes ------------------------------------------------------------------

    /// Each reason for what `ask` asks among `traits`.
    fn with(traits: &Traits, ask: Ask) -> Vec<Reason> {
        traits.iter().filter(|(of, _)| of.is(ask)).map(|(_, why)| *why).collect()
    }

    /// Writes down that what has one of the reasons `brings` meets what has one of `keeps`.
    fn clash(&mut self, brings: &[Reason], keeps: &[Reason], at: Span) {
        for b in brings {
            self.clashes.extend(keeps.iter().map(|k| (*b, *k, at)));
        }
    }

    /// Why a function that the variable `l` is could have the trait `t`.
    fn variable_could(&mut self, l: u32, t: Trait) -> R<Vec<Reason>> {
        self.open()?;
        let ty = self.m.shift(&self.ctx.e[l as usize].ty, lvl(self.ctx.len()) - l)?;
        self.could(&ty, t.depth())
    }

    /// Why what has the type `ty` is a function of this depth: 1 for any, as one that borrows, 2 for one that takes a function, as one that
    /// keeps, and 3 for one that takes one of these, as one that lends.
    fn could(&mut self, ty: &TermRef, depth: u8) -> R<Vec<Reason>> {
        self.open()?;
        let before = self.ctx.len();
        let why = self.could_in_scope(ty, depth);
        self.ctx.e.truncate(before);
        self.who.truncate(before);
        why
    }

    fn could_in_scope(&mut self, ty: &TermRef, depth: u8) -> R<Vec<Reason>> {
        let mut ty = self.m.whnf(&self.ctx, ty)?;
        if !matches!(&*ty, Term::Pi { .. }) {
            return self.function_if(&ty);
        }
        if depth == 1 {
            return Ok(vec![ALWAYS]);
        }
        let (before, mut why) = (self.ctx.len(), Vec::new());
        while let Term::Pi { mult, dom, cod, .. } = &*ty.clone() {
            if *mult != Mult::Ghost {
                why.extend(self.could_in_scope(dom, depth - 1)?);
            }
            self.ctx.push("_".into(), dom.clone(), Mult::Ghost);
            self.who.push(Who::Anything);
            ty = self.m.whnf(&self.ctx, &unmarked(cod.clone()))?;
        }
        // It may have more parameters than it shows.
        why.extend(self.function_if(&ty)?);
        self.ctx.e.truncate(before);
        self.who.truncate(before);
        Ok(why)
    }

    /// A function with the traits `f` is stored, and who reads it knows nothing of it. One that borrows for sure is refused by own.rs.
    fn stored(&mut self, f: &Traits, at: Span) {
        self.clash(&unsure(f), &[ALWAYS], at);
        self.clash(&Self::with(f, Ask::Lends(ALL)), &[ALWAYS], at);
        self.clash(&[ALWAYS], &Self::with(f, Ask::Keeps(ALL)), at);
    }

    /// The traits of a lambda whose parameters begin at the level `own` and which gives something with the traits `gives`, from what was found
    /// in it since `clashes` and `used`.
    fn traits_of(&mut self, own: u32, gives: &Traits, clashes: usize, used: usize) -> R<Traits> {
        // What it gives waits for more, and so does this one. What was given to it is known to who calls it.
        let from_outside = |r: &Reason| r.of.is_none_or(|(l, _)| l < own);
        let n = i64::from(lvl(self.vars.len()) - own);
        let gives = gives.iter().filter(|(t, r)| *t != Trait::Borrows && from_outside(r));
        let mut traits: Traits = gives.filter_map(|(t, r)| Some((t.moved(n)?, *r))).collect();
        for (b, k, at) in self.clashes.split_off(clashes) {
            let both = Reason::default().only(k).only(b);
            // If the parameter is a function only for some types, it is so only for these.
            let (keeps, rest, of) = match (from_outside(&b), from_outside(&k)) {
                (true, true) => {
                    self.clashes.push((b, k, at));
                    continue;
                }
                // It keeps the one if it is given the other. Who calls it without knowing it never gives it both, except in one.
                (false, false) if b.of.map(|o| o.0) != k.of.map(|o| o.0) => continue,
                (false, false) => (true, ALWAYS, b.of),
                (true, false) => (false, b, k.of),
                (false, true) => (true, k, b.of),
            };
            let Some((l, t)) = of else { return self.confused() };
            let trait_ = if keeps { Trait::Keeps(only(l - own)) } else { Trait::Lends(only(l - own)) };
            let when = match () {
                () if both.when.is_none() => self.variable_could(l, t)?,
                _ => vec![both],
            };
            traits.extend(when.into_iter().map(|w| (trait_, Reason { of: rest.of, when: w.when })));
        }
        let mut outside = self.used.split_off(used);
        outside.sort_unstable();
        outside.dedup();
        for l in outside.into_iter().filter(|l| *l < own) {
            let v = &self.vars[l as usize];
            if matches!(v.mult, Mult::Linear | Mult::Ref) {
                traits.insert((Trait::Borrows, ALWAYS));
            }
            traits.extend(v.traits.iter().filter(|(t, _)| *t == Trait::Borrows));
            if self.lambdas > 1 {
                self.used.push(l);
            }
        }
        Ok(traits)
    }

    // ----- terms --------------------------------------------------------------------

    fn level_of(&self, idx: u32) -> R<usize> {
        match self.vars.len().checked_sub(idx as usize + 1) {
            Some(l) => Ok(l),
            None => self.confused(),
        }
    }

    fn mention(&mut self, l: usize) {
        if self.lambdas > 0 {
            self.used.push(lvl(l));
        }
    }

    fn lambda(&mut self, t: &'a TermRef) -> R<Traits> {
        let (own, clashes, used) = (self.vars.len(), self.clashes.len(), self.used.len());
        let loops = std::mem::take(&mut self.loops);
        self.lambdas += 1;
        let mut body = t;
        while let Term::Lam { mult, name, dom, body: inner, .. } = &**body {
            self.parameter(name, *mult, dom)?;
            body = inner;
        }
        let gives = self.value(body)?;
        let traits = self.traits_of(lvl(own), &gives, clashes, used)?;
        self.lambdas -= 1;
        self.loops = loops;
        self.leave(own);
        Ok(traits)
    }

    /// The traits of the value of `t`; none for what is no function.
    fn value(&mut self, t: &'a TermRef) -> R<Rc<Traits>> {
        let outside = self.vars.len();
        let mut t = t;
        while let Term::Let { mult, name, ty, val, body, run, .. } = &**t {
            let traits = match run {
                _ if *mult == Mult::Ghost => Rc::default(),
                Run::Spawn => self.applied(val, true)?,
                _ => self.value(val)?,
            };
            let Some(ty) = ty else { return self.confused() };
            self.bind(name, *mult, From::Written(ty), Some(val), traits);
            t = body;
        }
        let traits = match &**t {
            Term::Var { idx, .. } => {
                let l = self.level_of(*idx)?;
                self.mention(l);
                self.vars[l].traits.clone()
            }
            Term::Lam { .. } => Rc::new(self.lambda(t)?),
            Term::App { .. } | Term::Global { .. } => self.applied(t, false)?,
            // At run time it is its base.
            Term::EqElim { base, .. } => self.value(base)?,
            Term::Match { scrut, scrut_ty, eq_name, arms, .. } => {
                self.store(scrut)?;
                let (before, mut all) = (self.vars.len(), Rc::<Traits>::default());
                for a in arms {
                    for (i, (name, mult)) in a.binders.iter().zip(&a.mults).enumerate() {
                        self.read(name, *mult, From::Field { of: scrut_ty.as_ref(), ctor: &a.ctor, index: lvl(i) });
                    }
                    if let Some(h) = eq_name {
                        self.read(h, Mult::Ghost, From::Equation);
                    }
                    let one = self.value(&a.body)?;
                    if !one.is_empty() {
                        Rc::make_mut(&mut all).extend(one.iter());
                    }
                    self.leave(before);
                }
                all
            }
            Term::Loop { vars, body, .. } => {
                for v in vars.iter().filter(|v| v.mult != Mult::Ghost) {
                    self.store(&v.init)?;
                }
                for v in vars {
                    self.read(&v.name, v.mult, From::Written(&v.ty));
                }
                self.loops.push((vars.iter().map(|v| v.mult).collect(), Traits::new()));
                self.value(body)?;
                Rc::new(self.loops.pop().map(|l| l.1).unwrap_or_default())
            }
            Term::Continue { args, .. } => {
                let Some(mults) = self.loops.last().map(|l| l.0.clone()) else { return self.confused() };
                self.store_all(args, &mults)?;
                Rc::default()
            }
            Term::Break { value, .. } => {
                let traits = self.value(value)?;
                let Some(l) = self.loops.last_mut() else { return self.confused() };
                l.1.extend(traits.iter());
                Rc::default()
            }
            _ => Rc::default(),
        };
        self.leave(outside);
        Ok(traits)
    }

    fn store(&mut self, t: &'a TermRef) -> R<()> {
        let traits = self.value(t)?;
        self.stored(&traits, t.span());
        Ok(())
    }

    /// Stores those of `args` that exist at run time. Of what is not in `mults` that is not known.
    fn store_all(&mut self, args: impl IntoIterator<Item = &'a TermRef>, mults: &[Mult]) -> R<()> {
        for (i, a) in args.into_iter().enumerate() {
            if mults.get(i) != Some(&Mult::Ghost) {
                self.store(a)?;
            }
        }
        Ok(())
    }

    /// What is known of the name `head`. `None` for what has none, or was read from a field.
    fn head(&self, head: &TermRef) -> R<Option<Head<'g>>> {
        match &**head {
            Term::Global { name, .. } => {
                let globals = self.globals;
                let Some(g) = globals.get(name) else { return self.confused() };
                let arity = match &g.kind {
                    Kind::Fn { arity, .. } | Kind::Proc { arity, .. } | Kind::BuiltinFn { arity } => *arity,
                    Kind::Ctor { data, index } => data.params.len() + data.ctors.get(*index).map_or(0, |c| c.fields.len()),
                    Kind::Prim(op) => op.arity(),
                    _ => usize::MAX,
                };
                let mut params = shown(&g.ty).0;
                params.truncate(arity);
                let limits = match g.kind {
                    Kind::Fn { .. } | Kind::Proc { body: true, .. } => Some(&g.limits[..]),
                    Kind::Proc { body: false, .. } if NO_KEEPERS.contains(&&**name) => Some(&[][..]),
                    _ => None,
                };
                Ok(Some(Head { params, ty: g.ty.clone(), limits }))
            }
            Term::Var { idx, .. } => {
                let l = self.level_of(*idx)?;
                Ok(match self.vars[l].from {
                    From::Written(ty) => {
                        let ty = self.m.shift(ty, idx.saturating_add(1))?;
                        Some(Head { params: shown(&ty).0, ty, limits: None })
                    }
                    _ => None,
                })
            }
            _ => Ok(None),
        }
    }

    /// Whether `t` is a type, or makes one. That does not run.
    fn is_type(&self, head: &TermRef) -> bool {
        let Term::Global { name, .. } = &**head else { return false };
        matches!(self.globals.get(name).map(|g| &g.kind), Some(Kind::Data { .. } | Kind::DataPending | Kind::BuiltinType))
    }

    /// The type of parameter `i` of `h`, in scope of the parameters before it.
    fn type_of_parameter<'t>(h: &'t Head, i: usize) -> Option<&'t TermRef> {
        let mut ty = &h.ty;
        for _ in 0..i {
            let Term::Pi { cod, .. } = &**ty else { return None };
            ty = cod;
        }
        if let Term::Pi { dom, .. } = &**ty {
            Some(dom)
        } else {
            None
        }
    }

    /// `t`, which stands in the type of a function behind its first parameters, with `args` for these.
    fn instance(&self, args: &[&TermRef], t: &TermRef) -> R<TermRef> {
        let args: Vec<TermRef> = args.iter().map(|a| (*a).clone()).collect();
        self.m.rebind(t, &args, 0)
    }

    /// The type of `head`, which is called and has no name, or was read from a field. `None` if it is not written down.
    fn type_of(&mut self, head: &TermRef) -> R<Option<TermRef>> {
        self.open()?;
        let before = self.ctx.len();
        let ty = self.type_in_scope(head);
        self.ctx.e.truncate(before);
        let (Some(mut ty), values) = ty? else { return Ok(None) };
        for v in values.iter().rev() {
            ty = self.m.subst1(&ty, v)?;
        }
        Ok(Some(ty))
    }

    /// The same, in scope of what is bound in `head`, and the values of that, each in scope of those before.
    fn type_in_scope(&mut self, head: &TermRef) -> R<(Option<TermRef>, Vec<TermRef>)> {
        let (mut t, mut values): (TermRef, Vec<TermRef>) = (head.clone(), Vec::new());
        // What `t` is applied to, the last one first, each in the scope that had so many of the values.
        let mut stack: Vec<(TermRef, usize)> = Vec::new();
        let ty = loop {
            t = match &*t.clone() {
                Term::App { .. } => {
                    let (f, of) = parts(&t);
                    stack.extend(of.into_iter().rev().map(|a| (a.clone(), values.len())));
                    f.clone()
                }
                Term::Let { mult, name, ty: Some(ty), val, body, .. } => {
                    let def = Some(val).filter(|t| !self.m.opaque_value(t)).cloned();
                    self.ctx.e.push(Entry { name: name.clone(), ty: ty.clone(), mult: *mult, def });
                    values.push(val.clone());
                    body.clone()
                }
                // It is looked into where it has no arguments.
                Term::Lam { mult, name, dom, body, .. } => {
                    let Some((a, n)) = stack.pop() else { return Ok((None, values)) };
                    let a = self.m.shift(&a, lvl(values.len() - n))?;
                    self.ctx.e.push(Entry { name: name.clone(), ty: dom.clone(), mult: *mult, def: Some(a.clone()) });
                    values.push(a);
                    body.clone()
                }
                Term::Global { name, .. } => break self.globals.get(name).map(|g| g.ty.clone()),
                Term::Var { idx, .. } => match self.ctx.len().checked_sub(*idx as usize + 1) {
                    Some(l) => break Some(self.m.shift(&self.ctx.e[l].ty, idx + 1)?),
                    None => return self.confused(),
                },
                Term::Match { scrut, motive: Some(m), .. } => break Some(self.m.subst1(&m.body, scrut)?),
                Term::Loop { ret, .. } => break Some(ret.clone()),
                Term::EqElim { rhs, motive, proof, .. } => {
                    let apply = |fun: TermRef, arg: &TermRef| std::rc::Rc::new(Term::App { fun, arg: arg.clone(), span: Span::NONE });
                    break Some(apply(apply(motive.clone(), rhs), proof));
                }
                _ => break None,
            };
        };
        let Some(mut ty) = ty else { return Ok((None, values)) };
        while let Some((a, n)) = stack.pop() {
            let Term::Pi { cod, .. } = &*self.m.whnf(&self.ctx, &unmarked(ty))? else { return Ok((None, values)) };
            let a = self.m.shift(&a, lvl(values.len() - n))?;
            ty = self.m.subst1(cod, &a)?;
        }
        Ok((Some(unmarked(ty)), values))
    }

    /// The traits that the result of a call may have, if `all` took part in it: it can be one of them, or one that waits for more with them.
    /// `ty` is its type.
    fn carried(&mut self, all: &[Rc<Traits>], ty: Option<&TermRef>) -> R<Traits> {
        let mut why = BTreeSet::new();
        for (i, a) in all.iter().enumerate() {
            // The first is the function that is called: it has less parameters now. What was given to it can come back within another
            // function, and then it is not known where its parameters are.
            let by = 1 - i64::from(lvl(all.len()));
            for (t, r) in a.iter().filter(|a| **a != (Trait::Borrows, ALWAYS)) {
                why.extend(if i == 0 { t.moved(by) } else { Some(t.anywhere()) }.map(|t| (t, *r)));
                // What was given to it, it may give to others.
                why.extend([(Trait::Lends(ALL), *r)].iter().filter(|_| *t == Trait::Borrows));
            }
        }
        let mut traits = Traits::new();
        for depth in 1..=3 {
            let of_depth: Vec<_> = why.iter().filter(|(t, _)| t.depth() == depth).collect();
            if of_depth.is_empty() {
                continue;
            }
            let when = match ty {
                Some(ty) => self.could(ty, depth)?,
                None => vec![ALWAYS],
            };
            traits.extend(when.iter().flat_map(|w| of_depth.iter().map(move |(t, r)| (*t, r.only(*w)))));
        }
        Ok(traits)
    }

    /// The call `t`, or a function that waits for arguments, and the traits of what it gives. `thread`: it is started on its own.
    fn applied(&mut self, t: &'a TermRef, thread: bool) -> R<Rc<Traits>> {
        let (head, args) = parts(t);
        if self.is_type(head) {
            return Ok(Rc::default());
        }
        let named = self.head(head)?;
        let Some(h) = named.filter(|_| matches!(&**head, Term::Global { .. })) else {
            let f = self.value(head)?;
            let ty = self.type_of(head)?;
            return self.unknown(f, ty, &args, thread);
        };
        let n = h.params.len();
        if args.len() < n {
            return self.waiting(&h, &args).map(Rc::new);
        }
        let Some(limits) = h.limits else {
            self.store_all(args.iter().copied(), &h.params)?;
            return Ok(Rc::default());
        };
        let given = self.arguments(&h, &args)?;
        for l in limits.iter().filter(|l| (l.param as usize) < n) {
            self.limit(l, &given, &args)?;
        }
        if thread {
            self.started(&given, &args);
        }
        let (ret, mut traits) = (result(&h.ty, n), Traits::new());
        let ty = if self.order(ret) > 0 { Some(self.instance(&args[..n], ret)?) } else { None };
        if ty.is_some() && given.iter().any(|g| !g.is_empty()) {
            traits = self.carried(&[vec![Rc::default()], given].concat(), ty.as_ref())?;
        }
        self.of_result(limits, n, &args, &mut traits)?;
        if args.len() == n {
            return Ok(Rc::new(traits));
        }
        self.unknown(Rc::new(traits), ty, &args[n..], false)
    }

    /// Adds to `traits` what the list of a declaration with `n` parameters says of what it gives.
    fn of_result(&mut self, limits: &[Limit], n: usize, args: &[&TermRef], traits: &mut Traits) -> R<()> {
        for l in limits.iter().filter(|l| l.param as usize == n) {
            let why = match l.with {
                Some(With::Type(w)) if (w as usize) < args.len() => self.function_if(args[w as usize])?,
                _ => vec![ALWAYS],
            };
            let t = match l.not {
                Not::Keep(p) => Trait::Keeps(p),
                Not::Lend(p) => Trait::Lends(p),
                Not::Borrow => continue,
            };
            traits.extend(why.into_iter().map(|r| (t, r)));
        }
        Ok(())
    }

    /// The traits of the first arguments of `h`.
    fn arguments(&mut self, h: &Head, args: &[&'a TermRef]) -> R<Vec<Rc<Traits>>> {
        args.iter().zip(&h.params).map(|(a, mult)| if *mult == Mult::Ghost { Ok(Rc::default()) } else { self.value(a) }).collect()
    }

    /// A thread has what it is given for as long as it runs.
    fn started(&mut self, given: &[Rc<Traits>], args: &[&TermRef]) {
        for (g, a) in given.iter().zip(args) {
            self.clash(&unsure(g), &[ALWAYS], a.span());
        }
    }

    /// A call of something with the traits `f` and the type `ty`, of which nobody knows what it does: it may give each argument to each
    /// other, and keep it.
    fn unknown(&mut self, f: Rc<Traits>, ty: Option<TermRef>, args: &[&'a TermRef], thread: bool) -> R<Rc<Traits>> {
        let (mut ty, mut all) = (ty, vec![f]);
        // Mostly the type shows all parameters as it is written.
        let written = ty.take_if(|ty| shown(ty).0.len() >= args.len());
        if let Some(ty) = &written {
            for (a, mult) in args.iter().zip(shown(ty).0) {
                all.push(if mult == Mult::Ghost { Rc::default() } else { self.value(a)? });
            }
        }
        for a in args.iter().filter(|_| written.is_none()) {
            let whole = match ty {
                Some(t) if matches!(&*t, Term::Pi { .. }) => Some(t),
                Some(t) => {
                    self.open()?;
                    Some(self.m.whnf(&self.ctx, &unmarked(t))?)
                }
                None => None,
            };
            let (mult, cod) = match whole.as_deref() {
                Some(Term::Pi { mult, cod, .. }) => (*mult, Some(cod)),
                _ => (Mult::Many, None),
            };
            all.push(if mult == Mult::Ghost { Rc::default() } else { self.value(a)? });
            ty = match cod {
                Some(cod) => Some(self.m.subst1(cod, a)?),
                None => None,
            };
        }
        if all.iter().all(|a| a.is_empty()) {
            return Ok(Rc::default());
        }
        for (i, a) in args.iter().enumerate().filter(|(i, _)| !all[i + 1].is_empty()) {
            let (own, given) = (only(lvl(i)), all[i + 1].clone());
            self.clash(&Self::with(&all[0], Ask::Lends(own)), &Self::with(&given, Ask::Keeps(ALL)), a.span());
            let brings: Vec<Reason> = given.iter().filter(|(t, _)| !t.is(Ask::Keeps(ALL))).map(|(_, r)| *r).collect();
            if !brings.is_empty() {
                let who: BTreeSet<Reason> = all
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i + 1)
                    .flat_map(|(j, b)| Self::with(b, Ask::Keeps(if j == 0 { own } else { ALL })))
                    .collect();
                self.clash(&brings, &who.into_iter().collect::<Vec<_>>(), a.span());
            }
        }
        if thread {
            let at = args.first().map_or(self.f.span, |a| a.span());
            self.clash(&unsure(&all[0].clone()), &[ALWAYS], at);
            self.started(&all[1..], args);
        }
        let ty = match &written {
            Some(t) => Some(self.instance(args, result(t, args.len()))?),
            None => ty.map(unmarked),
        };
        if ty.as_ref().is_some_and(|ty| self.order(ty) == 0) {
            return Ok(Rc::default());
        }
        self.carried(&all, ty.as_ref()).map(Rc::new)
    }

    /// What `l`, which a declaration says, means for the arguments `given`. Of a type that is still to come it is expected that it is one of a
    /// function.
    fn limit(&mut self, l: &Limit, given: &[Rc<Traits>], args: &[&'a TermRef]) -> R<()> {
        let (Some(a), Some(at)) = (given.get(l.param as usize), args.get(l.param as usize)) else { return Ok(()) };
        let is = Self::with(
            a,
            match l.not {
                Not::Borrow => Ask::Borrows,
                Not::Lend(p) => Ask::Lends(p),
                Not::Keep(p) => Ask::Keeps(p),
            },
        );
        if is.is_empty() {
            return Ok(());
        }
        let other = match l.with {
            Some(With::Type(t)) if (t as usize) < args.len() => self.function_if(args[t as usize])?,
            Some(With::Keeps(k, p)) => given.get(k as usize).map_or(vec![ALWAYS], |g| Self::with(g, Ask::Keeps(p))),
            _ => vec![ALWAYS],
        };
        match l.not {
            Not::Keep(_) => self.clash(&other, &is, at.span()),
            _ => self.clash(&is, &other, at.span()),
        }
        Ok(())
    }

    /// The traits of the name `h` with the arguments `args`, which waits for more.
    fn waiting(&mut self, h: &Head<'g>, args: &[&'a TermRef]) -> R<Traits> {
        let n = args.len();
        let to_come = |i: usize| i >= n && h.params.get(i).is_some_and(|m| *m != Mult::Ghost);
        // What it does with each parameter that is still to come, and the type that it depends on, if that is there.
        let mut does: BTreeSet<(usize, bool, Option<usize>)> = BTreeSet::new();
        let Some(limits) = h.limits else {
            self.store_all(args.iter().copied(), &h.params)?;
            for i in (n..h.params.len()).filter(|i| to_come(*i)) {
                does.extend([(i, true, None), (i, false, None)]);
            }
            return self.of_types(h, args, &does);
        };
        let given = self.arguments(h, args)?;
        let mut traits = Traits::new();
        let place = |i: usize| only(lvl(i - n));
        for l in limits.iter().filter(|l| (l.param as usize) < h.params.len()) {
            let p = l.param as usize;
            let function = if let Some(With::Keeps(k, q)) = l.with { Some((k as usize, q)) } else { None };
            match function {
                // It gives what it has to the one that is still to come.
                Some((k, _)) if p < n && to_come(k) => {
                    let gives = match l.not {
                        Not::Borrow => unsure(&given[p]),
                        Not::Lend(q) => Self::with(&given[p], Ask::Lends(q)),
                        Not::Keep(_) => Vec::new(),
                    };
                    traits.extend(gives.into_iter().map(|r| (Trait::Lends(place(k)), r)));
                }
                _ if p < n => self.limit(l, &given, args)?,
                Some((k, q)) if k < n => {
                    traits.extend(Self::with(&given[k], Ask::Keeps(q)).into_iter().map(|r| (Trait::Keeps(place(p)), r)))
                }
                // The other argument is to come, too: who calls this sees to it.
                Some((k, _)) if k != p => {}
                _ => {
                    let of_type = if let Some(With::Type(t)) = l.with { Some(t as usize).filter(|t| *t < n) } else { None };
                    does.insert((p, !matches!(l.not, Not::Keep(_)), of_type));
                }
            }
        }
        let more = h.params.len() - n;
        let mut later = Traits::new();
        self.of_result(limits, h.params.len(), args, &mut later)?;
        // It has what it was given, and what it gives may be that.
        if self.order(result(&h.ty, h.params.len())) > 0 {
            for (t, r) in given.iter().flat_map(|g| g.iter()).filter(|g| **g != (Trait::Borrows, ALWAYS)) {
                later.insert((if *t == Trait::Borrows { Trait::Lends(ALL) } else { *t }, *r));
            }
        }
        traits.extend(given.iter().flat_map(|g| unsure(g)).map(|r| (Trait::Borrows, r)));
        for (t, r) in later {
            traits.extend(t.moved(i64::from(lvl(more))).map(|t| (t, r)));
        }
        traits.extend(self.of_types(h, args, &does)?);
        Ok(traits)
    }

    /// The traits of `h` for what it does with a parameter that is to come: it keeps what is given for it, or gives it what borrows. The type of that has to be one of a function that could be so.
    fn of_types(&mut self, h: &Head, args: &[&TermRef], does: &BTreeSet<(usize, bool, Option<usize>)>) -> R<Traits> {
        let mut traits = Traits::new();
        for (i, keeps, of_type) in does {
            let Some(ty) = Self::type_of_parameter(h, *i) else { return self.confused() };
            // It keeps any function, and lends to one that keeps.
            let depth = if *keeps { 1 } else { 2 };
            if self.order(ty) < depth {
                continue;
            }
            let more = lvl(i - args.len());
            let mut vals = args.iter().map(|a| self.m.shift(a, more)).collect::<R<Vec<_>>>()?;
            vals.extend((0..more).rev().map(var));
            let ty = self.m.rebind(ty, &vals, 0)?;
            self.open()?;
            let before = self.ctx.len();
            for _ in 0..more {
                self.ctx.push("_".into(), sort_term(Sort::Type(0)), Mult::Ghost);
                self.who.push(Who::Anything);
            }
            let why = self.could_in_scope(&ty, depth);
            self.ctx.e.truncate(before);
            self.who.truncate(before);
            let mut why = why?;
            if let (Some(w), true) = (of_type, why.contains(&ALWAYS)) {
                why = self.function_if(args[*w])?;
            }
            let place = only(lvl(i - args.len()));
            traits.extend(why.into_iter().map(|r| (if *keeps { Trait::Keeps(place) } else { Trait::Lends(place) }, r)));
        }
        Ok(traits)
    }
}

/// The reasons for which `f` borrows, but for that it does in any case. Such a one is refused by own.rs where it could get to somewhere else.
fn unsure(f: &Traits) -> Vec<Reason> {
    f.iter().filter(|(t, r)| *t == Trait::Borrows && *r != ALWAYS).map(|(_, r)| *r).collect()
}
