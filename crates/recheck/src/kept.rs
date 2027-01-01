//! Rule 9 of docs/LANGUAGE.md 7.2 for what is called and keeps what it is given: in a stored function, for a thread, in a channel. Its type
//! does not show this, so a declaration says which functions it may not be given (`FnDecl::limits`). This is the judge of that list. It
//! believes it only of declarations that were judged, or are being judged with this one.
//!
//! A function has traits ([`Trait`]), each for a [`Reason`]: for sure, or if the function given for a parameter has one, and both maybe only
//! if some type is that of a function. [`Judge`] walks through a body and writes down each *clash*: two sets of reasons, and when one of
//! each holds a function that borrows gets to where it is kept. What depends on the parameters of a lambda becomes traits of that at its
//! end. Everything else has to be in the list of the declaration, and is looked up there where it is found.
//!
//! What is stored has no trait, which is asked there, so what is read from somewhere has none. What a call gives has those of all that took
//! part in it, if its type is that of a function with such a trait. Whether a function brings together two that it is given is no trait and
//! does not go along ([`Joins`]): it has to be expected of each one that is not looked into.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use vow_core::{Diag, Does, FnDecl, Limit, Mult, Name, NoFunction, Not, Nth, Run, Sort, Span, Term, TermRef, With};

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
    /// It keeps a function that it is given for this one, or gives it to one that could.
    Keeps(Nth),
    /// It gives a function that borrows, or one that gives keepers, to a function that it is given for the first one, which gets it for the
    /// second one.
    Lends(Nth, Nth),
    /// It gives a function that keeps, or one that lends, to the function for the first one, which gets it for the second one.
    Gives(Nth, Nth),
    /// It brings together what it is given for the two, and the second could keep the first. Only asked, never had.
    Joins(Nth, Nth),
}

impl std::convert::From<Not> for Trait {
    fn from(not: Not) -> Trait {
        match not.does {
            Does::Borrow => Trait::Borrows,
            Does::Keep => Trait::Keeps(not.at),
            Does::Lend => Trait::Lends(not.at, not.of),
            Does::Give => Trait::Gives(not.at, not.of),
            Does::Hand => Trait::Joins(not.at, not.of),
        }
    }
}

impl Trait {
    /// Whether one that has this trait may have `asked`.
    fn is(self, asked: Trait) -> bool {
        match (self, asked) {
            (Trait::Borrows, Trait::Borrows) => true,
            (Trait::Keeps(p), Trait::Keeps(q)) => overlap(p, q),
            (Trait::Lends(p, a), Trait::Lends(q, b)) | (Trait::Gives(p, a), Trait::Gives(q, b)) => overlap(p, q) && overlap(a, b),
            _ => false,
        }
    }

    /// Whether who forbids this one forbids `part`, too.
    fn says(self, part: Trait) -> bool {
        match (self, part) {
            (Trait::Borrows, Trait::Borrows) => true,
            (Trait::Keeps(p), Trait::Keeps(q)) => within(q, p),
            (Trait::Lends(p, a), Trait::Lends(q, b))
            | (Trait::Gives(p, a), Trait::Gives(q, b))
            | (Trait::Joins(p, a), Trait::Joins(q, b)) => within(q, p) && within(b, a),
            _ => false,
        }
    }

    /// The same of a function with `by` more parameters in front.
    fn moved(self, by: i64) -> Option<Trait> {
        Some(match self {
            Trait::Borrows => self,
            Trait::Keeps(p) => Trait::Keeps(moved(p, by)?),
            Trait::Lends(p, q) => Trait::Lends(moved(p, by)?, q),
            Trait::Gives(p, q) => Trait::Gives(moved(p, by)?, q),
            Trait::Joins(p, q) => Trait::Joins(moved(p, by)?, moved(q, by)?),
        })
    }

    /// The trait of a function that clashes with one that is given for its parameter `p` and has this one.
    fn taken(self, p: Nth) -> Trait {
        match self {
            Trait::Borrows => Trait::Keeps(p),
            Trait::Keeps(q) | Trait::Gives(q, _) => Trait::Lends(p, q),
            Trait::Lends(q, _) => Trait::Gives(p, q),
            Trait::Joins(..) => Trait::Gives(p, ALL),
        }
    }

    /// Whether it brings what another one keeps, and not the other way round.
    fn brings(self) -> bool {
        matches!(self, Trait::Borrows | Trait::Lends(..))
    }

    /// The depth of the types of functions that can have it.
    fn depth(self) -> u8 {
        match self {
            Trait::Borrows => 1,
            Trait::Keeps(_) => 2,
            Trait::Lends(..) | Trait::Joins(..) => 3,
            Trait::Gives(..) => 4,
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
    /// This one, and only for the type of `other`. A part of the reasons is enough to refuse.
    fn only(self, other: Reason) -> Reason {
        Reason { of: self.of, when: self.when.or(other.when) }
    }

    /// This one and `other`. Of two that are given the first one is left.
    fn with(self, other: Reason) -> Reason {
        Reason { of: self.of.or(other.of), when: self.when.or(other.when) }
    }
}

type Reasons = BTreeSet<Reason>;

/// What a list says of what is given for a reason.
#[derive(Default)]
struct Said {
    r: Reason,
    /// It may not be given at all.
    alone: bool,
    /// Not if one of these types is that of a function.
    types: Vec<u32>,
    /// Not if what is given for one of these parameters has such a trait.
    also: BTreeMap<u32, Vec<Trait>>,
}

impl Said {
    /// Whether it may not be given if `other` is so, too.
    fn with(&self, other: &Reason) -> bool {
        other.when.is_some_and(|w| self.types.contains(&w))
            || other.of.is_some_and(|(l, t)| self.also.get(&l).is_some_and(|all| all.iter().any(|a| a.says(t))))
    }
}

fn always() -> Reasons {
    BTreeSet::from([ALWAYS])
}

/// Whether a function brings together two that it is given.
#[derive(Clone, Default, PartialEq)]
enum Joins {
    /// It could.
    #[default]
    Unseen,
    /// It is the one given for the parameter at this level.
    Given(u32),
    /// It does so only with these of its first parameters, of which there are so many.
    Only(u32, BTreeSet<(Nth, Nth, Reason)>),
}

/// The traits of a function, each with its reasons.
#[derive(Clone, Default)]
struct Traits {
    all: BTreeSet<(Trait, Reason)>,
    joins: Joins,
}

impl Traits {
    fn is_empty(&self) -> bool {
        self.all.is_empty()
    }

    /// Why it has a trait like `asked`.
    fn why(&self, asked: Trait) -> Reasons {
        let like = self.all.iter().filter(|(t, _)| t.is(asked));
        like.map(|(_, r)| match (r.of, asked, &self.joins) {
            // What was given is asked for no more than that.
            (Some((l, Trait::Lends(p, ALL))), Trait::Lends(_, q), Joins::Given(me)) if l == *me => {
                Reason { of: Some((l, Trait::Lends(p, q))), ..*r }
            }
            (Some((l, Trait::Gives(p, ALL))), Trait::Gives(_, q), Joins::Given(me)) if l == *me => {
                Reason { of: Some((l, Trait::Gives(p, q))), ..*r }
            }
            _ => *r,
        })
        .collect()
    }

    /// Why it has one that brings, or one that keeps.
    fn side(&self, brings: bool) -> Reasons {
        self.all.iter().filter(|(t, _)| t.brings() == brings).map(|(_, r)| *r).collect()
    }

    /// The reasons for which it borrows, but for that it does in any case. Such a one is refused by own.rs where it could get to somewhere
    /// else.
    fn unsure(&self) -> Reasons {
        self.all.iter().filter(|(t, r)| *t == Trait::Borrows && *r != ALWAYS).map(|(_, r)| *r).collect()
    }

    /// The traits that something can have in which this one is: itself, or one that gives it to others. Where its parameters are then, is not
    /// known.
    fn wrapped(&self) -> impl Iterator<Item = (Trait, Reason)> + '_ {
        self.all.iter().filter(|a| **a != (Trait::Borrows, ALWAYS)).flat_map(|(t, r)| {
            let (one, two) = match t {
                Trait::Borrows => (Trait::Borrows, Trait::Lends(ALL, ALL)),
                Trait::Lends(..) => (Trait::Lends(ALL, ALL), Trait::Lends(ALL, ALL)),
                _ => (Trait::Keeps(ALL), Trait::Gives(ALL, ALL)),
            };
            [(one, *r), (two, *r)]
        })
    }

    /// The traits of one that is this or `other`.
    fn or(&mut self, other: &Traits) {
        self.all.extend(&other.all);
        self.joins = match (std::mem::take(&mut self.joins), &other.joins) {
            (Joins::Only(n, mut a), Joins::Only(m, b)) if n == *m => {
                a.extend(b);
                Joins::Only(n, a)
            }
            (a, b) if a == *b => a,
            _ => Joins::Unseen,
        };
    }
}

/// If one of each hold, a function that borrows is kept: it is one of the first that brings it, one of the second that keeps it, and one of
/// the third that brings the two together.
type Clash = (Reasons, Reasons, Reasons);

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
    /// Those in the lambda that is walked through, each once, with the first place.
    clashes: BTreeMap<Clash, Span>,
    /// The first that is not in the list.
    wrong: Option<Diag>,
    /// The levels of the variables that were used, for the lambdas around.
    used: Vec<u32>,
    lambdas: usize,
    /// How the variables of each loop are passed, and the traits of what it gives.
    loops: Vec<(Vec<Mult>, Option<Rc<Traits>>)>,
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
    let with = match (said.with, need.with) {
        (Some(With::Also(k, a)), Some(With::Also(j, b))) => k == j && Trait::from(a).says(b.into()),
        (None, _) => true,
        (a, b) => a == b,
    };
    said.param == need.param && Trait::from(said.not).says(need.not.into()) && with
}

/// Checks that the list of `f`, whose body was accepted otherwise, says all that its body needs.
///
/// The types of parameters are first taken as they are written, which is enough for nearly all. Such a type may be another name of `i64`,
/// or a call that gives `i64`, and then more is asked than has to be: what falls short is judged once more with these types computed.
///
/// Says how many steps it took.
pub(crate) fn check(globals: &Globals, f: &FnDecl) -> R<u64> {
    judge(globals, f, false).or_else(|e| judge(globals, f, true).map_err(|_| e))
}

fn judge(globals: &Globals, f: &FnDecl, computes: bool) -> R<u64> {
    let mut j = Judge {
        computes,
        globals,
        m: Machine::new(globals, FUEL, f.span),
        f,
        vars: Vec::new(),
        ctx: Ctx::default(),
        who: Vec::new(),
        clashes: BTreeMap::new(),
        wrong: None,
        used: Vec::new(),
        lambdas: 0,
        loops: Vec::new(),
    };
    for p in &f.params {
        j.parameter(&p.name, p.mult, &p.ty)?;
    }
    let gives = j.value(&f.body)?;
    if let Some(wrong) = j.wrong {
        return Err(wrong);
    }
    // What the result does has to be said as of one more parameter. What was given to `f`, its caller knows.
    let asked = |r: &Reason| matches!(r.of, Some((_, t)) if !matches!(t, Trait::Joins(..)));
    for (t, r) in gives.all.iter().filter(|(t, r)| *t != Trait::Borrows && !asked(r)) {
        j.m.tick(1)?;
        if !j.says((lvl(f.params.len()), *t), [r.when, None]) {
            let does = if !t.brings() { "keeps" } else { "gives others to" };
            let msg = format!("`{}` gives a function that {does} functions that it is given, and does not say so", f.name);
            return Err(Diag::new(E_OWN_FUNCTION, f.body.span(), msg));
        }
    }
    Ok(FUEL - j.m.left())
}

impl<'g, 'a> Judge<'g, 'a> {
    /// The entries of the list for the parameter `param`. The list is in the order of the parameters. If it is not, something is not found,
    /// and the declaration is refused.
    fn entries(&self, param: u32) -> impl Iterator<Item = &'a Limit> {
        let first = self.f.limits.partition_point(|l| l.param < param);
        self.f.limits[first..].iter().take_while(move |l| l.param == param)
    }

    /// Whether the list says that nothing with this trait may be given for this parameter, in general or for one of these types.
    fn says(&self, (param, t): (u32, Trait), types: [Option<u32>; 2]) -> bool {
        self.entries(param).any(|l| {
            let when = match l.with {
                None => true,
                Some(With::Type(w)) => types.contains(&Some(w)),
                Some(With::Also(..)) => false,
            };
            when && Trait::from(l.not).says(t)
        })
    }

    /// What the list says of the reason `r`.
    fn said(&self, r: Reason) -> Said {
        let mut said = Said { r, ..Said::default() };
        let Some((param, t)) = r.of else { return said };
        for l in self.entries(param).filter(|l| Trait::from(l.not).says(t)) {
            match l.with {
                None => said.alone = true,
                Some(With::Type(w)) => said.types.push(w),
                Some(With::Also(k, not)) => said.also.entry(k).or_default().push(not.into()),
            }
        }
        said
    }

    /// Looks for a clash that the declaration does not say of its parameters: of one of each of these reasons, an entry of the list may ask for
    /// no more than these three. Of what it assumes of its types nothing is a reason.
    fn compare(&mut self, (brings, keeps, joins): &Clash, at: Span) -> R<()> {
        let all = || [brings, keeps, joins].into_iter().flatten();
        self.m.tick(all().map(|r| r.of.map_or(1, |o| 1 + self.entries(o.0).count() as u64)).sum())?;
        // Of one that may not be given anyway nothing more has to be said.
        let [brings, keeps, joins] =
            [brings, keeps, joins].map(|all| all.iter().map(|r| self.said(*r)).filter(|s| !s.alone).collect::<Vec<_>>());
        for b in &brings {
            for k in &keeps {
                self.m.tick(joins.len() as u64)?;
                for j in &joins {
                    let three = [b, k, j];
                    if !three.iter().any(|one| three.iter().any(|other| one.with(&other.r))) {
                        self.wrong = Some(Diag::new(E_OWN_FUNCTION, at, self.complaint(&b.r, &k.r.with(j.r))));
                        return Ok(());
                    }
                }
            }
        }
        Ok(())
    }

    fn complaint(&self, brings: &Reason, keeps: &Reason) -> String {
        let name = |l: u32| self.f.params.get(l as usize).map_or("_", |p| &p.name);
        let first = match brings.of {
            None => "a function that borrows, or that gives one to what it is given,".to_string(),
            Some((l, _)) => format!("the function given for `{}`, if it borrows or lends,", name(l)),
        };
        let second = match (keeps.of, keeps.when.or(brings.when)) {
            (None, None) => "is or could be kept here".to_string(),
            (Some((l, Trait::Joins(..))), _) => format!("is kept here if `{}` gives it to another one", name(l)),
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
        let (own, mut traits) = (lvl(self.vars.len()), Traits::default());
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
                all.extend([Trait::Lends(only(i), ALL)].iter().filter(|_| order > 1));
                all.extend([Trait::Gives(only(i), ALL)].iter().filter(|_| order > 2));
                (rest, i) = (cod, i + 1);
            }
            // What it gives may be a function without its type showing it.
            if self.order(shown(rest).1) > 0 {
                all.extend([Trait::Keeps(from(i)), Trait::Lends(from(i), ALL), Trait::Gives(from(i), ALL)]);
            }
            traits.all.extend(all.iter().map(|t| (*t, Reason { of: Some((own, *t)), when: None })));
            traits.joins = Joins::Given(own);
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

    /// 0 for a type that is seen to be none of a function, 1 for that of a function of values, 2 if it takes one of these, 3 if it
    /// takes one of those, and 4 for all others and for what may become any type.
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
                    4
                } else {
                    (most + 1).min(4)
                }
            }
            Term::Eq { .. } | Term::Type { .. } | Term::Own { .. } => 0,
            _ => match head_of(ty) {
                Term::Global { name, .. } => match self.globals.get(name).map(|g| &g.kind) {
                    Some(Kind::Data { .. } | Kind::DataPending | Kind::BuiltinType) => 0,
                    Some(Kind::Opaque) if &**name == vow_core::builtins::I64 => 0,
                    _ => 4,
                },
                _ => 4,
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
    fn function_if(&mut self, ty: &TermRef) -> R<Reasons> {
        self.open()?;
        let open = lacking(&self.m, (&mut self.ctx, &mut self.who), &self.f.assumes, ty, NoFunction::Itself)?;
        Ok(open.map_or_else(always, |of| of.into_iter().map(|p| Reason { of: None, when: Some(p) }).collect()))
    }

    // ----- clashes ------------------------------------------------------------------

    /// Writes down that what has one of the reasons `brings` meets what has one of `keeps`.
    fn clash(&mut self, brings: Reasons, keeps: Reasons, at: Span) -> R<()> {
        self.clash_if((brings, keeps, always()), at)
    }

    /// The same for two that only meet if something brings them together, with the reasons for that as the third.
    fn clash_if(&mut self, clash: Clash, at: Span) -> R<()> {
        if clash.0.is_empty() || clash.1.is_empty() || clash.2.is_empty() || self.wrong.is_some() {
            return Ok(());
        }
        self.m.tick((clash.0.len() + clash.1.len() + clash.2.len()) as u64)?;
        if self.clashes.contains_key(&clash) {
            return Ok(());
        }
        if self.lambdas == 0 {
            self.compare(&clash, at)?;
        }
        self.clashes.insert(clash, at);
        Ok(())
    }

    /// Why a function that the variable `l` is could have the trait `t`.
    fn variable_could(&mut self, l: u32, t: Trait) -> R<Reasons> {
        self.open()?;
        let ty = self.m.shift(&self.ctx.e[l as usize].ty, lvl(self.ctx.len()) - l)?;
        self.could(&ty, t.depth())
    }

    /// Why what has the type `ty` is a function of this depth: 1 for any, as one that borrows, 2 for one that takes a function, as one that
    /// keeps, 3 for one that takes one of these, as one that lends, and 4 for one that takes one of those.
    fn could(&mut self, ty: &TermRef, depth: u8) -> R<Reasons> {
        self.open()?;
        let before = self.ctx.len();
        let why = self.could_in_scope(ty, depth);
        self.ctx.e.truncate(before);
        self.who.truncate(before);
        why
    }

    fn could_in_scope(&mut self, ty: &TermRef, depth: u8) -> R<Reasons> {
        let mut ty = self.m.whnf(&self.ctx, ty)?;
        if !matches!(&*ty, Term::Pi { .. }) {
            return self.function_if(&ty);
        }
        if depth == 1 {
            return Ok(always());
        }
        let (before, mut why) = (self.ctx.len(), Reasons::new());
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
    fn stored(&mut self, f: &Traits, at: Span) -> R<()> {
        if f.is_empty() {
            return Ok(());
        }
        self.clash(f.unsure(), always(), at)?;
        self.clash(f.why(Trait::Lends(ALL, ALL)), always(), at)?;
        self.clash(always(), f.side(false), at)
    }

    /// The traits of a lambda whose parameters begin at the level `own` and which gives something with the traits `gives`, from the clashes in
    /// it and what it used since `used`. Those clashes that have nothing to do with its parameters are left.
    fn traits_of(&mut self, own: u32, gives: &Traits, used: usize) -> R<Traits> {
        // What it gives waits for more, and so does this one. What was given to it is known to who calls it.
        let from_outside = |r: &Reason| r.of.is_none_or(|(l, _)| l < own);
        let n = lvl(self.vars.len()) - own;
        let later = gives.all.iter().filter(|(t, r)| *t != Trait::Borrows && from_outside(r));
        let mut traits: BTreeSet<(Trait, Reason)> = later.filter_map(|(t, r)| Some((t.moved(n.into())?, *r))).collect();
        let (mut joins, mut left) = (BTreeSet::new(), BTreeMap::new());
        for ((brings, keeps, why), at) in std::mem::take(&mut self.clashes) {
            self.m.tick((brings.len() + keeps.len()) as u64)?;
            let (b_out, b_own): (Reasons, Reasons) = brings.into_iter().partition(from_outside);
            let (k_out, k_own): (Reasons, Reasons) = keeps.into_iter().partition(from_outside);
            let (b_own, k_own) = (self.by_parameter(own, &b_own)?, self.by_parameter(own, &k_own)?);
            let pairs = b_own.len() * (k_out.len() + k_own.len()) + k_own.len() * b_out.len();
            self.m.tick((pairs * why.len()) as u64)?;
            // One of its own with one from around: it has a trait if that one is so, or, if that is so anyway, if the two are brought together.
            for (mine, others) in [(&b_own, &k_out), (&k_own, &b_out)] {
                let others: Reasons = others.iter().flat_map(|o| why.iter().map(|j| o.with(*j))).collect();
                for ((_, taken, _), when) in mine {
                    traits.extend(others.iter().flat_map(|o| when.iter().map(|w| (*taken, o.only(*w)))));
                }
            }
            // Two of its own: whoever calls it must not give it both. That is written down for two parameters of which one brings and the
            // other one keeps, and otherwise the first one alone is enough. What brings them together is never a parameter of a lambda.
            for ((p, taken, b_brings), when) in &b_own {
                for ((q, _, k_brings), when_k) in &k_own {
                    let types = when.iter().flat_map(|w| when_k.iter().map(|k| w.only(*k)));
                    let reasons = types.flat_map(|t| why.iter().map(move |j| t.with(*j)));
                    match (b_brings, k_brings) {
                        (true, false) if p != q => joins.extend(reasons.map(|r| (only(*p), only(*q), r))),
                        (false, true) if p != q => joins.extend(reasons.map(|r| (only(*q), only(*p), r))),
                        _ => traits.extend(reasons.map(|r| (*taken, r))),
                    }
                }
            }
            if !b_out.is_empty() && !k_out.is_empty() {
                left.entry((b_out, k_out, why)).or_insert(at);
            }
        }
        self.clashes = left;
        let mut outside = self.used.split_off(used);
        outside.sort_unstable();
        outside.dedup();
        for l in outside.into_iter().filter(|l| *l < own) {
            let v = &self.vars[l as usize];
            if matches!(v.mult, Mult::Linear | Mult::Ref) {
                traits.insert((Trait::Borrows, ALWAYS));
            }
            traits.extend(v.traits.all.iter().filter(|(t, _)| *t == Trait::Borrows));
            if self.lambdas > 1 {
                self.used.push(l);
            }
        }
        Ok(Traits { all: traits, joins: Joins::Only(n, joins) })
    }

    /// What the reasons `own`, all of parameters of the lambda that begins at the level `first`, come to: for which parameter, the trait of the
    /// lambda that clashes with it, and whether it brings. With the types for which that parameter is a function of this kind.
    #[allow(clippy::type_complexity)]
    fn by_parameter(&mut self, first: u32, own: &Reasons) -> R<BTreeMap<(u32, Trait, bool), Reasons>> {
        let mut all: BTreeMap<(u32, Trait, bool), Reasons> = BTreeMap::new();
        for r in own {
            let Some((l, t)) = r.of else { continue };
            let p = l - first;
            let key = (p, t.taken(only(p)), t.brings());
            if let Some(w) = r.when {
                all.entry(key).or_default().insert(Reason { of: None, when: Some(w) });
            } else if !all.get(&key).is_some_and(|a| a.contains(&ALWAYS)) {
                let when = self.variable_could(l, t)?;
                if !when.is_empty() {
                    all.entry(key).or_default().extend(when);
                }
            }
        }
        Ok(all)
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
        let (own, used) = (self.vars.len(), self.used.len());
        let around = std::mem::take(&mut self.clashes);
        let loops = std::mem::take(&mut self.loops);
        self.lambdas += 1;
        let mut body = t;
        while let Term::Lam { mult, name, dom, body: inner, .. } = &**body {
            self.parameter(name, *mult, dom)?;
            body = inner;
        }
        let gives = self.value(body)?;
        let traits = self.traits_of(lvl(own), &gives, used)?;
        self.lambdas -= 1;
        for (clash, at) in std::mem::replace(&mut self.clashes, around) {
            self.clash_if(clash, at)?;
        }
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
                let (before, mut all) = (self.vars.len(), None);
                for a in arms {
                    for (i, (name, mult)) in a.binders.iter().zip(&a.mults).enumerate() {
                        self.read(name, *mult, From::Field { of: scrut_ty.as_ref(), ctor: &a.ctor, index: lvl(i) });
                    }
                    if let Some(h) = eq_name {
                        self.read(h, Mult::Ghost, From::Equation);
                    }
                    let one = self.value(&a.body)?;
                    self.either(&mut all, one)?;
                    self.leave(before);
                }
                all.unwrap_or_default()
            }
            Term::Loop { vars, body, .. } => {
                for v in vars.iter().filter(|v| v.mult != Mult::Ghost) {
                    self.store(&v.init)?;
                }
                for v in vars {
                    self.read(&v.name, v.mult, From::Written(&v.ty));
                }
                self.loops.push((vars.iter().map(|v| v.mult).collect(), None));
                self.value(body)?;
                self.loops.pop().and_then(|l| l.1).unwrap_or_default()
            }
            Term::Continue { args, .. } => {
                let Some(mults) = self.loops.last().map(|l| l.0.clone()) else { return self.confused() };
                self.store_all(args, &mults)?;
                Rc::default()
            }
            Term::Break { value, .. } => {
                let traits = self.value(value)?;
                let Some((mults, mut all)) = self.loops.pop() else { return self.confused() };
                self.either(&mut all, traits)?;
                self.loops.push((mults, all));
                Rc::default()
            }
            _ => Rc::default(),
        };
        self.leave(outside);
        Ok(traits)
    }

    /// Adds to `all` that it can be `one`, too.
    fn either(&self, all: &mut Option<Rc<Traits>>, one: Rc<Traits>) -> R<()> {
        self.m.tick(one.all.len() as u64)?;
        match all {
            Some(all) => Rc::make_mut(all).or(&one),
            None => *all = Some(one),
        }
        Ok(())
    }

    fn store(&mut self, t: &'a TermRef) -> R<()> {
        let traits = self.value(t)?;
        self.stored(&traits, t.span())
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
            self.m.tick(a.all.len() as u64)?;
            // The first is the function that is called: it has less parameters now. What it borrows it may give to others, as what it was given.
            let by = 1 - i64::from(lvl(all.len()));
            let first = a.all.iter().filter(|(t, _)| i == 0 && *t != Trait::Borrows);
            why.extend(first.filter_map(|(t, r)| Some((t.moved(by)?, *r))));
            if i > 0 {
                why.extend(a.wrapped());
            } else {
                let borrows = a.unsure().into_iter().map(|r| (Trait::Borrows, r)).collect();
                why.extend(Traits { all: borrows, ..Traits::default() }.wrapped());
            }
        }
        let mut traits = Traits::default();
        for depth in 1..=4 {
            let of_depth: Vec<_> = why.iter().filter(|(t, _)| t.depth() == depth).collect();
            if of_depth.is_empty() {
                continue;
            }
            let when = match ty {
                Some(ty) => self.could(ty, depth)?,
                None => always(),
            };
            self.m.tick((when.len() * of_depth.len()) as u64)?;
            traits.all.extend(when.iter().flat_map(|w| of_depth.iter().map(move |(t, r)| (*t, r.only(*w)))));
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
            self.started(&given, &args)?;
        }
        let (ret, mut traits) = (result(&h.ty, n), Traits::default());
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
                _ => always(),
            };
            traits.all.extend(why.into_iter().map(|r| (l.not.into(), r)));
        }
        Ok(())
    }

    /// The traits of the first arguments of `h`.
    fn arguments(&mut self, h: &Head, args: &[&'a TermRef]) -> R<Vec<Rc<Traits>>> {
        args.iter().zip(&h.params).map(|(a, mult)| if *mult == Mult::Ghost { Ok(Rc::default()) } else { self.value(a) }).collect()
    }

    /// A thread has what it is given for as long as it runs.
    fn started(&mut self, given: &[Rc<Traits>], args: &[&TermRef]) -> R<()> {
        given.iter().zip(args).try_for_each(|(g, a)| self.clash(g.unsure(), always(), a.span()))
    }

    /// A call of something with the traits `f` and the type `ty`, of which nobody knows what it does: it may give each argument to each
    /// other, if nothing says that it does not.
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
        let keeping: Vec<Reasons> = all[1..].iter().map(|g| g.side(false)).collect();
        for (i, a) in args.iter().enumerate().filter(|(i, _)| !all[i + 1].is_empty()) {
            let (own, f, given, at) = (only(lvl(i)), all[0].clone(), all[i + 1].clone(), a.span());
            // What it does with this one.
            let mut taken: BTreeMap<(bool, Trait), Reasons> = BTreeMap::new();
            for (t, r) in &given.all {
                taken.entry((t.brings(), t.taken(own))).or_default().insert(*r);
            }
            for ((brings, t), why) in taken {
                self.m.tick((f.all.len() + why.len()) as u64)?;
                let other = f.why(t);
                if brings {
                    self.clash(why, other, at)?;
                } else {
                    self.clash(other, why, at)?;
                }
            }
            let brings = given.side(true);
            for (j, keeps) in keeping.iter().enumerate().filter(|(j, k)| *j != i && !k.is_empty() && !brings.is_empty()) {
                let joins = self.reasons(&f, Not { does: Does::Hand, at: own, of: only(lvl(j)) })?;
                self.clash_if((brings.clone(), keeps.clone(), joins), at)?;
            }
        }
        if thread {
            let at = args.first().map_or(self.f.span, |a| a.span());
            self.clash(all[0].unsure(), always(), at)?;
            self.started(&all[1..], args)?;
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
        let is = self.reasons(a, l.not)?;
        if is.is_empty() {
            return Ok(());
        }
        let other = match l.with {
            Some(With::Type(t)) if (t as usize) < args.len() => self.function_if(args[t as usize])?,
            Some(With::Also(k, not)) => given.get(k as usize).map_or_else(|| Ok(always()), |g| self.reasons(g, not))?,
            _ => always(),
        };
        self.clash(is, other, at.span())
    }

    /// Why `f` is what it may not be.
    fn reasons(&self, f: &Traits, not: Not) -> R<Reasons> {
        self.m.tick(f.all.len() as u64)?;
        let Trait::Joins(i, j) = Trait::from(not) else { return Ok(f.why(not.into())) };
        Ok(match &f.joins {
            // Whoever gives the declaration something for this parameter can be asked. Nobody knows who calls a lambda.
            Joins::Given(l) if (*l as usize) < self.f.params.len() => [Reason { of: Some((*l, Trait::Joins(i, j))), when: None }].into(),
            Joins::Only(n, all) if [i, j].iter().all(|p| !p.on && p.n < *n) => {
                all.iter().filter(|(a, b, _)| overlap(*a, i) && overlap(*b, j)).map(|(_, _, r)| *r).collect()
            }
            _ => always(),
        })
    }

    /// The traits of the name `h` with the arguments `args`, which waits for more.
    fn waiting(&mut self, h: &Head<'g>, args: &[&'a TermRef]) -> R<Traits> {
        let n = args.len();
        let to_come = |i: usize| i >= n && h.params.get(i).is_some_and(|m| *m != Mult::Ghost);
        // What may not be given for each parameter that is still to come, and the type that it depends on, if that is there.
        let mut does: BTreeSet<(usize, Trait, Option<usize>)> = BTreeSet::new();
        let seen = lvl(h.params.len() - n);
        let Some(limits) = h.limits else {
            self.store_all(args.iter().copied(), &h.params)?;
            for i in (n..h.params.len()).filter(|i| to_come(*i)) {
                does.extend([Trait::Borrows, Trait::Keeps(ALL), Trait::Lends(ALL, ALL), Trait::Gives(ALL, ALL)].map(|t| (i, t, None)));
            }
            return Ok(Traits { joins: Joins::Only(seen, BTreeSet::new()), ..self.of_types(h, args, &does)? });
        };
        let given = self.arguments(h, args)?;
        let (mut traits, mut joins) = (Traits::default(), BTreeSet::new());
        let place = |i: usize| only(lvl(i - n));
        for l in limits.iter().filter(|l| (l.param as usize) < h.params.len()) {
            let mut all = vec![(l.param as usize, l.not)];
            if let Some(With::Also(k, not)) = l.with {
                all.push((k as usize, not));
            }
            // Nobody asks a function that comes later whether it brings two together.
            all.retain(|(p, not)| *p < n || not.does != Does::Hand);
            let (here, later): (Vec<_>, Vec<_>) = all.into_iter().partition(|(p, _)| *p < n);
            match (here.first(), later.first()) {
                (None, None) => self.clash(always(), always(), self.f.span)?,
                (Some((p, not)), None) => {
                    let with = here.get(1).map(|(k, not)| With::Also(lvl(*k), *not));
                    let with = with.or(l.with.filter(|w| matches!(w, With::Type(_))));
                    self.limit(&Limit { param: lvl(*p), not: *not, with, at: l.at }, &given, args)?;
                }
                // It does that with the one to come if the one that is here is so.
                (Some((p, has)), Some((i, not))) => {
                    let why = if *has == Not::BORROW { given[*p].unsure() } else { self.reasons(&given[*p], *has)? };
                    traits.all.extend(why.into_iter().map(|r| (Trait::from(*not).taken(place(*i)), r)));
                }
                (None, Some((i, not))) => match later.get(1) {
                    Some((k, other)) if k != i && Trait::from(*not).brings() != Trait::from(*other).brings() => {
                        let (b, k) = if Trait::from(*not).brings() { (*i, *k) } else { (*k, *i) };
                        joins.insert((place(b), place(k), ALWAYS));
                    }
                    _ => {
                        let of_type = if let Some(With::Type(t)) = l.with { Some(t as usize).filter(|t| *t < n) } else { None };
                        does.insert((*i, (*not).into(), of_type));
                    }
                },
            }
        }
        traits.joins = Joins::Only(seen, joins);
        let more = h.params.len() - n;
        let mut later = Traits::default();
        self.of_result(limits, h.params.len(), args, &mut later)?;
        // It has what it was given, and what it gives may be that.
        if self.order(result(&h.ty, h.params.len())) > 0 {
            later.all.extend(given.iter().flat_map(|g| g.wrapped()).filter(|(t, _)| *t != Trait::Borrows));
        }
        traits.all.extend(given.iter().flat_map(|g| g.unsure()).map(|r| (Trait::Borrows, r)));
        for (t, r) in later.all {
            traits.all.extend(t.moved(i64::from(lvl(more))).map(|t| (t, r)));
        }
        traits.all.extend(self.of_types(h, args, &does)?.all);
        Ok(traits)
    }

    /// The traits of `h` for what may not be given for its parameters that are to come. The type of each has to be one of a function that could
    /// be so.
    fn of_types(&mut self, h: &Head, args: &[&TermRef], does: &BTreeSet<(usize, Trait, Option<usize>)>) -> R<Traits> {
        let mut traits = Traits::default();
        for (i, not, of_type) in does {
            let Some(ty) = Self::type_of_parameter(h, *i) else { return self.confused() };
            let depth = not.depth();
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
            traits.all.extend(why.into_iter().map(|r| (not.taken(place), r)));
        }
        Ok(traits)
    }
}
