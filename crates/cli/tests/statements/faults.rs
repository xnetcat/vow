//! Terms that were checked with one fault each, in a place that is computed, as a mistake in the parser or in elaboration would make it.

use std::collections::HashMap;

use vow_core::{Arm, Decl, FnDecl, FnKind, Motive, Mult, Name, Run, Term, TermRef};
use vow_kernel::Env;

use crate::terms::{children, mk, with_children};

pub struct Random(pub u64);

impl Random {
    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from((self.0 >> 11) % n.max(1) as u64).expect("below `n`")
    }
}

/// The faults. Two others are the same program too often to be told of each time: neighbours without effects exchanged, and `b` for `a && b` where
/// `b` is only true if `a` is. `crates/recheck/tests/bodies.rs` has them where they are not.
pub const KINDS: [&str; 13] = [
    "another variable",
    "two arguments exchanged",
    "another function of the type",
    "another number",
    "two arms exchanged",
    "a `let` left out",
    "another byte",
    "another `f64`",
    "ghost or not",
    "beside the next or not",
    "an argument for the call",
    "another ghost argument",
    "a call out of its arm",
];

/// What is around a node.
#[derive(Clone, Default)]
struct Scope {
    names: Vec<Name>,
    /// Whether each variable of the innermost loop is ghost.
    round: Vec<bool>,
}

pub struct Faults<'e> {
    env: &'e Env,
    /// Functions and constructors by the text of their type.
    of_type: HashMap<String, Vec<Name>>,
    types: HashMap<Name, String>,
}

impl<'e> Faults<'e> {
    pub fn new(env: &'e Env, names: &[Name]) -> Faults<'e> {
        let (mut of_type, mut types): (HashMap<String, Vec<Name>>, HashMap<Name, String>) = Default::default();
        for name in names {
            let Some(f) = env.decl(name).and_then(|d| d.fns().find(|f| f.name == *name)) else { continue };
            // The equality of two `Bool` has this name, too.
            if **name == *"Bool.std.Equal.eq" {
                continue;
            }
            let params: Vec<_> = f.params.iter().map(|p| (p.mult, bare(&p.ty))).collect();
            let ty = format!("{params:?} {} {}", bare(&f.ret), f.kind == FnKind::Proc);
            of_type.entry(ty.clone()).or_default().push(name.clone());
            types.insert(name.clone(), ty);
        }
        Faults { env, of_type, types }
    }

    /// `f` with a fault of the kind number `kind` at some place that has it.
    pub fn one(&self, f: &FnDecl, kind: usize, random: &mut Random) -> Option<FnDecl> {
        let scope = Scope { names: f.params.iter().map(|p| p.name.clone()).collect(), round: Vec::new() };
        let mut places = 0;
        self.walk(&f.body, &scope, &mut |t, s| {
            places += usize::from(self.has(kind, t, s));
            None
        });
        let mut at = random.below(places) as isize;
        let body = self.walk(&f.body, &scope, &mut |t, s| {
            if at < 0 {
                return Some(t.clone());
            }
            at -= isize::from(self.has(kind, t, s));
            if at < 0 {
                self.fault(kind, t, s, random)
            } else {
                None
            }
        });
        (bare(&body) != bare(&f.body)).then(|| FnDecl { body, ..f.clone() })
    }

    /// Whether the node can have the fault: nothing is drawn for that.
    fn has(&self, kind: usize, t: &TermRef, s: &Scope) -> bool {
        self.fault(kind, t, s, &mut Random(1)).is_some() || self.fault(kind, t, s, &mut Random(0x5DEE_CE66_D1CE_4E5B)).is_some()
    }

    fn fault(&self, kind: usize, t: &TermRef, s: &Scope, random: &mut Random) -> Option<TermRef> {
        Some(match (KINDS[kind], &**t) {
            // Two that elaboration has made can be names of one value.
            ("another variable", Term::Var { idx, span }) => {
                let own = s.names.iter().rev().nth(*idx as usize)?;
                let new = u32::try_from(random.below(s.names.len().min(8))).ok()?;
                (new != *idx && !own.starts_with('%')).then(|| mk(Term::Var { idx: new, span: *span }))?
            }
            ("two arguments exchanged", Term::App { fun, arg, span }) => {
                let Term::App { fun, arg: before, span: first } = &**fun else { return None };
                if is_proof(arg) || is_proof(before) {
                    return None;
                }
                let fun = mk(Term::App { fun: fun.clone(), arg: arg.clone(), span: *first });
                mk(Term::App { fun, arg: before.clone(), span: *span })
            }
            ("another function of the type", Term::Global { name, span }) => {
                let all = self.of_type.get(self.types.get(name)?)?;
                let new = &all[random.below(all.len())];
                (new != name).then(|| mk(Term::Global { name: new.clone(), span: *span }))?
            }
            ("another number", Term::Int { value, span }) => {
                let value = if random.below(2) == 0 { value.wrapping_add(1) } else { value.wrapping_sub(1) };
                mk(Term::Int { value, span: *span })
            }
            ("two arms exchanged", Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span }) => {
                let (i, k) = (random.below(arms.len()), random.below(arms.len()));
                if i == k || arms[i].binders.len() != arms[k].binders.len() || bare(&arms[i].body) == bare(&arms[k].body) {
                    return None;
                }
                let mut arms = arms.clone();
                let first = arms[i].body.clone();
                arms[i].body = arms[k].body.clone();
                arms[k].body = first;
                let (scrut, scrut_ty, eq_name, motive) = (scrut.clone(), scrut_ty.clone(), eq_name.clone(), motive.clone());
                mk(Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow: *borrow, span: *span })
            }
            ("a `let` left out", Term::Let { mult, val, body, run: Run::Here, .. })
                if *mult != Mult::Ghost && !matches!(**val, Term::Var { .. }) =>
            {
                without_first(body, 0)?
            }
            ("another byte", Term::Str { bytes, span }) => {
                let mut bytes = if bytes.is_empty() { vec![b'x'] } else { bytes.to_vec() };
                let at = random.below(bytes.len());
                bytes[at] ^= 1;
                mk(Term::Str { bytes: bytes.into(), span: *span })
            }
            ("another `f64`", Term::Float { bits, span }) => mk(Term::Float { bits: bits ^ 1, span: *span }),
            ("ghost or not", Term::Let { mult, name, ty, val, body, run, span }) => {
                let mult = if *mult == Mult::Ghost { Mult::Many } else { Mult::Ghost };
                mk(Term::Let { mult, name: name.clone(), ty: ty.clone(), val: val.clone(), body: body.clone(), run: *run, span: *span })
            }
            ("beside the next or not", Term::Let { mult, name, ty, val, body, run, span })
                if *mult != Mult::Ghost && matches!(**body, Term::Let { .. }) =>
            {
                let run = if *run == Run::Here { Run::WithNext } else { Run::Here };
                mk(Term::Let { mult: *mult, name: name.clone(), ty: ty.clone(), val: val.clone(), body: body.clone(), run, span: *span })
            }
            ("an argument for the call", Term::App { arg, .. }) if !is_proof(arg) => arg.clone(),
            // As elaboration could name it, and in front of the match: it runs also if another arm is taken.
            ("a call out of its arm", Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span }) => {
                let i = random.below(arms.len());
                let call = &arms[i].body;
                let binders = places(&arms[i], eq_name);
                let mut head = call;
                while let Term::App { fun, .. } = &**head {
                    head = fun;
                }
                let Term::Global { name, .. } = &**head else { return None };
                let is_fn = self.env.decl(name).is_some_and(|d| d.fns().any(|f| f.name == *name && !f.constant));
                if !matches!(**call, Term::App { .. }) || !(is_fn || name.ends_with("_or_stop")) {
                    return None;
                }
                let outside = (0..binders).try_fold(call.clone(), |t, _| without_first(&t, 0))?;
                let mut arms: Vec<_> = arms.iter().map(|a| Arm { body: shifted(&a.body, places(a, eq_name)), ..a.clone() }).collect();
                arms[i].body = mk(Term::Var { idx: binders, span: *span });
                let (scrut, scrut_ty) = (shifted(scrut, 0), scrut_ty.as_ref().map(|t| shifted(t, 0)));
                let motive = motive.as_ref().map(|m| Motive { body: shifted(&m.body, 1), ..m.clone() });
                let body = mk(Term::Match { scrut, scrut_ty, eq_name: eq_name.clone(), motive, arms, borrow: *borrow, span: *span });
                mk(Term::Let { mult: Mult::Many, name: "%call".into(), ty: None, val: outside, body, run: Run::Here, span: *span })
            }
            // A type, or a number in a type, that the text says or leaves out.
            ("another ghost argument", Term::App { fun, arg, span }) => {
                let (mut head, mut before) = (fun, 0);
                while let Term::App { fun, .. } = &**head {
                    (head, before) = (fun, before + 1);
                }
                if !matches!(&**head, Term::Global { name, .. } if self.is_ghost(name, before)) || is_proof(arg) {
                    return None;
                }
                let new = match &**arg {
                    Term::Var { idx, span } => {
                        let new = u32::try_from(random.below(s.names.len().min(8))).ok()?;
                        (new != *idx).then(|| mk(Term::Var { idx: new, span: *span }))?
                    }
                    Term::Global { name, span } => {
                        let new = ["i64", "Bool", "Str", "Unit"][random.below(4)];
                        (**name != *new).then(|| mk(Term::Global { name: new.into(), span: *span }))?
                    }
                    Term::Int { value, span } => mk(Term::Int { value: value.wrapping_add(1), span: *span }),
                    _ => return None,
                };
                mk(Term::App { fun: fun.clone(), arg: new, span: *span })
            }
            _ => return None,
        })
    }

    /// `t` with what `f` puts in the place of its nodes that are computed. What `f` gives is not looked at again.
    fn walk(&self, t: &TermRef, s: &Scope, f: &mut dyn FnMut(&TermRef, &Scope) -> Option<TermRef>) -> TermRef {
        if let Some(new) = f(t, s) {
            return new;
        }
        let parts = children(t);
        let inner = self.inner(t, s);
        let parts = parts.iter().zip(inner).map(|(part, inner)| inner.map_or_else(|| part.clone(), |s| self.walk(part, &s, f))).collect();
        with_children(t, parts)
    }

    /// What is around each of the [`children`] of `t`, if it is computed.
    fn inner(&self, t: &Term, s: &Scope) -> Vec<Option<Scope>> {
        let under = |more: &mut dyn Iterator<Item = Name>| {
            let mut s = s.clone();
            s.names.extend(more);
            Some(s)
        };
        let here = |is: bool| is.then(|| s.clone());
        match t {
            Term::Lam { name, .. } => vec![None, under(&mut std::iter::once(name.clone()))],
            Term::App { fun, arg, .. } => {
                let (mut head, mut before) = (fun, 0);
                while let Term::App { fun, .. } = &**head {
                    (head, before) = (fun, before + 1);
                }
                let ghost = matches!(&**head, Term::Global { name, .. } if self.is_ghost(name, before));
                vec![here(true), here(!ghost && !is_proof(arg))]
            }
            Term::Let { mult, name, ty, .. } => {
                let ty = ty.iter().map(|_| None);
                ty.chain([here(*mult != Mult::Ghost), under(&mut std::iter::once(name.clone()))]).collect()
            }
            Term::Match { scrut_ty, eq_name, motive, arms, .. } => {
                let skipped = usize::from(scrut_ty.is_some()) + usize::from(motive.is_some());
                let arms = arms.iter().map(|a| under(&mut a.binders.iter().cloned().chain(eq_name.clone())));
                std::iter::once(here(true)).chain((0..skipped).map(|_| None)).chain(arms).collect()
            }
            Term::Loop { vars, ends, .. } => {
                let first = vars.iter().flat_map(|v| [None, here(v.mult != Mult::Ghost)]);
                let mut round = under(&mut vars.iter().map(|v| v.name.clone()));
                if let Some(s) = &mut round {
                    s.round = vars.iter().map(|v| v.mult == Mult::Ghost).collect();
                }
                first.chain([None]).chain(ends.measure().map(|_| None)).chain([round]).collect()
            }
            Term::Continue { args, .. } => (0..args.len()).map(|i| here(!s.round.get(i).is_some_and(|g| *g))).collect(),
            Term::Break { .. } => vec![here(true)],
            Term::EqElim { .. } => vec![None, None, None, None, None, here(true)],
            _ => children(t).iter().map(|_| None).collect(),
        }
    }

    /// Whether the argument number `i` of `name` is not computed.
    fn is_ghost(&self, name: &str, i: usize) -> bool {
        let of = |params: &[vow_core::Param]| params.get(i).is_some_and(|p| p.mult == Mult::Ghost);
        match self.env.decl(name) {
            Some(Decl::Extern(e)) => of(&e.params),
            Some(Decl::Data(d)) => {
                let ctor = d.ctors.iter().find(|c| name.strip_prefix(&*d.name).and_then(|n| n.strip_prefix('.')) == Some(&*c.name));
                ctor.is_none_or(|c| i.checked_sub(d.params.len()).and_then(|i| c.fields.get(i)).is_none_or(|p| p.mult == Mult::Ghost))
            }
            Some(d) => d.fns().find(|f| *f.name == *name).is_some_and(|f| of(&f.params)),
            None => false,
        }
    }
}

/// `t` in the scope with one more variable in front of its variable number `at`.
fn shifted(t: &TermRef, at: u32) -> TermRef {
    if let Term::Var { idx, span } = &**t {
        return mk(Term::Var { idx: if *idx >= at { idx + 1 } else { *idx }, span: *span });
    }
    let parts = children(t);
    let more = binders(t, parts.len());
    with_children(t, parts.iter().zip(more).map(|(part, more)| shifted(part, at + more)).collect())
}

/// How many variables the body of `a` has that are not around the match.
fn places(a: &Arm, equation: &Option<Name>) -> u32 {
    u32::try_from(a.binders.len() + usize::from(equation.is_some())).expect("few")
}

/// `t` in the scope without its variable number `at`, if it does not mention that.
fn without_first(t: &TermRef, at: u32) -> Option<TermRef> {
    if let Term::Var { idx, span } = &**t {
        return (*idx != at).then(|| mk(Term::Var { idx: if *idx > at { idx - 1 } else { *idx }, span: *span }));
    }
    let parts = children(t);
    let more = binders(t, parts.len());
    let parts: Option<Vec<TermRef>> = parts.iter().zip(more).map(|(part, more)| without_first(part, at + more)).collect();
    parts.map(|parts| with_children(t, parts))
}

/// How many variables each of the `n` [`children`] of `t` has that `t` has not.
fn binders(t: &Term, n: usize) -> Vec<u32> {
    let mut more = vec![0; n];
    match t {
        Term::Pi { .. } | Term::Lam { .. } | Term::Let { .. } => more[n - 1] = 1,
        Term::Match { scrut_ty, eq_name, motive, arms, .. } => {
            let before = 1 + usize::from(scrut_ty.is_some());
            if motive.is_some() {
                more[before] = 1;
            }
            for (more, a) in more[n - arms.len()..].iter_mut().zip(arms) {
                *more = places(a, eq_name);
            }
        }
        Term::Loop { vars, ends, .. } => {
            let all = u32::try_from(vars.len()).expect("few");
            (0..).zip(vars).for_each(|(i, _)| more[2 * i as usize] = i);
            more[n - 1] = all;
            if ends.measure().is_some() {
                more[n - 2] = all;
            }
        }
        _ => {}
    }
    more
}

fn is_proof(t: &Term) -> bool {
    match t {
        Term::Auto { .. } | Term::Refl { .. } | Term::Let { mult: Mult::Ghost, .. } => true,
        Term::Let { body, .. } => is_proof(body),
        _ => false,
    }
}

/// `t` as text without its places and the names of its variables.
fn bare(t: &TermRef) -> String {
    let said = format!("{t:?}");
    let mut out = String::new();
    let mut rest = said.as_str();
    while let Some(i) = rest.find("span: Span {") {
        out.push_str(&rest[..i]);
        rest = rest[i..].split_once('}').map_or("", |(_, rest)| rest);
    }
    out + rest
}
