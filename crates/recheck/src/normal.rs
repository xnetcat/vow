//! Computed forms told apart without writing them.
//!
//! The facts are compared in normal form, or in one that is not computed as far (`facts.rs`). In it a variable that a `let` defined is replaced
//! by its definition, wherever it stands, and after twenty definitions that use the one before twice no memory holds that. But a fact needs
//! its sums and comparisons alone. Of every other part it needs to know which ones are the same. So [`Forms`] gives a part a *name*, and
//! the form that is translated has names in it. There is one [`Forms`] for each form; below, the normal form stands for any of them.
//!
//! A name stands for a [`Shape`]: one constructor of terms with the names of its parts. A shape is only ever given one name, and one that
//! was not seen gets a new one. So by induction two parts have one name only if their normal forms are the same term, up to what
//! [`Machine::equal_but_proofs`] leaves out too. Three things could spoil this, and do not:
//! - *Scope.* A variable of the context goes by its place counted from the outside, and one bound in the part by its index. Only
//!   parts of the same context are compared, and for a fact that stands further out that is the beginning of it.
//! - *Definitions.* The name of a variable depends on its definition and its type, and on those of the variables before it. [`Forms::keep`]
//!   forgets it as soon as one of these is not the very same any more (`given.rs` finds out).
//! - *Addresses.* A part that stands in several places is found by its address, with the length of the context. The term is held here.
//!
//! What computing a part told [`Machine::left_a_call`] and [`Machine::opened_a_call`] is told again with its name: it decides which forms are tried.
//!
//! A hole and what only runs have no form: each gets a name that nothing else has.

use std::collections::HashMap;
use std::rc::Rc;

use vow_core::builtins::BOOL;
use vow_core::{Arm, Motive, Mult, Name, Span, Term, TermRef};

use crate::env::{app, apps, global, mk, spine, Fast};
use crate::facts::{choice, is_arithmetic};
use crate::machine::{arm_binders, Ctx, Form, Machine, R};
use crate::member::short;

/// The most names and the most parts that are kept. With more names, all is forgotten before the next question.
pub(crate) const MOST: usize = 1 << 18;
const MOST_PARTS: usize = 1 << 17;

/// A constructor of terms with the names of its parts.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Shape {
    /// A variable of the context, counted from the outside.
    Outer(usize),
    /// One that is bound in the part that is named, by its index.
    Inner(u32),
    Global(Name),
    Sort(Option<u32>),
    Int(i64),
    Text(Rc<[u8]>),
    Float(u64),
    Auto,
    Arrow(Kind, [u32; 2]),
    Lambda(Kind, [u32; 2]),
    Equation([u32; 3]),
    Refl([u32; 2]),
    Elim([u32; 6]),
    /// A global with its arguments; `None` for one that is a proof.
    Call(Name, Vec<Option<u32>>),
    Apply(u32, Vec<u32>),
    Match {
        proof: bool,
        scrut: u32,
        of: Option<u32>,
        motive: Option<u32>,
        arms: Vec<(Name, u32, u32)>,
    },
    Law(Name, Name, Vec<u32>),
}

/// How a function takes its argument, as far as it is a part of its type.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Kind {
    Ghost,
    Lent,
    Given,
}

/// A name, and what else is known of the part.
#[derive(Clone)]
struct Named {
    name: u32,
    /// The places of the variables in it that are bound outside of the part but not in the context.
    around: Vec<usize>,
    /// Whether a call was left as it is, and whether one was opened.
    told: (bool, bool),
}

/// The address of a term, and how many variables there were in the context and with those around the term.
type Place = (*const Term, usize, usize);

pub(crate) struct Forms {
    form: Form,
    names: HashMap<Shape, u32, Fast>,
    last: u32,
    /// For each variable of the context with a definition, its name.
    defined: Vec<Option<Named>>,
    /// Parts that stand in several places.
    parts: HashMap<Place, (TermRef, Named), Fast>,
    #[cfg(test)]
    written: Vec<(u32, TermRef)>,
}

fn kind(m: Mult) -> Kind {
    match m {
        Mult::Ghost => Kind::Ghost,
        Mult::Ref => Kind::Lent,
        Mult::Many | Mult::Linear => Kind::Given,
    }
}

/// Collects the parts of one shape.
struct Parts<'a, 'm, 'g> {
    forms: &'a mut Forms,
    m: &'m Machine<'g>,
    ctx: &'a mut Ctx,
    /// How many variables of `ctx` are those of the context.
    base: usize,
    around: Vec<usize>,
}

impl Parts<'_, '_, '_> {
    fn name(&mut self, t: &TermRef) -> R<u32> {
        self.below(t, 0)
    }

    /// The name of `t`, which is in scope of `n` more variables.
    fn below(&mut self, t: &TermRef, n: usize) -> R<u32> {
        let Parts { forms, m, base, around, .. } = self;
        let named = m.under(self.ctx, n, |ctx| forms.named(m, ctx, *base, t))?;
        let here = self.ctx.len();
        for l in named.around.into_iter().filter(|l| *l < here) {
            if !around.contains(&l) {
                around.push(l);
            }
        }
        Ok(named.name)
    }

    fn names<const N: usize>(&mut self, of: [&TermRef; N]) -> R<[u32; N]> {
        let mut out = [0; N];
        for (o, t) in out.iter_mut().zip(of) {
            *o = self.name(t)?;
        }
        Ok(out)
    }

    /// The shape of `t`, which is in weak-head normal form.
    fn shape(&mut self, t: &TermRef) -> R<Option<Shape>> {
        Ok(Some(match &**t {
            Term::Var { idx, .. } => {
                let Some(l) = self.ctx.len().checked_sub(*idx as usize + 1) else { return Ok(None) };
                if l < self.base {
                    Shape::Outer(l)
                } else {
                    self.around.push(l);
                    Shape::Inner(*idx)
                }
            }
            Term::Global { name, .. } => Shape::Global(name.clone()),
            Term::Type { level, .. } => Shape::Sort(Some(*level)),
            Term::Own { .. } => Shape::Sort(None),
            Term::Int { value, .. } => Shape::Int(*value),
            Term::Str { bytes, .. } => Shape::Text(bytes.clone()),
            // All that are no number are one value.
            Term::Float { bits, .. } => Shape::Float(if f64::from_bits(*bits).is_nan() { u64::MAX } else { *bits }),
            Term::Auto { .. } => Shape::Auto,
            Term::Pi { mult, dom, cod, .. } => Shape::Arrow(kind(*mult), [self.name(dom)?, self.below(cod, 1)?]),
            Term::Lam { mult, dom, body, .. } => Shape::Lambda(kind(*mult), [self.name(dom)?, self.below(body, 1)?]),
            Term::Eq { ty, lhs, rhs, .. } => Shape::Equation(self.names([ty, lhs, rhs])?),
            Term::Refl { ty, val, .. } => Shape::Refl(self.names([ty, val])?),
            Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => Shape::Elim(self.names([ty, lhs, rhs, motive, proof, base])?),
            Term::App { .. } => {
                let (f, args) = spine(t);
                let Term::Global { name, .. } = &*f else {
                    let f = self.name(&f)?;
                    return Ok(Some(Shape::Apply(f, args.iter().map(|a| self.name(a)).collect::<R<_>>()?)));
                };
                let proofs = self.m.proof_params(name)?;
                let mut named = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    // A proof that is bound around the part keeps it there.
                    let a = self.name(a)?;
                    named.push((proofs.get(i) != Some(&true)).then_some(a));
                }
                Shape::Call(name.clone(), named)
            }
            Term::Match { scrut, scrut_ty, eq_name, motive, arms, .. } => {
                let proof = eq_name.is_some();
                let scrut = self.name(scrut)?;
                let of = scrut_ty.as_ref().map(|t| self.name(t)).transpose()?;
                let motive = motive.as_ref().map(|m| self.below(&m.body, 1)).transpose()?;
                let mut named = Vec::with_capacity(arms.len());
                for a in arms {
                    let n = arm_binders(a, proof);
                    named.push((a.ctor.clone(), n, self.below(&a.body, n as usize)?));
                }
                Shape::Match { proof, scrut, of, motive, arms: named }
            }
            Term::Field { .. } => {
                let Some(law) = short(t) else { return Ok(None) };
                Shape::Law(law.name, law.member, law.args.iter().map(|a| self.name(a)).collect::<R<_>>()?)
            }
            _ => return Ok(None),
        }))
    }
}

impl Forms {
    pub(crate) fn new(form: Form) -> Forms {
        Forms {
            form,
            names: HashMap::default(),
            last: 0,
            defined: Vec::new(),
            parts: HashMap::default(),
            #[cfg(test)]
            written: Vec::new(),
        }
    }

    /// How many names there are.
    pub(crate) fn len(&self) -> usize {
        self.names.len()
    }

    /// From now on the context has `all` variables, and of those before the first `same` ones are the very same.
    pub(crate) fn keep(&mut self, same: usize, all: usize) {
        if same < self.defined.len() {
            self.parts.clear();
        }
        self.defined.truncate(same);
        self.defined.resize(all, None);
    }

    /// `t`, a number or a truth value, in this form with names. The first `base` variables of `ctx` are the context; those behind are proofs.
    pub(crate) fn write(&mut self, m: &Machine, ctx: &mut Ctx, base: usize, t: &TermRef) -> R<TermRef> {
        let _g = m.enter()?;
        m.tick(1)?;
        let t = m.head_form(ctx, t, self.form)?;
        if matches!(*t, Term::Int { .. } | Term::Global { .. } | Term::Var { .. }) {
            return Ok(t);
        }
        if let (Some(c), Term::Match { eq_name, motive, arms, borrow, span, .. }) = (choice(&t), &*t) {
            let inner = usize::from(c.proof);
            let mut written = Vec::with_capacity(arms.len());
            for a in arms {
                let body = m.under(ctx, inner, |ctx| self.write(m, ctx, base, &a.body))?;
                written.push(Arm { body, ..a.clone() });
            }
            let motive = match motive {
                Some(p) => Some(Motive { name: p.name.clone(), body: m.under(ctx, 1, |ctx| self.stand_in(m, ctx, base, &p.body))? }),
                None => None,
            };
            return Ok(mk(Term::Match {
                scrut: self.write(m, ctx, base, &c.scrut)?,
                scrut_ty: Some(global(BOOL)),
                eq_name: eq_name.clone(),
                motive,
                arms: written,
                borrow: *borrow,
                span: *span,
            }));
        }
        if is_arithmetic(&t) {
            let (f, args) = spine(&t);
            let mut args: Vec<TermRef> = args.iter().take(2).map(|a| self.write(m, ctx, base, a)).collect::<R<_>>()?;
            // Of a division, in place of the proof that nothing reads.
            if spine(&t).1.len() == 3 {
                args.push(mk(Term::Auto { span: Span::NONE }));
            }
            return Ok(apps(f, &args));
        }
        self.stand_in(m, ctx, base, &t)
    }

    /// The name of `t` as a term, applied to the variables around `t` that are in it. No term applies `Own`, which is a sort.
    fn stand_in(&mut self, m: &Machine, ctx: &mut Ctx, base: usize, t: &TermRef) -> R<TermRef> {
        let named = self.named(m, ctx, base, t)?;
        #[cfg(test)]
        tests::compare(self, m, ctx, base, t, &named);
        let name = app(mk(Term::Own { span: Span::NONE }), mk(Term::Int { value: i64::from(named.name), span: Span::NONE }));
        let (n, mut around) = (ctx.len(), named.around);
        around.sort_unstable();
        let var = |l: usize| mk(Term::Var { idx: u32::try_from(n - 1 - l).unwrap_or(u32::MAX), span: Span::NONE });
        Ok(around.into_iter().fold(name, |t, l| app(t, var(l))))
    }

    fn named(&mut self, m: &Machine, ctx: &mut Ctx, base: usize, t: &TermRef) -> R<Named> {
        let _g = m.enter()?;
        m.tick(1)?;
        if let Term::Var { idx, .. } = &**t {
            let l = ctx.len().checked_sub(*idx as usize + 1).filter(|l| *l < base && ctx.e[*l].def.is_some());
            if let Some(l) = l {
                return self.variable(m, ctx, l);
            }
        }
        if Rc::strong_count(t) == 1 || !matches!(**t, Term::App { .. } | Term::Match { .. }) {
            return self.named_anew(m, ctx, base, t);
        }
        let place = (Rc::as_ptr(t), base, ctx.len());
        if let Some((_, named)) = self.parts.get(&place) {
            m.told(named.told.0, named.told.1);
            return Ok(named.clone());
        }
        let named = self.named_anew(m, ctx, base, t)?;
        if self.parts.len() >= MOST_PARTS {
            self.parts.clear();
        }
        self.parts.insert(place, (t.clone(), named.clone()));
        Ok(named)
    }

    fn named_anew(&mut self, m: &Machine, ctx: &mut Ctx, base: usize, t: &TermRef) -> R<Named> {
        let before = (m.left_a_call(), m.opened_a_call());
        let w = m.head_form(ctx, t, self.form)?;
        let mut parts = Parts { forms: self, m, ctx, base, around: Vec::new() };
        let shape = parts.shape(&w)?;
        let around = parts.around;
        let told = (m.left_a_call(), m.opened_a_call());
        m.told(before.0 || told.0, before.1 || told.1);
        let next = self.last.checked_add(1).unwrap_or_else(|| unreachable!("each name is a step"));
        let name = match shape {
            Some(shape) => *self.names.entry(shape).or_insert(next),
            None => next,
        };
        self.last = self.last.max(name);
        Ok(Named { name, around, told })
    }

    /// The name of the variable at place `l`, which has a definition. It is found with the variables up to this one in scope.
    fn variable(&mut self, m: &Machine, ctx: &mut Ctx, l: usize) -> R<Named> {
        if let Some(Some(known)) = self.defined.get(l) {
            m.told(known.told.0, known.told.1);
            return Ok(known.clone());
        }
        let later = ctx.e.split_off(l + 1);
        let named = self.named_anew(m, ctx, l + 1, &mk(Term::Var { idx: 0, span: Span::NONE }));
        // Work that gives up leaves variables behind.
        ctx.e.truncate(l + 1);
        ctx.e.extend(later);
        let named = named?;
        if let Some(known) = self.defined.get_mut(l) {
            *known = Some(named.clone());
        }
        Ok(named)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::Entry;
    use crate::Rechecker;
    use vow_core::builtins::{I64, I64_ADD, I64_LT};

    /// Functions that come to a stop at a truth value, one that calls them, and a type with a proof in it.
    fn checked() -> Rechecker {
        let source = "fn pick(b: Bool) -> i64 { match b { true => 1, false => 2 } }
            fn twice(b: Bool, c: Bool) -> i64 { match b { true => pick(c), false => pick(b) } }
            type T { t(n: i64, h: Eq(Bool, i64.lt(n, 9), true), m: i64) }";
        let mut names = vow_syntax::Globals::with_builtins();
        let options = vow_syntax::ParseOptions { allow_builtin: false, visible: None };
        let (mut kernel, mut second) = (vow_kernel::Env::new(), Rechecker::new());
        for d in vow_syntax::parse_file(&mut names, 0, source, &options).expect("it parses") {
            let d = kernel.check_decl(&d).expect("the kernel accepts it");
            second.add(&d).expect("the second checker accepts it");
        }
        second
    }

    fn var(idx: usize) -> TermRef {
        mk(Term::Var { idx: idx as u32, span: Span::NONE })
    }

    thread_local! {
        /// How many names were compared with what they stand for, while this is done.
        static COMPARED: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
    }

    /// Checks that the name of `t` stands for its form, written out by a machine that remembers nothing, and for no other one.
    pub(super) fn compare(forms: &mut Forms, m: &Machine, ctx: &mut Ctx, base: usize, t: &TermRef, named: &Named) {
        let Some(all) = COMPARED.get() else { return };
        let (own, n) = (Machine::new(m.g, 1_000_000, Span::NONE), ctx.len());
        let written = match forms.form {
            Form::Full => own.nf(ctx, t),
            Form::Short => own.nf_short(ctx, t),
            Form::Open => own.nf_open(ctx, t),
        };
        // Work that gives up leaves variables behind.
        ctx.e.truncate(n);
        let Ok(written) = written else { return };
        let mut around: Vec<usize> = (base..n).filter(|l| crate::env::var_occurs(&written, n - 1 - l)).collect();
        let mut said = named.around.clone();
        around.sort_unstable();
        said.sort_unstable();
        assert_eq!(around, said, "{written:?}");
        // The variables of the context by functions that are named after their places, and those around the part by their index. So the terms
        // of all contexts can be compared.
        let places: Vec<TermRef> = (0..n).map(|l| if l < base { global(&format!("place {l}")) } else { var(n - 1 - l) }).collect();
        let written = own.rebind(&written, &places, 0).expect("it is small enough to be written");
        let same = |u: &TermRef| own.equal_but_proofs(&written, u).expect("it is small enough to be written");
        match forms.written.iter().find(|(name, _)| *name == named.name) {
            Some((_, first)) => assert!(same(first), "one name for {written:?} and {first:?}"),
            None => {
                for (_, other) in forms.written.iter().rev().take(200) {
                    assert!(!same(other), "two names for {written:?}");
                }
                forms.written.push((named.name, written));
            }
        }
        COMPARED.set(Some(all + 1));
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 11) as usize % n
        }

        /// A number, where the context has two numbers, two truth values and two proofs, and then `k` numbers more.
        fn number(&mut self, k: usize, depth: u32) -> TermRef {
            if depth == 0 || self.below(6) == 0 {
                return match self.below(4) {
                    0 => mk(Term::Int { value: self.below(3) as i64, span: Span::NONE }),
                    1 | 2 if k > 0 => var(self.below(k)),
                    _ => self.outer(0, k),
                };
            }
            let d = depth - 1;
            let x = self.number(k, d);
            match self.below(7) {
                0 => apps(global(I64_ADD), &[x, self.number(k, d)]),
                1 => apps(global("pick"), &[self.truth(k, d)]),
                2 => apps(global("twice"), &[self.truth(k, d), self.truth(k, d)]),
                3 => apps(global("T.t"), &[x, self.outer(2, k), self.number(k, d)]),
                // The very term in two places.
                4 => apps(global(I64_ADD), &[x.clone(), x]),
                5 => mk(Term::Lam {
                    mult: if self.below(2) == 0 { Mult::Many } else { Mult::Ghost },
                    name: if self.below(2) == 0 { "x" } else { "y" }.into(),
                    dom: global(I64),
                    body: self.number(k + 1, d),
                    span: Span::NONE,
                }),
                _ => mk(Term::Eq { ty: global(I64), lhs: x, rhs: self.number(k, d), span: Span::NONE }),
            }
        }

        fn truth(&mut self, k: usize, depth: u32) -> TermRef {
            if self.below(3) == 0 {
                return apps(global(I64_LT), &[self.number(k, depth), self.number(k, depth)]);
            }
            self.outer(1, k)
        }

        fn outer(&mut self, kind: usize, k: usize) -> TermRef {
            var(5 - 2 * kind - self.below(2) + k)
        }
    }

    /// Two terms have the same name if and only if their normal forms are the same but for proofs, while variables with a value come and go.
    #[test]
    fn a_name_is_a_normal_form() {
        let c = checked();
        let m = Machine::new(&c.core.globals, u64::MAX, Span::NONE);
        let mut r = Rng(0x9e37_79b9_7f4a_7c15);
        let entry = |ty: &str, def: Option<TermRef>| Entry { name: "x".into(), ty: global(ty), mult: Mult::Many, def };
        let mut ctx = Ctx { e: [I64, I64, BOOL, BOOL, "P", "P"].map(|ty| entry(ty, None)).into() };
        let mut forms = Forms::new(Form::Full);
        forms.keep(0, 6);
        let (mut again, mut apart) = (0, 0);
        for _ in 0..400 {
            let kept = ctx.len() - r.below(ctx.len() - 5);
            ctx.pop(ctx.len() - kept);
            for k in kept - 6..kept - 6 + r.below(4) {
                let def = (r.below(4) > 0).then(|| r.number(k, 2));
                ctx.e.push(entry(I64, def));
            }
            let n = ctx.len();
            forms.keep(kept, n);
            let mut seen: Vec<(u32, TermRef)> = Vec::new();
            for _ in 0..25 {
                let t = r.number(n - 6, 3);
                let name = forms.named(&m, &mut ctx, n, &t).expect("enough fuel").name;
                let normal = m.nf(&mut ctx, &t).expect("enough fuel");
                for (other, u) in &seen {
                    let same = m.equal_but_proofs(&normal, u).expect("enough fuel");
                    assert_eq!(*other == name, same, "{ctx:?}\n{normal:?}\n{u:?}");
                    *(if same { &mut again } else { &mut apart }) += 1;
                }
                seen.push((name, normal));
            }
        }
        assert!(again > 1_000 && apart > 50_000, "{again} {apart}");
    }

    /// The same for terms that stand in several places and stay: one is read below other numbers of bound variables and in other contexts of the
    /// same length, and others are gone, so that the next one can have their address.
    #[test]
    fn a_part_in_several_places() {
        let c = checked();
        let m = Machine::new(&c.core.globals, u64::MAX, Span::NONE);
        let mut r = Rng(0x1234_5678_9abc_def1);
        let entry = |ty: &str, def: Option<TermRef>| Entry { name: "x".into(), ty: global(ty), mult: Mult::Many, def };
        let mut ctx = Ctx { e: [I64, I64, BOOL, BOOL, "P", "P"].map(|ty| entry(ty, None)).into() };
        let mut forms = Forms::new(Form::Full);
        forms.keep(0, 6);
        // By how many numbers are in scope behind the six.
        let mut stay = |k: usize| (0..12).map(|_| r.number(k, 2)).filter(|t| matches!(**t, Term::App { .. })).collect::<Vec<_>>();
        let stay: Vec<_> = (0..8).map(&mut stay).collect();
        let (mut again, mut apart) = (0, 0);
        for _ in 0..600 {
            let kept = ctx.len() - r.below(ctx.len() - 5);
            ctx.pop(ctx.len() - kept);
            for k in kept - 6..(kept - 6 + r.below(4)).min(5) {
                let def = (r.below(4) > 0).then(|| r.number(k, 1));
                ctx.e.push(entry(I64, def));
            }
            let n = ctx.len();
            forms.keep(kept, n);
            let mut seen: Vec<(u32, TermRef)> = Vec::new();
            for _ in 0..25 {
                let under = r.below(3);
                let gone = r.number(n - 6 + under, 1);
                // It stands in two places, so it is remembered.
                let held = gone.clone();
                let all = &stay[r.below(n - 6 + under + 1)];
                let mut t = if all.is_empty() || r.below(3) == 0 { gone } else { all[r.below(all.len())].clone() };
                for _ in 0..under {
                    t = mk(Term::Lam { mult: Mult::Many, name: "x".into(), dom: global(I64), body: t, span: Span::NONE });
                }
                let name = forms.named(&m, &mut ctx, n, &t).expect("enough fuel").name;
                drop(held);
                let normal = m.nf(&mut ctx, &t).expect("enough fuel");
                for (other, u) in &seen {
                    let same = m.equal_but_proofs(&normal, u).expect("enough fuel");
                    assert_eq!(*other == name, same, "{ctx:?}\n{normal:?}\n{u:?}");
                    *(if same { &mut again } else { &mut apart }) += 1;
                }
                seen.push((name, normal));
            }
        }
        assert!(again > 300 && apart > 20_000, "{again} {apart}");
    }

    /// A term, and for each of its parts one in which only that is another one: first those that the name depends on, then the rest. `None` for a
    /// term that is not in any form, and then has a name of its own. Nothing is left out of the patterns with `..`, so that a part that is
    /// added has to be decided on here.
    #[allow(clippy::type_complexity)]
    fn others(t: &Term) -> Option<(Vec<(&'static str, Term)>, Vec<Term>)> {
        let (x, name) = (|| var(3), |n: &Name| -> Name { format!("{n}2").into() });
        let at = Span { file: 1, start: 2, end: 3 };
        let change = |f: &dyn Fn(&mut Term)| {
            let mut t = t.clone();
            f(&mut t);
            t
        };
        // Sets a field of this kind of term.
        macro_rules! set {
            ($kind:ident . $field:ident = $to:expr) => {{
                let to = $to;
                change(&|t| {
                    let Term::$kind { $field, .. } = t else { unreachable!() };
                    *$field = to.clone();
                })
            }};
        }
        let mults = |m: Mult| [Mult::Ghost, Mult::Many, Mult::Ref].into_iter().filter(move |o| *o != m);
        Some(match t {
            Term::Var { idx, span: _ } => (vec![("index", set!(Var.idx = idx + 1))], vec![set!(Var.span = at)]),
            Term::Global { name: n, span: _ } => (vec![("name", set!(Global.name = name(n)))], vec![set!(Global.span = at)]),
            Term::Type { level, span: _ } => (vec![("level", set!(Type.level = level + 1))], vec![set!(Type.span = at)]),
            Term::Own { span: _ } => (vec![], vec![set!(Own.span = at)]),
            Term::Auto { span: _ } => (vec![], vec![set!(Auto.span = at)]),
            Term::Int { value, span: _ } => (
                vec![("value", set!(Int.value = value + 1)), ("high half", set!(Int.value = value + (1 << 32)))],
                vec![set!(Int.span = at)],
            ),
            Term::Str { bytes, span: _ } => {
                (vec![("text", set!(Str.bytes = bytes.iter().rev().copied().collect::<Rc<[u8]>>()))], vec![set!(Str.span = at)])
            }
            Term::Float { bits, span: _ } => (
                vec![("bits", set!(Float.bits = bits + 1)), ("high half", set!(Float.bits = bits ^ (1 << 63)))],
                vec![set!(Float.span = at)],
            ),
            Term::Pi { mult, name: n, dom: _, cod: _, span: _ } => {
                let mut all = vec![("domain", set!(Pi.dom = x())), ("result", set!(Pi.cod = x()))];
                all.extend(mults(*mult).map(|m| ("multiplicity", set!(Pi.mult = m))));
                (all, vec![set!(Pi.name = name(n)), set!(Pi.mult = Mult::Linear), set!(Pi.span = at)])
            }
            Term::Lam { mult, name: n, dom: _, body: _, span: _ } => {
                let mut all = vec![("domain", set!(Lam.dom = x())), ("body", set!(Lam.body = x()))];
                all.extend(mults(*mult).map(|m| ("multiplicity", set!(Lam.mult = m))));
                (all, vec![set!(Lam.name = name(n)), set!(Lam.mult = Mult::Linear), set!(Lam.span = at)])
            }
            Term::App { fun, arg: _, span: _ } => {
                let more = Term::App { fun: mk(t.clone()), arg: x(), span: Span::NONE };
                let f = if matches!(**fun, Term::Var { .. }) { x() } else { apps(global("f2"), &[var(1)]) };
                (
                    vec![("function", set!(App.fun = f.clone())), ("argument", set!(App.arg = x())), ("one argument more", more)],
                    vec![set!(App.span = at)],
                )
            }
            Term::Eq { ty: _, lhs: _, rhs: _, span: _ } => {
                (vec![("type", set!(Eq.ty = x())), ("left", set!(Eq.lhs = x())), ("right", set!(Eq.rhs = x()))], vec![set!(Eq.span = at)])
            }
            Term::Refl { ty: _, val: _, span: _ } => {
                (vec![("type", set!(Refl.ty = x())), ("value", set!(Refl.val = x()))], vec![set!(Refl.span = at)])
            }
            Term::EqElim { ty: _, lhs: _, rhs: _, motive: _, proof: _, base: _, span: _ } => (
                vec![
                    ("type", set!(EqElim.ty = x())),
                    ("left", set!(EqElim.lhs = x())),
                    ("right", set!(EqElim.rhs = x())),
                    ("motive", set!(EqElim.motive = x())),
                    ("proof", set!(EqElim.proof = x())),
                    ("base", set!(EqElim.base = x())),
                ],
                vec![set!(EqElim.span = at)],
            ),
            Term::Match { scrut: _, scrut_ty: _, eq_name: _, motive, arms, borrow: _, span: _ } => {
                let Motive { name: of, body: of_body } = motive.as_ref().expect("a sample has one");
                let Arm { ctor: _, binders: _, mults: _, body: _, span: _ } = &arms[0];
                let with = |f: &dyn Fn(&mut Vec<Arm>)| {
                    change(&|t| {
                        let Term::Match { arms, .. } = t else { unreachable!() };
                        f(arms);
                    })
                };
                let motive = |name: &Name, body: TermRef| Some(Motive { name: name.clone(), body });
                let differ = vec![
                    ("scrutinee", set!(Match.scrut = var(2))),
                    ("its type", set!(Match.scrut_ty = Some(var(2)))),
                    ("no type", set!(Match.scrut_ty = None)),
                    ("whether there is a proof", set!(Match.eq_name = None)),
                    ("motive", set!(Match.motive = motive(of, var(2)))),
                    ("no motive", set!(Match.motive = None)),
                    ("name of an arm", with(&|arms| arms[0].ctor = "other".into())),
                    ("order of the arms", with(&|arms| arms.swap(0, 1))),
                    ("an arm", with(&|arms| drop(arms.pop()))),
                    ("binders of an arm", with(&|arms| arms[0].binders.push("x".into()))),
                    ("body of an arm", with(&|arms| arms[1].body = var(2))),
                ];
                let same = vec![
                    set!(Match.eq_name = Some("h2".into())),
                    set!(Match.motive = motive(&name(of), of_body.clone())),
                    with(&|arms| arms[0].binders[0] = "y".into()),
                    with(&|arms| arms[0].mults = vec![Mult::Ref]),
                    with(&|arms| arms[0].span = at),
                    set!(Match.borrow = true),
                    set!(Match.span = at),
                ];
                (differ, same)
            }
            // A law in its short form: `law(args, _, names).member`.
            Term::Field { scrut: _, field, span: _ } => {
                let law = |of: &str, arg: Option<TermRef>, names: u32| {
                    let args = arg.into_iter().chain([mk(Term::LeftOut { span: Span::NONE }), var(names as usize)]);
                    apps(global(of), &args.collect::<Vec<_>>())
                };
                let differ = vec![
                    ("law", set!(Field.scrut = law("law2", Some(var(0)), 0))),
                    ("argument of a law", set!(Field.scrut = law("law", Some(x()), 0))),
                    ("no argument", set!(Field.scrut = law("law", None, 0))),
                    ("member", set!(Field.field = name(field))),
                ];
                (differ, vec![set!(Field.scrut = law("law", Some(var(0)), 1)), set!(Field.span = at)])
            }
            Term::Let { .. } => unreachable!("it is computed"),
            Term::Hole { .. } | Term::LeftOut { .. } | Term::ByType { .. } => return None,
            Term::Loop { .. } | Term::Continue { .. } | Term::Break { .. } => return None,
        })
    }

    /// What a name depends on, for each kind of term.
    #[test]
    fn every_part_counts() {
        let c = checked();
        let m = Machine::new(&c.core.globals, u64::MAX, Span::NONE);
        let mut ctx = Ctx { e: vec![Entry { name: "x".into(), ty: global("T"), mult: Mult::Many, def: None }; 5] };
        let mut forms = Forms::new(Form::Full);
        forms.keep(0, 5);
        let (span, name) = (Span::NONE, || Name::from("x"));
        let arm = |ctor: &str, binders: &[&str], body: TermRef| Arm {
            ctor: ctor.into(),
            binders: binders.iter().map(|b| (*b).into()).collect(),
            mults: vec![Mult::Many; binders.len()],
            body,
            span,
        };
        let law = apps(global("law"), &[var(0), mk(Term::LeftOut { span }), var(0)]);
        let samples = [
            Term::Var { idx: 0, span },
            Term::Global { name: "f".into(), span },
            Term::Type { level: 0, span },
            Term::Own { span },
            Term::Auto { span },
            Term::Int { value: 0, span },
            Term::Str { bytes: b"ab"[..].into(), span },
            Term::Float { bits: 0, span },
            Term::Pi { mult: Mult::Many, name: name(), dom: var(0), cod: var(0), span },
            Term::Lam { mult: Mult::Many, name: name(), dom: var(0), body: var(0), span },
            Term::App { fun: global("f"), arg: var(0), span },
            Term::App { fun: var(0), arg: var(0), span },
            Term::Eq { ty: var(0), lhs: var(1), rhs: var(2), span },
            Term::Refl { ty: var(0), val: var(1), span },
            Term::EqElim { ty: var(0), lhs: var(1), rhs: var(2), motive: var(0), proof: var(1), base: var(2), span },
            Term::Match {
                scrut: var(0),
                scrut_ty: Some(var(1)),
                eq_name: Some("h".into()),
                motive: Some(Motive { name: "z".into(), body: var(0) }),
                arms: vec![arm("one", &["x"], var(1)), arm("two", &[], var(4))],
                borrow: false,
                span,
            },
            // With or without a proof its arms are the same.
            Term::Match {
                scrut: global("c"),
                scrut_ty: Some(global("C")),
                eq_name: Some("h".into()),
                motive: Some(Motive { name: "z".into(), body: global("m") }),
                arms: vec![arm("one", &["x"], global("a")), arm("two", &[], global("b"))],
                borrow: false,
                span,
            },
            Term::Field { scrut: law, field: "show_is.of".into(), span },
        ];
        let mut id = |t: &Term| forms.named(&m, &mut ctx, 5, &mk(t.clone())).expect("enough fuel").name;
        // All of them, each against all others, so that no kind is taken for another one either.
        let mut all: HashMap<u32, String> = HashMap::new();
        let mut apart = |id: u32, what: String| {
            if let Some(other) = all.insert(id, what.clone()) {
                panic!("one name for {what} and {other}");
            }
        };
        for (i, t) in samples.iter().enumerate() {
            let (differ, same) = others(t).expect("a form");
            let this = id(t);
            apart(this, format!("sample {i}"));
            for (j, t) in same.iter().enumerate() {
                assert_eq!(id(t), this, "sample {i}, {j}");
            }
            for (what, t) in differ {
                apart(id(&t), format!("sample {i} with another {what}"));
            }
        }
        // All that are no number are one value.
        assert_eq!(id(&Term::Float { bits: f64::NAN.to_bits(), span }), id(&Term::Float { bits: f64::NAN.to_bits() | 1, span }));
        // What has no form has a name of its own each time.
        for t in [Term::Hole { span }, Term::LeftOut { span }, Term::Break { value: var(0), span }, Term::Continue { args: vec![], span }] {
            assert!(others(&t).is_none());
            for _ in 0..2 {
                apart(id(&t), format!("{t:?}"));
            }
        }
    }

    /// In the scope of the same number of variables, those behind the context are bound, and no others.
    #[test]
    fn the_context_ends_somewhere() {
        let c = checked();
        let m = Machine::new(&c.core.globals, u64::MAX, Span::NONE);
        let mut ctx = Ctx { e: vec![Entry { name: "x".into(), ty: global("T"), mult: Mult::Many, def: None }; 3] };
        let mut forms = Forms::new(Form::Full);
        forms.keep(0, 3);
        let t = apps(global("f"), &[var(0)]);
        let held = t.clone();
        let outer = forms.named(&m, &mut ctx, 3, &t).expect("enough fuel");
        let inner = forms.named(&m, &mut ctx, 2, &held).expect("enough fuel");
        assert!(outer.name != inner.name && outer.around.is_empty() && inner.around == [2]);
        // And what stands for the part says so.
        let args = |t: &TermRef| spine(t).1.len();
        assert_eq!(args(&forms.stand_in(&m, &mut ctx, 3, &t).expect("enough fuel")), 1);
        assert_eq!(args(&forms.stand_in(&m, &mut ctx, 2, &t).expect("enough fuel")), 2);
    }

    /// Whether a call was left as it is or opened is told for a part that has a name, too: it says which form is tried next.
    #[test]
    fn what_was_told_is_told_again() {
        let c = checked();
        let m = Machine::new(&c.core.globals, u64::MAX, Span::NONE);
        let told = || (m.left_a_call(), m.opened_a_call());
        // `twice(true, b)` takes an arm and comes to a stop at `b` in `pick(b)`.
        let call = apps(global("twice"), &[global("Bool.true"), var(0)]);
        let number = |def| Entry { name: "x".into(), ty: global(I64), mult: Mult::Many, def };
        let truth = Entry { name: "b".into(), ty: global(BOOL), mult: Mult::Many, def: None };
        for form in [Form::Short, Form::Open] {
            let mut forms = Forms::new(form);
            let mut ctx = Ctx { e: vec![truth.clone(), number(Some(apps(global(I64_ADD), &[call.clone(), call.clone()])))] };
            forms.keep(0, 2);
            let apart = apps(global("g"), &[apps(global("twice"), &[global("Bool.true"), var(1)])]);
            let held = apart.clone();
            for t in [&apart, &var(1)] {
                told();
                forms.named(&m, &mut ctx, 2, t).expect("enough fuel");
                let first = told();
                forms.named(&m, &mut ctx, 2, t).expect("enough fuel");
                assert_eq!(told(), first, "{t:?}");
                // Of the two the call says something, and the variable without a value nothing.
                assert_eq!(first.0 || first.1, Rc::ptr_eq(t, &held));
            }
            told();
            let sum = var(0);
            forms.named(&m, &mut ctx, 2, &sum).expect("enough fuel");
            let first = told();
            assert!(first.0 || first.1);
            forms.named(&m, &mut ctx, 2, &sum).expect("enough fuel");
            assert_eq!(told(), first);
        }
    }

    /// A part that is forgotten is read again and gets the name that it had.
    #[test]
    fn parts_stay_few() {
        let c = checked();
        let m = Machine::new(&c.core.globals, u64::MAX, Span::NONE);
        let mut forms = Forms::new(Form::Full);
        let mut ctx = Ctx { e: vec![Entry { name: "x".into(), ty: global(I64), mult: Mult::Many, def: None }] };
        forms.keep(0, 1);
        let mut first = None;
        for i in (0..MOST_PARTS as i64 + 10).chain([0]) {
            let t = apps(global("g"), &[mk(Term::Int { value: i, span: Span::NONE })]);
            let twice = [t.clone(), t];
            let names = twice.each_ref().map(|t| forms.named(&m, &mut ctx, 1, t).expect("enough fuel").name);
            assert_eq!(names[0], names[1]);
            if i == 0 {
                assert_eq!(*first.get_or_insert(names[0]), names[0]);
            }
            assert!(forms.parts.len() <= MOST_PARTS);
        }
        assert!(forms.parts.len() < 100);
    }

    /// Every name that the second checker gives while it checks these files of the library. With `VOW_NUMBERS` other files, which come after
    /// these.
    #[test]
    fn names_in_the_library() {
        vow_kernel::with_big_stack(|| {
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
            let more = std::env::var("VOW_NUMBERS").unwrap_or_default();
            let names = ["builtins", "std", "operators", "eq", "vec", "option", "list", "fun"];
            let (mut globals, mut kernel, mut second) = (vow_syntax::Globals::with_builtins(), vow_kernel::Env::new(), Rechecker::new());
            COMPARED.set(Some(0));
            for (i, f) in names.iter().map(|n| format!("std/{n}.vow")).chain(more.split_whitespace().map(String::from)).enumerate() {
                let text = std::fs::read_to_string(root.join(&f)).unwrap_or_else(|e| panic!("{f}: {e}"));
                let options = vow_syntax::ParseOptions { allow_builtin: true, visible: None };
                for d in vow_syntax::parse_file(&mut globals, i as u32, &text, &options).unwrap_or_else(|e| panic!("{f}: {e:?}")) {
                    let d = kernel.check_decl(&d).unwrap_or_else(|e| panic!("{}: {e:?}", d.name()));
                    second.add(&d).unwrap_or_else(|e| panic!("{}: {e:?}", d.name()));
                }
            }
            let names = COMPARED.take().expect("it was set");
            println!("{names} names compared");
            assert!(names > 500, "{names}");
        });
    }
}
