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
        Forms { form, names: HashMap::default(), last: 0, defined: Vec::new(), parts: HashMap::default() }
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
}
