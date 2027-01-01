//! The elaborated declarations of a program as bytes, for a checker outside of this repository's Rust. `docs/internals/self.md`
//! describes the format, and `apps/vcheck` reads it.
//!
//! Nothing refers to a file, a place or the cache: a program and all that it imports are in one text of bytes, in the order in which
//! the second checker gets them. Places in the source are left out.

use std::collections::HashMap;

use crate::{Arm, Decl, Ends, FnDecl, FnKind, Link, Mult, Name, Param, Rounds, Run, Sort, Term, TermRef};

/// The first bytes. A change of the format changes the number.
pub const MAGIC: &[u8] = b"vow-core 5\n";

/// The most nodes that one declaration is written with, bytes of texts among them. A term can hold the same part many times, and here
/// each is written out.
pub const MOST_NODES: usize = 4_000_000;

/// Why the goal of an `auto` holds, for a checker that has no solver.
#[derive(Clone, Debug)]
pub enum Reason {
    /// Its two sides are equal by definition.
    Equal,
    /// It follows from what the types of these variables say, 0 for the innermost, each read in this form (`crates/recheck/src/facts.rs`):
    /// 0 as it stands, 1 and 2 computed but for some calls, 3 in normal form. The certificate counts them from 1.
    /// `plan`: the same in smaller steps, for terms as they stand, if there is one (`docs/internals/self.md`, "Plans").
    Facts { form: u8, facts: Vec<u32>, certificate: Vec<u8>, plan: Option<Vec<u8>> },
    /// This term has the same type. It is written in the place of the `auto`.
    Term(TermRef),
    /// Of a call of the function itself, in one with a measure: why the measure is less there, and why it is not below 0.
    Falls(Box<[Option<Reason>; 2]>),
    /// Of a loop: each round goes on with a part of what this variable of it is, 0 for the first.
    Part(u32),
    /// The term is at several places with as many variables in scope, whose goals have other reasons. Only one could be written.
    Several,
}

impl Reason {
    /// Whether a term that is written for one goal cannot stand for the other. A plan can: where it does not fit, nothing is proved.
    fn clashes(&self, other: &Reason) -> bool {
        match (self, other) {
            (Reason::Term(a), Reason::Term(b)) => as_bytes(a) != as_bytes(b),
            (Reason::Falls(a), Reason::Falls(b)) => a.iter().zip(b.iter()).any(|(a, b)| match (a, b) {
                (Some(a), Some(b)) => a.clashes(b),
                (a, b) => matches!(a.as_ref().or(b.as_ref()), Some(Reason::Term(_))),
            }),
            (a, b) => [a, b].iter().any(|r| matches!(r, Reason::Term(_) | Reason::Several)),
        }
    }
}

/// `t` as it is written, without its reasons and places in the source.
fn as_bytes(t: &TermRef) -> Vec<u8> {
    let mut w = Writer::default();
    w.term(t);
    w.out.extend(w.names.iter().flat_map(|n| [n.as_bytes(), b":"].concat()));
    w.out
}

/// Notes the reason of the term at this address, with so many variables in scope.
pub fn note(all: &mut Reasons, at: (usize, u32), reason: Reason) {
    let clash = all.get(&at).is_some_and(|old| old.clashes(&reason));
    all.insert(at, if clash { Reason::Several } else { reason });
}

/// The reasons that somebody found, for each `auto` by its address and the number of variables in its scope. A term that is there twice
/// can stand in two scopes.
pub type Reasons = HashMap<(usize, u32), Reason>;

/// The address of a term, for [`Reasons`].
pub fn address(t: &TermRef) -> usize {
    std::rc::Rc::as_ptr(t).cast::<u8>() as usize
}

/// Writes `decls`, each `auto` with its reason if it is in `reasons`. The names of those that have more than [`MOST_NODES`] nodes come back; nothing of them but the name is written.
pub fn write<'d>(decls: impl IntoIterator<Item = &'d Decl>, reasons: &Reasons) -> (Vec<u8>, Vec<Name>) {
    let mut w = Writer { reasons: Some(reasons), ..Writer::default() };
    let (mut count, mut left_out) = (0u32, Vec::new());
    for d in decls {
        let start = w.out.len();
        w.u32(0);
        (w.nodes, w.scope) = (0, 0);
        w.decl(d);
        if w.nodes > MOST_NODES {
            w.out.truncate(start + 4);
            w.u8(9);
            w.name(d.name());
            left_out.push(d.name().clone());
        }
        let bytes = size(w.out.len() - start - 4);
        w.out[start..start + 4].copy_from_slice(&bytes);
        count += 1;
    }
    let mut whole = MAGIC.to_vec();
    whole.extend_from_slice(&size(w.names.len()));
    for n in &w.names {
        whole.extend_from_slice(&size(n.len()));
        whole.extend_from_slice(n.as_bytes());
    }
    whole.extend_from_slice(&count.to_le_bytes());
    whole.extend_from_slice(&w.out);
    (whole, left_out)
}

fn size(n: usize) -> [u8; 4] {
    u32::try_from(n).unwrap_or(u32::MAX).to_le_bytes()
}

#[derive(Default)]
struct Writer<'r> {
    reasons: Option<&'r Reasons>,
    /// The variables in scope.
    scope: u32,
    out: Vec<u8>,
    names: Vec<Name>,
    numbers: HashMap<Name, u32>,
    /// The constructors of each data type so far, in the order of its declaration.
    ctors: HashMap<Name, Vec<Name>>,
    nodes: usize,
    /// In the body of a function that ends because a measure falls: its name and its parameters. The body is written with one more variable
    /// behind them, which stands for the function.
    falls: Option<(Name, u32)>,
    /// The variables that are written and are not in the program: how many, and how many of the program stand in front of them. The innermost last.
    more: Vec<(u32, u32)>,
    loops: Vec<Around>,
}

/// A loop that is being written.
#[derive(Clone, Copy)]
struct Around {
    /// The variables of the program in front of its body.
    scope: u32,
    /// It has no variables. It is written with one of the type `Unit`.
    bare: bool,
    /// It ends because a measure gets smaller.
    measured: bool,
}

impl Writer<'_> {
    fn u8(&mut self, x: u8) {
        self.out.push(x);
    }

    fn u32(&mut self, x: u32) {
        self.out.extend_from_slice(&x.to_le_bytes());
    }

    fn len(&mut self, n: usize) {
        self.out.extend_from_slice(&size(n));
    }

    fn name(&mut self, n: &str) {
        let k = match self.numbers.get(n) {
            Some(k) => *k,
            None => {
                let (k, n) = (u32::try_from(self.names.len()).unwrap_or(u32::MAX), Name::from(n));
                self.names.push(n.clone());
                self.numbers.insert(n, k);
                k
            }
        };
        self.u32(k);
    }

    fn mark(&mut self, m: Mult) {
        self.u8(match m {
            Mult::Ghost => 0,
            Mult::Many => 1,
            Mult::Linear => 2,
            Mult::Ref => 3,
        });
    }

    fn sort(&mut self, s: Sort) {
        match s {
            Sort::Type(level) => {
                self.u8(2);
                self.u32(level);
            }
            Sort::Own => self.u8(3),
        }
    }

    /// They are in scope behind it.
    fn params(&mut self, ps: &[Param]) {
        self.lent_from(ps, None);
    }

    /// The same for those of a function whose result is a part of `of`: these parameters have the mark 4. It says `ref` too, so if one
    /// of them is not `ref`, or is not there, none gets it: the function lends then, and from nothing.
    fn lent_from(&mut self, ps: &[Param], of: Option<&[u32]>) {
        let of = of.filter(|of| of.iter().all(|k| ps.get(*k as usize).is_some_and(|p| p.mult == Mult::Ref)));
        self.len(ps.len());
        for (i, p) in ps.iter().enumerate() {
            match of {
                Some(of) if of.iter().any(|k| *k as usize == i) => self.u8(4),
                _ => self.mark(p.mult),
            }
            self.name(&p.name);
            self.term(&p.ty);
            self.scope += 1;
        }
    }

    /// `t`, with `n` more variables.
    fn under(&mut self, n: usize, t: &TermRef) {
        let n = u32::try_from(n).unwrap_or(u32::MAX);
        self.scope = self.scope.saturating_add(n);
        self.term(t);
        self.scope = self.scope.saturating_sub(n);
    }

    fn lends(&mut self, of: &crate::Lends) {
        self.u8(u8::from(of.is_some()));
    }

    /// What says that a function is more than its type and its body, as bits.
    fn function(&mut self, f: &FnDecl, group: bool) {
        let outside = self.scope;
        self.name(&f.name);
        let bits = [f.kind == FnKind::Proc, f.lends.is_some(), f.compile, f.member.is_some(), f.export, f.constant];
        self.u8(bits.iter().enumerate().map(|(i, b)| u8::from(*b) << i).sum());
        self.u8(match f.ends {
            Ends::Unsaid => 0,
            Ends::Always => 1,
            Ends::Forever => 2,
        });
        self.lent_from(&f.params, f.lends.as_deref());
        self.term(&f.ret);
        // 1: the calls in the body are as they stand. 2: they are those of a variable, each with its reasons to end.
        let alone = !group && self.reasons.is_some();
        self.u8(if f.decreases.is_none() { 0 } else { 1 + u8::from(alone) });
        if let Some(m) = &f.decreases {
            self.term(m);
            if alone {
                self.falls = Some((f.name.clone(), self.scope));
                self.more.push((1, self.scope));
            }
        }
        self.term(&f.body);
        self.falls = None;
        self.more.clear();
        self.scope = outside;
    }

    fn decl(&mut self, d: &Decl) {
        match d {
            Decl::Data(d) => {
                self.u8(0);
                self.name(&d.name);
                self.params(&d.params);
                let inside = self.scope;
                self.sort(d.sort);
                // Those of the first field that has some: a reader learns that the layout depends on something that it has to prove.
                self.u8(u8::from(!d.ends.is_empty()));
                if let Some(b) = d.ends.first() {
                    self.out.extend_from_slice(&b.from.to_le_bytes());
                    self.out.extend_from_slice(&b.to.to_le_bytes());
                }
                let names: Vec<Name> = d.ctors.iter().map(|c| c.name.clone()).collect();
                self.ctors.insert(d.name.clone(), names);
                self.len(d.ctors.len());
                for c in &d.ctors {
                    self.name(&format!("{}.{}", d.name, c.name));
                    self.params(&c.fields);
                    self.scope = inside;
                }
            }
            Decl::Fn(f) => {
                self.u8(1);
                self.function(f, false);
            }
            Decl::Rec(r) => {
                self.u8(2);
                self.len(1 + r.rest.len());
                r.members().for_each(|f| self.function(f, true));
            }
            Decl::Axiom(a) => {
                self.u8(3);
                self.name(&a.name);
                self.term(&a.ty);
            }
            Decl::Extern(e) => {
                self.u8(4);
                self.name(&e.name);
                self.u8(u8::from(e.kind == FnKind::Proc));
                self.u8(match e.link {
                    Link::Builtin => 0,
                    Link::Import { .. } => 1,
                    Link::C(_) => 2,
                });
                self.lent_from(&e.params, e.lends.as_deref());
                self.term(&e.ret);
                self.lends(&e.lends);
            }
            Decl::TypeConst(c) => {
                self.u8(5);
                self.name(&c.name);
                self.params(&c.params);
                self.sort(c.sort);
            }
        }
    }

    /// The arms in the order of the constructors, whatever the order in the program is, and the data type.
    fn in_order<'a>(&self, scrut_ty: Option<&TermRef>, arms: &'a [Arm]) -> (Vec<&'a Arm>, Name) {
        let mut all: Vec<&Arm> = arms.iter().collect();
        let mut head = scrut_ty;
        while let Some(Term::App { fun, .. }) = head.map(|t| &**t) {
            head = Some(fun);
        }
        let Some(Term::Global { name, .. }) = head.map(|t| &**t) else { return (all, "?".into()) };
        if let Some(ctors) = self.ctors.get(name) {
            all.sort_by_key(|a| ctors.iter().position(|c| *c == a.ctor));
        }
        (all, name.clone())
    }

    /// The variable `idx`, where it is written.
    fn place(&self, idx: u32) -> u32 {
        let before = self.scope.saturating_sub(idx).saturating_sub(1);
        self.more.iter().rev().take_while(|(_, scope)| before < *scope).fold(idx, |i, (n, _)| i.saturating_add(*n))
    }

    /// A plan, whose first bytes name the variables that it takes its facts from: how many, and for each its kind and its number.
    fn plan(&mut self, plan: &[u8]) {
        let mut plan = plan.to_vec();
        let picks = plan.first().map_or(0, |n| usize::from(*n) * 5);
        for pick in plan.get_mut(1..=picks).into_iter().flat_map(|p| p.as_chunks_mut::<5>().0) {
            if let Some(idx) = pick.last_chunk_mut::<4>() {
                *idx = self.place(u32::from_le_bytes(*idx)).to_le_bytes();
            }
        }
        self.len(plan.len());
        self.out.extend_from_slice(&plan);
    }

    /// A call of the function whose measure falls, if `t` is one: that of the variable, with the two reasons behind the parameters.
    fn falling(&mut self, t: &TermRef) -> bool {
        let Some((name, n)) = &self.falls else { return false };
        let (n, mut args, mut head) = (*n, Vec::new(), t);
        while let Term::App { fun, arg, .. } = &**head {
            args.push(arg);
            head = fun;
        }
        let Some(rest) = args.len().checked_sub(n as usize) else { return false };
        if !matches!(&**head, Term::Global { name: f, .. } if f == name) {
            return false;
        }
        let at = (address(t), self.scope);
        let (less, least) = match self.reasons.and_then(|r| r.get(&at)) {
            Some(Reason::Falls(two)) => (two[0].as_ref(), two[1].as_ref()),
            _ => (None, None),
        };
        self.nodes += args.len() + 2;
        (0..args.len() + 2).for_each(|_| self.u8(6));
        self.u8(0);
        // It stands right behind the parameters, in front of what loops add.
        let added: u32 = self.more.iter().skip(1).map(|(n, _)| n).sum();
        self.u32(self.scope.saturating_sub(n).saturating_add(added));
        args.reverse();
        self.all(&args[..args.len() - rest]);
        self.reason(less);
        self.reason(least);
        self.all(&args[args.len() - rest..]);
        true
    }

    /// An `auto`, and why it holds: 0 if that is not known, 1 for [`Reason::Equal`], 2 with the form and the rest for facts, and 3 for the same with a plan behind it.
    fn reason(&mut self, reason: Option<&Reason>) {
        if !matches!(reason, Some(Reason::Term(_))) {
            self.u8(15);
        }
        match reason {
            None | Some(Reason::Falls(_) | Reason::Part(_) | Reason::Several) => self.u8(0),
            Some(Reason::Equal) => self.u8(1),
            Some(Reason::Facts { form, facts, certificate, plan }) => {
                self.nodes += facts.len() + certificate.len() + plan.as_ref().map_or(0, Vec::len);
                if self.nodes > MOST_NODES {
                    return;
                }
                self.u8(if plan.is_some() { 3 } else { 2 });
                self.u8(*form);
                self.len(facts.len());
                facts.iter().for_each(|f| self.u32(self.place(*f)));
                self.len(certificate.len());
                self.out.extend_from_slice(certificate);
                if let Some(plan) = plan {
                    self.plan(plan);
                }
            }
            Some(Reason::Term(t)) => self.term(t),
        }
    }

    fn global(&mut self, name: &str) {
        self.u8(1);
        self.name(name);
    }

    fn all(&mut self, ts: &[&TermRef]) {
        ts.iter().for_each(|t| self.term(t));
    }

    fn term(&mut self, t: &TermRef) {
        self.nodes += 1;
        if self.nodes > MOST_NODES {
            return;
        }
        match &**t {
            Term::Var { idx, .. } => {
                self.u8(0);
                self.u32(self.place(*idx));
            }
            Term::Global { name, .. } => {
                self.u8(1);
                self.name(name);
            }
            Term::Type { level, .. } => {
                self.u8(2);
                self.u32(*level);
            }
            Term::Own { .. } => self.u8(3),
            Term::Pi { mult, name, dom, cod, .. } => {
                self.u8(4);
                self.mark(*mult);
                self.name(name);
                self.term(dom);
                self.under(1, cod);
            }
            Term::Lam { mult, name, dom, body, .. } => {
                self.u8(5);
                self.mark(*mult);
                self.name(name);
                self.term(dom);
                self.under(1, body);
            }
            Term::App { .. } if self.falling(t) => {}
            Term::App { fun, arg, .. } => {
                self.u8(6);
                self.all(&[fun, arg]);
            }
            Term::Let { mult, name, ty: Some(ty), val, body, run, .. } => {
                self.u8(7);
                self.mark(*mult);
                self.name(name);
                self.u8(match run {
                    Run::Here => 0,
                    Run::WithNext => 1,
                    Run::Spawn => 2,
                });
                self.all(&[ty, val]);
                self.under(1, body);
            }
            Term::Int { value, .. } => {
                self.u8(8);
                self.out.extend_from_slice(&value.to_le_bytes());
            }
            Term::Eq { ty, lhs, rhs, .. } => {
                self.u8(9);
                self.all(&[ty, lhs, rhs]);
            }
            Term::Refl { ty, val, .. } => {
                self.u8(10);
                self.all(&[ty, val]);
            }
            Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
                self.u8(11);
                self.all(&[ty, lhs, rhs, motive, proof, base]);
            }
            Term::Match { scrut, scrut_ty: Some(ty), eq_name, motive: Some(motive), arms, borrow, .. } => {
                self.u8(12);
                self.u8(u8::from(eq_name.is_some()) + 2 * u8::from(*borrow));
                self.name(eq_name.as_deref().unwrap_or(""));
                self.all(&[scrut, ty]);
                self.name(&motive.name);
                self.under(1, &motive.body);
                let (arms, data) = self.in_order(Some(ty), arms);
                self.len(arms.len());
                for a in arms {
                    self.name(&format!("{data}.{}", a.ctor));
                    self.len(a.binders.len());
                    for (i, b) in a.binders.iter().enumerate() {
                        self.mark(a.mults.get(i).copied().unwrap_or(Mult::Many));
                        self.name(b);
                    }
                    self.under(a.binders.len() + usize::from(eq_name.is_some()), &a.body);
                }
            }
            Term::Str { bytes, .. } => {
                // A byte of a text counts like a node.
                self.nodes += bytes.len();
                if self.nodes > MOST_NODES {
                    return;
                }
                self.u8(13);
                self.len(bytes.len());
                self.out.extend_from_slice(bytes);
            }
            Term::Float { bits, .. } => {
                self.u8(14);
                self.out.extend_from_slice(&crate::canonical_f64(*bits).to_le_bytes());
            }
            Term::Auto { .. } => self.reason(self.reasons.and_then(|r| r.get(&(address(t), self.scope)))),
            Term::Loop { vars, ret, ends, body, .. } => {
                self.u8(16);
                let bare = vars.is_empty();
                self.len(vars.len().max(1));
                if bare {
                    self.mark(Mult::Many);
                    self.name("_");
                    self.global("Unit");
                    self.global("Unit.unit");
                }
                for (i, v) in vars.iter().enumerate() {
                    self.mark(v.mult);
                    self.name(&v.name);
                    self.under(i, &v.ty);
                    self.term(&v.init);
                }
                self.term(ret);
                let inside = self.scope.saturating_add(u32::try_from(vars.len()).unwrap_or(u32::MAX));
                match ends {
                    Rounds::Unsaid => self.u8(0),
                    Rounds::By(m) => {
                        self.u8(1);
                        self.more.push((u32::from(bare), inside));
                        self.under(vars.len(), m);
                        self.more.pop();
                    }
                    Rounds::Apart => {
                        self.u8(2);
                        let part = self.reasons.and_then(|r| r.get(&(address(t), self.scope)));
                        self.u32(if let Some(Reason::Part(p)) = part { *p } else { 0 });
                    }
                    Rounds::Forever => self.u8(3),
                }
                // `continue` and `break` are two more variables behind those of the loop.
                self.more.push((2 + u32::from(bare), inside));
                self.loops.push(Around { scope: inside, bare, measured: matches!(ends, Rounds::By(_)) });
                self.under(vars.len(), body);
                self.loops.pop();
                self.more.pop();
            }
            Term::Continue { args, .. } => {
                let Some(around) = self.loops.last().copied() else { return self.u8(17) };
                let calls = args.len() + usize::from(around.bare) + usize::from(around.measured);
                self.nodes += calls;
                (0..calls).for_each(|_| self.u8(6));
                self.u8(0);
                self.u32(1 + self.scope.saturating_sub(around.scope));
                if around.bare {
                    self.global("Unit.unit");
                }
                args.iter().for_each(|a| self.term(a));
                if around.measured {
                    self.reason(self.reasons.and_then(|r| r.get(&(address(t), self.scope))));
                }
            }
            Term::Break { value, .. } => {
                let Some(around) = self.loops.last().copied() else { return self.u8(18) };
                self.nodes += 1;
                self.u8(6);
                self.u8(0);
                self.u32(self.scope.saturating_sub(around.scope));
                self.term(value);
            }
            Term::Field { scrut, field, .. } => {
                self.u8(19);
                self.name(field);
                self.term(scrut);
            }
            Term::LeftOut { .. } => self.u8(20),
            // None of these is in what a checker accepted: a hole, a call without its function, a `let` or a `match` without its types.
            Term::Hole { .. } | Term::ByType { .. } | Term::Let { ty: None, .. } | Term::Match { .. } => self.u8(21),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DataDecl, Span};
    use std::rc::Rc;

    fn axiom(name: &str, ty: TermRef) -> Decl {
        let params = vec![Param { mult: Mult::Ghost, name: "p".into(), ty, span: Span::NONE }];
        Decl::Data(DataDecl { name: name.into(), params, sort: Sort::Type(0), ctors: Vec::new(), ends: Vec::new(), span: Span::NONE })
    }

    /// The fifth version of the format, byte by byte: a reader that somebody wrote must not find another one under the same number.
    #[test]
    fn version_5() {
        let sort: TermRef = Rc::new(Term::Type { level: 7, span: Span::NONE });
        let (bytes, left_out) = write(&[axiom("D", sort)], &Reasons::new());
        assert!(left_out.is_empty());
        let mut want = b"vow-core 5\n".to_vec();
        // Two names: `D` and `p`.
        want.extend([2, 0, 0, 0, 1, 0, 0, 0, b'D', 1, 0, 0, 0, b'p']);
        // One declaration, and its length.
        want.extend([1, 0, 0, 0, 29, 0, 0, 0]);
        // A data type `D` with one parameter `p`, erased, of `Type 7`; in `Type 0`; no `decreases`; no constructor.
        want.extend([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 2, 7, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(bytes, want);
    }

    /// The parameter that the result is a part of has a mark of its own, and only that one.
    #[test]
    fn the_lent_parameter_is_marked() {
        let n: TermRef = Rc::new(Term::Global { name: "Str".into(), span: Span::NONE });
        let f = |second: Mult, lends: Option<Vec<u32>>| {
            let param = |name: &str| Param {
                mult: if name == "a" { Mult::Ref } else { second },
                name: name.into(),
                ty: n.clone(),
                span: Span::NONE,
            };
            let params = vec![param("a"), param("b")];
            let body: TermRef = Rc::new(Term::Var { idx: 0, span: Span::NONE });
            Decl::Fn(FnDecl {
                assumes: Vec::new(),
                member: None,
                kind: FnKind::Total,
                name: "f".into(),
                params,
                ret: n.clone(),
                body,
                export: false,
                compile: false,
                constant: false,
                lends,
                decreases: None,
                ends: Ends::Unsaid,
                span: Span::NONE,
            })
        };
        let marks = |second, lends| {
            let bytes = write(&[f(second, lends)], &Reasons::new()).0;
            // The names are `f`, `a`, `Str` and `b`. A parameter is its mark, its name, and 1 and the name of its type.
            [1, 3].map(|name| {
                let rest = [name, 0, 0, 0, 1, 2, 0, 0, 0];
                let at: Vec<usize> = (1..bytes.len()).filter(|i| bytes[*i..].starts_with(&rest)).collect();
                assert_eq!(at.len(), 1, "{bytes:?}");
                bytes[at[0] - 1]
            })
        };
        assert_eq!(marks(Mult::Ref, None), [3, 3]);
        assert_eq!(marks(Mult::Ref, Some(vec![1])), [3, 4]);
        assert_eq!(marks(Mult::Ref, Some(vec![0, 1])), [4, 4]);
        // A mark that is not `ref` stays what it is, and the function lends from nothing.
        assert_eq!(marks(Mult::Linear, Some(vec![0, 1])), [3, 2]);
        assert_eq!(marks(Mult::Ghost, Some(vec![1])), [3, 0]);
        assert_eq!(marks(Mult::Ref, Some(vec![0, 7])), [3, 3]);
    }

    /// The reason of an `auto` stands behind it. One term in two scopes has two, and what has none says so.
    #[test]
    fn a_reason_stands_behind_its_auto() {
        let auto: TermRef = Rc::new(Term::Auto { span: Span::NONE });
        let lam = |body: TermRef| -> TermRef {
            Rc::new(Term::Lam { mult: Mult::Many, name: "p".into(), dom: auto.clone(), body, span: Span::NONE })
        };
        let decl = |t: TermRef| Decl::Axiom(crate::AxiomDecl { name: "D".into(), ty: t, span: Span::NONE });
        let mut reasons = Reasons::new();
        reasons.insert((address(&auto), 0), Reason::Equal);
        reasons.insert((address(&auto), 1), Reason::Facts { form: 3, facts: vec![0], certificate: vec![1, 1], plan: None });
        let d = decl(lam(lam(auto.clone())));
        let (bytes, _) = write([&d], &reasons);
        // The names `D` and `p`, one declaration, an axiom with the name `D`.
        let mut want = b"vow-core 5\n".to_vec();
        want.extend([2, 0, 0, 0, 1, 0, 0, 0, b'D', 1, 0, 0, 0, b'p', 1, 0, 0, 0, 38, 0, 0, 0, 3, 0, 0, 0, 0]);
        want.extend([5, 1, 1, 0, 0, 0, 15, 1]);
        want.extend([5, 1, 1, 0, 0, 0, 15, 2, 3, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 1]);
        want.extend([15, 0]);
        assert_eq!(bytes, want);
        // Without reasons each says 0.
        assert_eq!(write([&d], &Reasons::new()).0.len() + 15, bytes.len());
    }

    /// The body of a function with a measure calls the variable behind its parameters, with the two reasons that the call has. What stands in
    /// the scope of the parameters counts one more, in terms, facts and plans; the measure stands outside. A reason that is a term is that term.
    #[test]
    fn calls_of_a_function_with_a_measure() {
        let term = |t: Term| -> TermRef { Rc::new(t) };
        let var = |idx: u32| term(Term::Var { idx, span: Span::NONE });
        let own = || term(Term::Own { span: Span::NONE });
        let call = term(Term::App { fun: term(Term::Global { name: "f".into(), span: Span::NONE }), arg: var(1), span: Span::NONE });
        let body = term(Term::Lam { mult: Mult::Many, name: "p".into(), dom: own(), body: call.clone(), span: Span::NONE });
        let f = FnDecl {
            assumes: Vec::new(),
            member: None,
            kind: FnKind::Total,
            name: "f".into(),
            params: vec![Param { mult: Mult::Many, name: "p".into(), ty: own(), span: Span::NONE }],
            ret: own(),
            body,
            export: false,
            compile: false,
            constant: false,
            lends: None,
            decreases: Some(var(0)),
            ends: Ends::Unsaid,
            span: Span::NONE,
        };
        // The type of the variable 1, and of the variable 0, which the `fn` has.
        let plan = vec![2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0];
        let less = Reason::Facts { form: 0, facts: vec![1], certificate: vec![], plan: Some(plan) };
        let reasons = Reasons::from([((address(&call), 2), Reason::Falls(Box::new([Some(less), Some(Reason::Term(var(1)))])))]);
        let whole = write([&Decl::Fn(f.clone())], &reasons).0;
        // The measure, and the body: the `fn`, three calls, the variable for `f`, and the argument.
        let mut want = vec![2, 0, 0, 0, 0, 0, 5, 1, 1, 0, 0, 0, 3, 6, 6, 6, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0];
        want.extend([15, 3, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]);
        want.extend([17, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0]);
        want.extend([0, 2, 0, 0, 0]);
        assert!(whole.ends_with(&want), "{whole:?}");
        // In a group the calls are as they stand, and the byte before the measure says so.
        let group = write([&Decl::Rec(crate::RecDecl { first: f, rest: Vec::new(), span: Span::NONE })], &reasons).0;
        assert!(group.ends_with(&[1, 0, 0, 0, 0, 0, 5, 1, 1, 0, 0, 0, 3, 6, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0]));
    }

    /// `continue` and `break` are calls of two variables in front of the body, which all that stands outside of it counts. A loop without variables
    /// has one of the type `Unit`. `continue` brings why the measure gets smaller.
    #[test]
    fn rounds_are_calls() {
        let term = |t: Term| -> TermRef { Rc::new(t) };
        let var = |idx: u32| term(Term::Var { idx, span: Span::NONE });
        let own = || term(Term::Own { span: Span::NONE });
        let lam = |body: TermRef| term(Term::Lam { mult: Mult::Many, name: "p".into(), dom: own(), body, span: Span::NONE });
        let round = |vars: Vec<crate::LoopVar>, ends: Rounds, body: TermRef| {
            lam(term(Term::Loop { vars, ret: own(), ends, body, span: Span::NONE }))
        };
        let bytes = |t: TermRef, reasons: &Reasons| {
            write([&Decl::Axiom(crate::AxiomDecl { name: "D".into(), ty: t, span: Span::NONE })], reasons).0
        };
        let again = term(Term::Continue { args: vec![], span: Span::NONE });
        let reasons = Reasons::from([((address(&again), 1), Reason::Equal)]);
        let bare = bytes(round(vec![], Rounds::By(var(0)), again), &reasons);
        // The names are `D`, `p`, `_`, `Unit` and `Unit.unit`. One variable, its type and its first value, the type of the loop, and the measure,
        // which sees `p` behind the variable.
        let mut want = vec![5, 1, 1, 0, 0, 0, 3, 16, 1, 0, 0, 0, 1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 1, 4, 0, 0, 0, 3, 1, 0, 1, 0, 0, 0];
        // `continue(Unit.unit, auto)`.
        want.extend([6, 6, 0, 1, 0, 0, 0, 1, 4, 0, 0, 0, 15, 1]);
        assert!(bare.ends_with(&want), "{bare:?}");
        // `loop (p: Own = p) -> Own { fn(p: Own) => break(p of the loop) }`: behind `break` stand `continue`, and then the variable.
        let one = crate::LoopVar { mult: Mult::Many, name: "p".into(), ty: own(), init: var(0), span: Span::NONE };
        let stop = term(Term::Break { value: var(1), span: Span::NONE });
        let inner = bytes(round(vec![one], Rounds::Unsaid, lam(stop)), &Reasons::new());
        let mut want = vec![16, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 5, 1, 1, 0, 0, 0, 3];
        want.extend([6, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0]);
        assert!(inner.ends_with(&want), "{inner:?}");
        // Outside of a loop there is no such variable.
        for (t, tag) in [(Term::Continue { args: vec![], span: Span::NONE }, 17), (Term::Break { value: own(), span: Span::NONE }, 18)] {
            assert_eq!(bytes(term(t), &Reasons::new()).last(), Some(&tag));
        }
    }

    /// A term that shares its parts has more nodes than memory: its declaration is left out by name, and the next one is there.
    #[test]
    fn a_shared_term_is_left_out() {
        let one: TermRef = Rc::new(Term::Type { level: 0, span: Span::NONE });
        let twice = |t: TermRef, _| -> TermRef { Rc::new(Term::App { fun: t.clone(), arg: t, span: Span::NONE }) };
        let large = axiom("Large", (0..100).fold(one.clone(), twice));
        let (bytes, left_out) = write(&[large, axiom("D", one)], &Reasons::new());
        assert_eq!(left_out, [Name::from("Large")]);
        assert!(bytes.len() < 200, "{}", bytes.len());
    }

    /// So is one with a long text, once or many times.
    #[test]
    fn a_long_text_is_left_out() {
        let text = |n: usize| -> TermRef { Rc::new(Term::Str { bytes: vec![b'x'; n].into(), span: Span::NONE }) };
        let half = text(MOST_NODES / 2);
        let twice: TermRef = Rc::new(Term::App { fun: half.clone(), arg: half, span: Span::NONE });
        let (bytes, left_out) = write(&[axiom("Long", text(MOST_NODES)), axiom("Twice", twice), axiom("D", text(10))], &Reasons::new());
        assert_eq!(left_out, [Name::from("Long"), Name::from("Twice")]);
        assert!(bytes.len() < 200, "{}", bytes.len());
    }
}
