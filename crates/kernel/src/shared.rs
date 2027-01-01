//! Terms that are kept, each once.
//!
//! What the kernel fills in is written from values: the type of each `let`, the type of each scrutinee, the result of each match, the
//! arguments that a call leaves out. Under the same variables these say the same over and over. In the checker of certificates of
//! `apps/vcheck` the functions had 3.0 million nodes, of which 0.37 million differed. All of them are kept as long as the program
//! is checked, and the second checker, the checkers of other threads and the compiler each go through them again.
//!
//! So a node that is written for the elaborated declaration is looked up first ([`Shared::term`]), and the one that is there is taken if it
//! is the same in all: the constructor, each name, number, multiplicity and place in the source, and each part by its address. Parts are
//! made before the node, in the same way, so two parts with one address are one term. What comes out differs from what was asked
//! for in its addresses and in nothing else.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use vow_core::{Arm, Motive, Span, Term, TermRef};

use crate::globals::{Fast, FastHasher};
use crate::term_util::mk;

/// The least number of terms for which it is worth to look which are still in use.
const LEAST_ROOM: usize = 1 << 12;

/// By the hash of the node. Of two nodes with one hash the last one is here, and the other is written again when it is needed again.
pub(crate) struct Shared {
    all: RefCell<HashMap<u64, TermRef, Fast>>,
    /// With how many terms those are forgotten that nobody else holds.
    room: Cell<usize>,
    /// Stands in a node for the part that was taken out of it.
    nothing: TermRef,
}

impl Default for Shared {
    fn default() -> Self {
        Shared { all: RefCell::default(), room: Cell::new(LEAST_ROOM), nothing: mk(Term::Hole { span: Span::NONE }) }
    }
}

impl Shared {
    /// `t` as a term that is there once, if it is of a kind that `quote` writes.
    pub fn term(&self, t: Term) -> TermRef {
        let Some(hash) = hash(&t) else { return Rc::new(t) };
        let mut all = self.all.borrow_mut();
        if let Some(known) = all.get(&hash).filter(|known| same(known, &t)) {
            return known.clone();
        }
        let new = Rc::new(t);
        if all.len() >= self.room.get() {
            self.forget(&mut all);
            self.room.set(LEAST_ROOM.max(2 * all.len()));
        }
        all.insert(hash, new.clone());
        new
    }

    /// Takes out the terms that nobody else holds. A part of one may have been held by that alone, so it is looked at when the term is
    /// taken apart.
    fn forget(&self, all: &mut HashMap<u64, TermRef, Fast>) {
        let mut gone: Vec<TermRef> = all.extract_if(|_, t| Rc::strong_count(t) == 1).map(|(_, t)| t).collect();
        while let Some(mut node) = gone.pop().and_then(Rc::into_inner) {
            parts_of(&mut node, &mut |part| {
                let part = std::mem::replace(part, self.nothing.clone());
                // Held by what stands here, and by `all` if it is there.
                let at = hash(&part).filter(|h| all.get(h).is_some_and(|t| Rc::ptr_eq(t, &part)));
                if Rc::strong_count(&part) == 1 + usize::from(at.is_some()) {
                    at.and_then(|h| all.remove(&h));
                    gone.push(part);
                }
            });
        }
    }

    /// `t` with each part as a term that is there once.
    pub fn whole(&self, t: TermRef) -> TermRef {
        self.each(t, &mut HashMap::default())
    }

    /// `done`: the terms that stand in several places with what became of them. They are held, so an address stays that of one term.
    fn each(&self, t: TermRef, done: &mut HashMap<*const Term, (TermRef, TermRef), Fast>) -> TermRef {
        let (mut node, several) = match Rc::try_unwrap(t) {
            Ok(node) => (node, None),
            Err(t) => {
                if let Some((_, known)) = done.get(&Rc::as_ptr(&t)) {
                    return known.clone();
                }
                ((*t).clone(), Some(t))
            }
        };
        parts_of(&mut node, &mut |part| {
            let taken = std::mem::replace(part, self.nothing.clone());
            *part = self.each(taken, done);
        });
        let one = self.term(node);
        if let Some(t) = several {
            done.insert(Rc::as_ptr(&t), (t, one.clone()));
        }
        one
    }
}

/// The parts of a node of a kind that [`Shared::term`] takes.
fn parts_of(t: &mut Term, f: &mut dyn FnMut(&mut TermRef)) {
    match t {
        Term::Pi { dom: a, cod: b, .. }
        | Term::Lam { dom: a, body: b, .. }
        | Term::App { fun: a, arg: b, .. }
        | Term::Refl { ty: a, val: b, .. } => [a, b].into_iter().for_each(f),
        Term::Let { ty, val, body, .. } => ty.iter_mut().chain([val, body]).for_each(f),
        Term::Eq { ty, lhs, rhs, .. } => [ty, lhs, rhs].into_iter().for_each(f),
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => [ty, lhs, rhs, motive, proof, base].into_iter().for_each(f),
        Term::Match { scrut, scrut_ty, motive, arms, .. } => {
            let types = scrut_ty.iter_mut().chain(motive.iter_mut().map(|m| &mut m.body));
            [scrut].into_iter().chain(types).chain(arms.iter_mut().map(|a| &mut a.body)).for_each(f);
        }
        Term::Field { scrut, .. } => f(scrut),
        _ => {}
    }
}

fn hash(t: &Term) -> Option<u64> {
    let mut h = FastHasher::default();
    std::mem::discriminant(t).hash(&mut h);
    let parts = |h: &mut FastHasher, parts: &[&TermRef]| parts.iter().for_each(|p| Rc::as_ptr(p).hash(h));
    match t {
        Term::Var { idx, .. } => idx.hash(&mut h),
        Term::Global { name, .. } => name.hash(&mut h),
        Term::Type { level, .. } => level.hash(&mut h),
        Term::Int { value, .. } => value.hash(&mut h),
        Term::Float { bits, .. } => bits.hash(&mut h),
        Term::Own { .. } | Term::Auto { .. } => {}
        Term::Pi { dom, cod: of, .. } | Term::Lam { dom, body: of, .. } => parts(&mut h, &[dom, of]),
        Term::App { fun, arg, .. } => parts(&mut h, &[fun, arg]),
        Term::Eq { ty, lhs, rhs, .. } => parts(&mut h, &[ty, lhs, rhs]),
        Term::Refl { ty, val, .. } => parts(&mut h, &[ty, val]),
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => parts(&mut h, &[ty, lhs, rhs, motive, proof, base]),
        Term::Let { val, body, .. } => parts(&mut h, &[val, body]),
        Term::Field { scrut, .. } => parts(&mut h, &[scrut]),
        Term::Str { bytes, .. } => bytes.hash(&mut h),
        Term::Match { scrut, arms, .. } => {
            parts(&mut h, &[scrut]);
            arms.iter().for_each(|a| parts(&mut h, &[&a.body]));
        }
        _ => return None,
    }
    Some(h.finish())
}

/// Whether `a` and `b` are the same node.
fn same(a: &Term, b: &Term) -> bool {
    let parts = |a: &[&TermRef], b: &[&TermRef]| a.iter().zip(b).all(|(a, b)| Rc::ptr_eq(a, b));
    let both = |a: &Option<TermRef>, b: &Option<TermRef>| match (a, b) {
        (Some(a), Some(b)) => Rc::ptr_eq(a, b),
        (a, b) => a.is_none() && b.is_none(),
    };
    a.span() == b.span()
        && match (a, b) {
            (Term::Var { idx: a, .. }, Term::Var { idx: b, .. }) => a == b,
            (Term::Global { name: a, .. }, Term::Global { name: b, .. }) => a == b,
            (Term::Type { level: a, .. }, Term::Type { level: b, .. }) => a == b,
            (Term::Int { value: a, .. }, Term::Int { value: b, .. }) => a == b,
            (Term::Float { bits: a, .. }, Term::Float { bits: b, .. }) => a == b,
            (Term::Own { .. }, Term::Own { .. }) | (Term::Auto { .. }, Term::Auto { .. }) => true,
            (Term::Pi { mult: m, name: n, dom: d, cod: c, .. }, Term::Pi { mult, name, dom, cod, .. })
            | (Term::Lam { mult: m, name: n, dom: d, body: c, .. }, Term::Lam { mult, name, dom, body: cod, .. }) => {
                m == mult && n == name && parts(&[d, c], &[dom, cod])
            }
            (Term::Let { mult: m, name: n, ty: t, val: v, body: b, run: r, .. }, Term::Let { mult, name, ty, val, body, run, .. }) => {
                m == mult && n == name && r == run && both(t, ty) && parts(&[v, b], &[val, body])
            }
            (Term::Field { scrut: s, field: f, .. }, Term::Field { scrut, field, .. }) => f == field && Rc::ptr_eq(s, scrut),
            (Term::Str { bytes: a, .. }, Term::Str { bytes: b, .. }) => a == b,
            (Term::App { fun: f, arg: a, .. }, Term::App { fun, arg, .. }) => parts(&[f, a], &[fun, arg]),
            (Term::Eq { ty: t, lhs: l, rhs: r, .. }, Term::Eq { ty, lhs, rhs, .. }) => parts(&[t, l, r], &[ty, lhs, rhs]),
            (Term::Refl { ty: t, val: v, .. }, Term::Refl { ty, val, .. }) => parts(&[t, v], &[ty, val]),
            (
                Term::EqElim { ty: t, lhs: l, rhs: r, motive: m, proof: p, base: b, .. },
                Term::EqElim { ty, lhs, rhs, motive, proof, base, .. },
            ) => parts(&[t, l, r, m, p, b], &[ty, lhs, rhs, motive, proof, base]),
            (
                Term::Match { scrut: s, scrut_ty: t, eq_name: e, motive: m, arms: a, borrow: b, .. },
                Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, .. },
            ) => {
                let motives = match (m, motive) {
                    (Some(Motive { name: n, body: m }), Some(Motive { name, body })) => n == name && Rc::ptr_eq(m, body),
                    (m, motive) => m.is_none() && motive.is_none(),
                };
                let arm = |a: &Arm, b: &Arm| {
                    a.ctor == b.ctor && a.binders == b.binders && a.mults == b.mults && a.span == b.span && Rc::ptr_eq(&a.body, &b.body)
                };
                let all = a.len() == arms.len() && a.iter().zip(arms).all(|(a, b)| arm(a, b));
                b == borrow && e == eq_name && Rc::ptr_eq(s, scrut) && both(t, scrut_ty) && motives && all
            }
            _ => false,
        }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vow_core::{Mult, Run};

    fn at(n: u32) -> Span {
        Span::new(0, n, n + 1)
    }

    /// Nodes of each kind, of which each differs from the first of its kind in one thing. `p` are the parts that they have.
    fn nodes(p: &[TermRef; 2]) -> Vec<Term> {
        let [a, b] = [&p[0], &p[1]].map(|t| move || t.clone());
        let mut out = vec![Term::Own { span: at(1) }, Term::Own { span: at(2) }, Term::Auto { span: at(1) }, Term::Auto { span: at(2) }];
        for (n, s) in [(1, 1), (2, 1), (1, 2)] {
            let span = at(s);
            out.push(Term::Var { idx: n, span });
            out.push(Term::Global { name: format!("g{n}").into(), span });
            out.push(Term::Type { level: n, span });
            out.push(Term::Int { value: i64::from(n), span });
            out.push(Term::Str { bytes: Rc::from([n as u8]), span });
        }
        // Zero has two signs, and they are two numbers.
        out.extend([0.0f64, -0.0, 1.0].map(|x| Term::Float { bits: x.to_bits(), span: at(1) }));
        for (mult, name, x, y, s) in [
            (Mult::Many, "x", a(), a(), 1),
            (Mult::Ghost, "x", a(), a(), 1),
            (Mult::Many, "y", a(), a(), 1),
            (Mult::Many, "x", b(), a(), 1),
            (Mult::Many, "x", a(), b(), 1),
            (Mult::Many, "x", a(), a(), 2),
        ] {
            let (name, span) = (|| name.into(), at(s));
            out.push(Term::Pi { mult, name: name(), dom: x.clone(), cod: y.clone(), span });
            out.push(Term::Lam { mult, name: name(), dom: x.clone(), body: y.clone(), span });
            for (ty, run) in [(None, Run::Here), (None, Run::WithNext), (Some(a()), Run::Here), (Some(b()), Run::Here)] {
                out.push(Term::Let { mult, name: name(), ty, val: x.clone(), body: y.clone(), span, run });
            }
        }
        for (x, y, s) in [(a(), a(), 1), (b(), a(), 1), (a(), b(), 1), (a(), a(), 2)] {
            out.push(Term::App { fun: x.clone(), arg: y.clone(), span: at(s) });
            out.push(Term::Refl { ty: x, val: y, span: at(s) });
        }
        for other in 0..4 {
            let n = |i| if i == other { b() } else { a() };
            out.push(Term::Eq { ty: n(0), lhs: n(1), rhs: n(2), span: at(1) });
        }
        for other in 0..7 {
            let n = |i| if i == other { b() } else { a() };
            out.push(Term::EqElim { ty: n(0), lhs: n(1), rhs: n(2), motive: n(3), proof: n(4), base: n(5), span: at(1) });
        }
        for (scrut, field) in [(a(), "f"), (b(), "f"), (a(), "g")] {
            out.push(Term::Field { scrut, field: field.into(), span: at(1) });
        }
        // One thing in a `match`, or in its arm, is another.
        for other in 0..14 {
            let is = |i| i == other;
            let arm = Arm {
                ctor: if is(0) { "d" } else { "c" }.into(),
                binders: vec![if is(1) { "y" } else { "x" }.into()],
                mults: vec![if is(2) { Mult::Ghost } else { Mult::Many }],
                body: if is(3) { b() } else { a() },
                span: at(if is(4) { 2 } else { 1 }),
            };
            out.push(Term::Match {
                scrut: if is(5) { b() } else { a() },
                scrut_ty: if is(6) { None } else { Some(if is(7) { b() } else { a() }) },
                eq_name: if is(8) { Some("h".into()) } else { None },
                motive: if is(9) {
                    None
                } else {
                    Some(Motive { name: if is(10) { "w" } else { "z" }.into(), body: if is(11) { b() } else { a() } })
                },
                arms: if is(12) { vec![arm.clone(), arm] } else { vec![arm] },
                borrow: is(13),
                span: at(1),
            });
        }
        let last = out.last().cloned();
        // The same with nothing that differs.
        out.extend(last.map(|t| match t {
            Term::Match { scrut, scrut_ty, eq_name, motive, arms, span, .. } => {
                Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow: false, span }
            }
            t => t,
        }));
        out
    }

    fn leaves() -> [TermRef; 2] {
        // They read the same, so only the address tells them apart.
        [1, 1].map(|idx| mk(Term::Var { idx, span: at(9) }))
    }

    /// Two nodes are one only if each part is: with a name, a multiplicity or a place less in the comparison two of these would be one.
    #[test]
    fn a_node_is_taken_for_another_only_if_all_is_the_same() {
        let parts = leaves();
        let nodes = nodes(&parts);
        let shared = Shared::default();
        let made: Vec<TermRef> = nodes.iter().map(|t| shared.term(t.clone())).collect();
        for (i, a) in nodes.iter().enumerate() {
            assert_eq!(format!("{a:?}"), format!("{:?}", made[i]));
            for (j, b) in nodes.iter().enumerate() {
                assert_eq!(same(a, b), i == j, "{a:?}\n{b:?}");
                assert_eq!(Rc::ptr_eq(&made[i], &made[j]), i == j);
            }
            let once = shared.term(a.clone());
            assert!(Rc::ptr_eq(&once, &shared.term(a.clone())), "{a:?}");
        }
    }

    /// Of two nodes with one hash neither is taken for the other.
    #[test]
    fn a_hash_alone_says_nothing() {
        let shared = Shared::default();
        let nodes = nodes(&leaves());
        for (a, b) in nodes.iter().zip(&nodes[1..]) {
            shared.all.borrow_mut().insert(hash(b).expect("of a kind that is shared"), Rc::new(a.clone()));
            assert_eq!(format!("{:?}", shared.term(b.clone())), format!("{b:?}"));
        }
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 11) as usize % n
        }
    }

    /// Terms of these nodes in each other, of which some are one term in several places. Each comes out as it was, whatever was forgotten
    /// in between.
    #[test]
    fn a_whole_term_comes_out_as_it_was() {
        let mut r = Rng(0x5eed);
        let mut shared = Shared::default();
        let mut kept: Vec<(TermRef, String)> = Vec::new();
        for round in 0..400 {
            let mut pool: Vec<TermRef> = leaves().into();
            for _ in 0..r.below(12) {
                let parts = [0; 2].map(|_| pool[r.below(pool.len())].clone());
                let all = nodes(&parts);
                pool.push(Rc::new(all[r.below(all.len())].clone()));
            }
            let t = pool.last().cloned().expect("a leaf");
            let text = format!("{t:?}");
            if text.len() > 100_000 {
                continue;
            }
            // Held by others, and by nobody.
            let one = shared.whole(t.clone());
            drop(pool);
            let two = shared.whole(t);
            assert_eq!((format!("{one:?}"), format!("{two:?}")), (text.clone(), text.clone()));
            if round % 3 == 0 {
                kept.push((one, text));
            }
            // From now on each new term asks which are still in use.
            shared.room = Cell::new(1);
        }
        for (t, text) in kept {
            assert_eq!(format!("{t:?}"), text);
        }
    }

    /// `f(x, x)` of `f(x, x)` of .., written as a tree: one node for each level.
    #[test]
    fn a_tree_of_equal_parts_has_one_of_each() {
        fn tree(levels: u32) -> TermRef {
            let part = || if levels == 0 { mk(Term::Int { value: 1, span: at(1) }) } else { tree(levels - 1) };
            mk(Term::App { fun: part(), arg: part(), span: at(1) })
        }
        let t = tree(12);
        let text = format!("{t:?}");
        let shared = Shared::default();
        assert_eq!(format!("{:?}", shared.whole(t)), text);
        assert_eq!(shared.all.borrow().len(), 14);
    }

    /// What nobody holds is given up when there are many.
    #[test]
    fn terms_that_nobody_holds_are_forgotten() {
        let shared = Shared::default();
        let held: Vec<TermRef> = (0..100).map(|value| shared.term(Term::Int { value, span: at(1) })).collect();
        for value in 100..10 * LEAST_ROOM as i64 {
            shared.term(Term::Int { value, span: at(1) });
        }
        assert!(shared.all.borrow().len() <= LEAST_ROOM);
        for (value, t) in (0..).zip(&held) {
            assert!(Rc::ptr_eq(t, &shared.term(Term::Int { value, span: at(1) })));
        }
        // Terms in each other, of which the outermost was held last.
        for n in 0..LEAST_ROOM as u32 {
            (0..100).fold(shared.term(Term::Var { idx: n, span: at(1) }), |t, _| {
                shared.term(Term::App { fun: t.clone(), arg: t, span: at(1) })
            });
        }
        assert!(shared.all.borrow().len() <= 2 * LEAST_ROOM, "{}", shared.all.borrow().len());
    }
}
