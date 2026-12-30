//! The elaborated declarations of a program as bytes, for a checker outside of this repository's Rust. `docs/internals/self.md`
//! describes the format, and `apps/vcheck` reads it.
//!
//! Nothing refers to a file, a place or the cache: a program and all that it imports are in one text of bytes, in the order in which
//! the second checker gets them. Places in the source are left out.

use std::collections::HashMap;

use crate::{Arm, Decl, Ends, FnDecl, FnKind, Link, Mult, Name, Param, Rounds, Run, Sort, Term, TermRef};

/// The first bytes. A change of the format changes the number.
pub const MAGIC: &[u8] = b"vow-core 1\n";

/// The most nodes that one declaration is written with, bytes of texts among them. A term can hold the same part many times, and here
/// each is written out.
pub const MOST_NODES: usize = 4_000_000;

/// Writes `decls`. The names of those that have more than [`MOST_NODES`] nodes come back; nothing of them but the name is written.
pub fn write<'d>(decls: impl IntoIterator<Item = &'d Decl>) -> (Vec<u8>, Vec<Name>) {
    let mut w = Writer::default();
    let (mut count, mut left_out) = (0u32, Vec::new());
    for d in decls {
        let start = w.out.len();
        w.u32(0);
        w.nodes = 0;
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
struct Writer {
    out: Vec<u8>,
    names: Vec<Name>,
    numbers: HashMap<Name, u32>,
    /// The constructors of each data type so far, in the order of its declaration.
    ctors: HashMap<Name, Vec<Name>>,
    nodes: usize,
}

impl Writer {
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

    fn params(&mut self, ps: &[Param]) {
        self.len(ps.len());
        for p in ps {
            self.mark(p.mult);
            self.name(&p.name);
            self.term(&p.ty);
        }
    }

    fn lends(&mut self, of: &crate::Lends) {
        self.u8(u8::from(of.is_some()));
    }

    /// What says that a function is more than its type and its body, as bits.
    fn function(&mut self, f: &FnDecl) {
        self.name(&f.name);
        let bits = [f.kind == FnKind::Proc, f.lends.is_some(), f.compile, f.member.is_some(), f.export, f.constant];
        self.u8(bits.iter().enumerate().map(|(i, b)| u8::from(*b) << i).sum());
        self.u8(match f.ends {
            Ends::Unsaid => 0,
            Ends::Always => 1,
            Ends::Forever => 2,
        });
        self.params(&f.params);
        self.term(&f.ret);
        self.u8(u8::from(f.decreases.is_some()));
        if let Some(m) = &f.decreases {
            self.term(m);
        }
        self.term(&f.body);
    }

    fn decl(&mut self, d: &Decl) {
        match d {
            Decl::Data(d) => {
                self.u8(0);
                self.name(&d.name);
                self.params(&d.params);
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
                }
            }
            Decl::Fn(f) => {
                self.u8(1);
                self.function(f);
            }
            Decl::Rec(r) => {
                self.u8(2);
                self.len(1 + r.rest.len());
                r.members().for_each(|f| self.function(f));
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
                self.params(&e.params);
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
                self.u32(*idx);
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
                self.all(&[dom, cod]);
            }
            Term::Lam { mult, name, dom, body, .. } => {
                self.u8(5);
                self.mark(*mult);
                self.name(name);
                self.all(&[dom, body]);
            }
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
                self.all(&[ty, val, body]);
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
                self.term(&motive.body);
                let (arms, data) = self.in_order(Some(ty), arms);
                self.len(arms.len());
                for a in arms {
                    self.name(&format!("{data}.{}", a.ctor));
                    self.len(a.binders.len());
                    for (i, b) in a.binders.iter().enumerate() {
                        self.mark(a.mults.get(i).copied().unwrap_or(Mult::Many));
                        self.name(b);
                    }
                    self.term(&a.body);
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
            Term::Auto { .. } => self.u8(15),
            Term::Loop { vars, ret, ends, body, .. } => {
                self.u8(16);
                self.len(vars.len());
                for v in vars {
                    self.mark(v.mult);
                    self.name(&v.name);
                    self.all(&[&v.ty, &v.init]);
                }
                self.term(ret);
                self.u8(match ends {
                    Rounds::Unsaid => 0,
                    Rounds::By(_) => 1,
                    Rounds::Apart => 2,
                    Rounds::Forever => 3,
                });
                self.all(&ends.measure().into_iter().chain([body]).collect::<Vec<_>>());
            }
            Term::Continue { args, .. } => {
                self.u8(17);
                self.len(args.len());
                args.iter().for_each(|a| self.term(a));
            }
            Term::Break { value, .. } => {
                self.u8(18);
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

    /// The first version of the format, byte by byte: a reader that somebody wrote must not find another one under the same number.
    #[test]
    fn version_1() {
        let sort: TermRef = Rc::new(Term::Type { level: 7, span: Span::NONE });
        let (bytes, left_out) = write(&[axiom("D", sort)]);
        assert!(left_out.is_empty());
        let mut want = b"vow-core 1\n".to_vec();
        // Two names: `D` and `p`.
        want.extend([2, 0, 0, 0, 1, 0, 0, 0, b'D', 1, 0, 0, 0, b'p']);
        // One declaration, and its length.
        want.extend([1, 0, 0, 0, 29, 0, 0, 0]);
        // A data type `D` with one parameter `p`, erased, of `Type 7`; in `Type 0`; no `decreases`; no constructor.
        want.extend([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 2, 7, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(bytes, want);
    }

    /// A term that shares its parts has more nodes than memory: its declaration is left out by name, and the next one is there.
    #[test]
    fn a_shared_term_is_left_out() {
        let one: TermRef = Rc::new(Term::Type { level: 0, span: Span::NONE });
        let twice = |t: TermRef, _| -> TermRef { Rc::new(Term::App { fun: t.clone(), arg: t, span: Span::NONE }) };
        let large = axiom("Large", (0..100).fold(one.clone(), twice));
        let (bytes, left_out) = write(&[large, axiom("D", one)]);
        assert_eq!(left_out, [Name::from("Large")]);
        assert!(bytes.len() < 200, "{}", bytes.len());
    }

    /// So is one with a long text, once or many times.
    #[test]
    fn a_long_text_is_left_out() {
        let text = |n: usize| -> TermRef { Rc::new(Term::Str { bytes: vec![b'x'; n].into(), span: Span::NONE }) };
        let half = text(MOST_NODES / 2);
        let twice: TermRef = Rc::new(Term::App { fun: half.clone(), arg: half, span: Span::NONE });
        let (bytes, left_out) = write(&[axiom("Long", text(MOST_NODES)), axiom("Twice", twice), axiom("D", text(10))]);
        assert_eq!(left_out, [Name::from("Long"), Name::from("Twice")]);
        assert!(bytes.len() < 200, "{}", bytes.len());
    }
}
