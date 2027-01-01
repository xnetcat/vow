//! A full binary serialisation of declarations, with binder names and spans.
//!
//! Spans are written relative to a *base*, the span of the declaration being written:
//! a span in the base's file that lies inside the base is written as an offset from the
//! base's start and a length, without the file number, so it reads back at the same place
//! relative to whatever base the reader supplies. `Span::NONE` is written as such. A span
//! inside another declaration (the kernel copies some, such as the arms of a stuck
//! `match`, from a dependency into the annotations it fills in) is written relative to
//! that declaration, by name, when the writer is given an *anchor* function that finds
//! it; the reader then needs a *resolver* giving that declaration's current span. Any
//! other span is written absolutely.
//!
//! The reader takes untrusted bytes. It never panics, allocates at most in proportion to
//! the input (every length is checked against the bytes left before anything is built),
//! and refuses nesting deeper than [`MAX_DEPTH`]. Callers run both directions on a big
//! stack (see `crate::stack`), because both recurse over terms.

use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use vow_core::foreign::Foreign;
use vow_core::{
    Arith, Arm, Assumed, AxiomDecl, Between, CtorDecl, DataDecl, Decl, Ends, ExternDecl, FnDecl, FnKind, Form, Lends, Limit, Link, LoopVar,
    MemberOf, Motive, Mult, Name, NoFunction, Not, Nth, Param, RecDecl, Rounds, Run, Sort, Span, Term, TermRef, TypeConstDecl, With,
};

/// The deepest term nesting the reader accepts. Equal to the kernel's own limit, so
/// nothing the kernel accepted is refused here.
pub(crate) const MAX_DEPTH: usize = 20_000;

/// The first bytes of a declaration are written without looking for terms that come again, and as many terms are visited so. Most
/// declarations end before.
const SHORT: usize = 2048;

/// Before a term that may come again: it gets the next number.
const KEEP: u8 = 254;
/// Before the number of a term that was read.
const AGAIN: u8 = 255;

/// Finds the declaration (other than the one being written) whose span contains a span.
pub(crate) type Anchor<'a> = &'a dyn Fn(Span) -> Option<(Name, Span)>;
/// The current span of a declaration named in an anchored span.
pub(crate) type Resolver<'a> = &'a dyn Fn(&str) -> Option<Span>;

/// Where relative spans are anchored: the span of the declaration being read or written.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Base {
    pub file: u32,
    pub start: u32,
    pub end: u32,
}

impl Base {
    pub fn of(span: Span) -> Base {
        Base { file: span.file, start: span.start, end: span.end }
    }
}

pub(crate) struct W<'b> {
    pub out: &'b mut Vec<u8>,
    base: Base,
    anchor: Option<Anchor<'b>>,
    /// Where the spans go when they are not written between the rest.
    apart: Option<Vec<u8>>,
    /// The terms that may come again, unless each is to be written out where it stands.
    twice: Option<Twice>,
    /// See [`SHORT`].
    short: usize,
}

/// The terms that something else holds, too. Only those that come again get [`KEEP`] and a number, so that what is written says
/// nothing about who else held a term: a declaration that was read is written like the one it was read from.
#[derive(Default)]
struct Twice {
    /// Their places in `first`.
    seen: HashMap<*const Term, usize>,
    /// Where each was written first, and whether it came again.
    first: Vec<(usize, bool)>,
    /// Where the number of one that came again belongs, and its place in `first`.
    again: Vec<(usize, usize)>,
}

impl Twice {
    /// `out` with the numbers and with [`KEEP`].
    fn finish(self, mut out: Vec<u8>) -> Vec<u8> {
        if self.again.is_empty() {
            return out;
        }
        let mut next = 0_u32;
        let mut numbers = Vec::with_capacity(self.first.len());
        for (_, again) in &self.first {
            numbers.push(next);
            next += u32::from(*again);
        }
        for (at, n) in self.again {
            out[at..at + 4].copy_from_slice(&numbers[n].to_le_bytes());
        }
        let mut whole = Vec::with_capacity(out.len() + next as usize);
        let mut from = 0;
        for (at, _) in self.first.iter().filter(|(_, again)| *again) {
            whole.extend_from_slice(&out[from..*at]);
            whole.push(KEEP);
            from = *at;
        }
        whole.extend_from_slice(&out[from..]);
        whole
    }
}

impl<'b> W<'b> {
    pub fn new(out: &'b mut Vec<u8>, base: Base, anchor: Option<Anchor<'b>>) -> W<'b> {
        W { out, base, anchor, apart: None, twice: None, short: SHORT }
    }

    fn u8(&mut self, x: u8) {
        self.out.push(x);
    }

    pub fn u32(&mut self, x: u32) {
        self.out.extend_from_slice(&x.to_le_bytes());
    }

    fn len(&mut self, n: usize) {
        // Lengths beyond u32 cannot occur in practice; saturating keeps this total and the
        // reader then fails, which is a cache miss.
        self.u32(u32::try_from(n).unwrap_or(u32::MAX));
    }

    pub fn str(&mut self, s: &str) {
        self.len(s.len());
        self.out.extend_from_slice(s.as_bytes());
    }

    fn mult(&mut self, m: Mult) {
        self.u8(match m {
            Mult::Ghost => 0,
            Mult::Many => 1,
            Mult::Linear => 2,
            Mult::Ref => 3,
        });
    }

    fn run(&mut self, r: Run) {
        self.u8(match r {
            Run::Here => 0,
            Run::WithNext => 1,
            Run::Spawn => 2,
        });
    }

    fn sort(&mut self, s: Sort) {
        match s {
            Sort::Type(level) => {
                self.u8(0);
                self.u32(level);
            }
            Sort::Own => self.u8(1),
        }
    }

    fn kind(&mut self, k: FnKind) {
        self.u8(match k {
            FnKind::Total => 0,
            FnKind::Proc => 1,
        });
    }

    fn span(&mut self, s: Span) {
        match self.apart.take() {
            Some(mut spans) => {
                std::mem::swap(self.out, &mut spans);
                self.write_span(s);
                std::mem::swap(self.out, &mut spans);
                self.apart = Some(spans);
            }
            None => self.write_span(s),
        }
    }

    fn write_span(&mut self, s: Span) {
        let b = self.base;
        if s == Span::NONE {
            self.u8(0);
        } else if s.file == b.file && b.start <= s.start && s.start <= s.end && s.end <= b.end {
            self.u8(1);
            self.u32(s.start - b.start);
            self.u32(s.end - s.start);
        } else if let Some((name, a)) = self.anchor.and_then(|f| f(s)) {
            self.u8(3);
            self.str(&name);
            self.u32(s.start.wrapping_sub(a.start));
            self.u32(s.end.wrapping_sub(s.start));
        } else {
            self.u8(2);
            self.u32(s.file);
            self.u32(s.start);
            self.u32(s.end);
        }
    }

    fn opt_name(&mut self, n: &Option<Name>) {
        match n {
            Some(n) => {
                self.u8(1);
                self.str(n);
            }
            None => self.u8(0),
        }
    }

    fn opt_term(&mut self, t: &Option<TermRef>) {
        match t {
            Some(t) => {
                self.u8(1);
                self.term(t);
            }
            None => self.u8(0),
        }
    }

    fn params(&mut self, ps: &[Param]) {
        self.len(ps.len());
        for p in ps {
            self.mult(p.mult);
            self.str(&p.name);
            self.term(&p.ty);
            self.span(p.span);
        }
    }

    fn lends(&mut self, lends: &Lends) {
        self.u8(u8::from(lends.is_some()));
        if let Some(of) = lends {
            self.len(of.len());
            of.iter().for_each(|i| self.u32(*i));
        }
    }

    /// The mark `tag`, and a parameter of a function.
    fn nth(&mut self, tag: u8, n: Nth) {
        self.u8(tag);
        self.u8(u8::from(n.on));
        self.u32(n.n);
    }

    fn function(&mut self, f: &FnDecl) {
        self.kind(f.kind);
        self.str(&f.name);
        self.params(&f.params);
        self.term(&f.ret);
        self.lends(&f.lends);
        self.opt_term(&f.decreases);
        self.u8(match f.ends {
            Ends::Unsaid => 0,
            Ends::Always => 1,
            Ends::Forever => 2,
        });
        self.len(f.assumes.len());
        for a in &f.assumes {
            self.u32(a.param);
            self.u8(a.what as u8);
            self.span(a.at);
        }
        self.len(f.limits.len());
        for l in &f.limits {
            self.u32(l.param);
            match l.not {
                Not::Borrow => self.u8(0),
                Not::Lend(n) => self.nth(1, n),
                Not::Keep(n) => self.nth(2, n),
            }
            match l.with {
                None => self.u8(0),
                Some(With::Type(t)) => {
                    self.u8(1);
                    self.u32(t);
                }
                Some(With::Keeps(k, n)) => {
                    self.nth(2, n);
                    self.u32(k);
                }
            }
            self.span(l.at);
        }
        self.term(&f.body);
        self.u8(u8::from(f.export));
        self.u8(u8::from(f.compile));
        self.u8(u8::from(f.constant));
        self.u8(u8::from(f.member.is_some()));
        if let Some(m) = &f.member {
            self.u8(u8::from(m.of.is_some()));
            if let Some(of) = &m.of {
                self.str(of);
            }
            self.str(&m.member);
        }
        self.span(f.span);
    }

    pub fn decl(&mut self, d: &Decl) {
        match d {
            Decl::Data(d) => {
                self.u8(0);
                self.str(&d.name);
                self.params(&d.params);
                self.sort(d.sort);
                self.len(d.ctors.len());
                for c in &d.ctors {
                    self.str(&c.name);
                    self.params(&c.fields);
                    self.span(c.span);
                }
                self.len(d.ends.len());
                for b in &d.ends {
                    self.len(b.ctor as usize);
                    self.len(b.field as usize);
                    self.out.extend_from_slice(&b.from.to_le_bytes());
                    self.out.extend_from_slice(&b.to.to_le_bytes());
                }
                self.span(d.span);
            }
            Decl::Fn(f) => {
                self.u8(1);
                self.function(f);
            }
            Decl::Rec(r) => {
                self.u8(5);
                self.function(&r.first);
                self.len(r.rest.len());
                r.rest.iter().for_each(|f| self.function(f));
                self.span(r.span);
            }
            Decl::Axiom(a) => {
                self.u8(2);
                self.str(&a.name);
                self.term(&a.ty);
                self.span(a.span);
            }
            Decl::Extern(e) => {
                self.u8(3);
                self.kind(e.kind);
                self.str(&e.name);
                self.params(&e.params);
                self.term(&e.ret);
                self.lends(&e.lends);
                match &e.link {
                    Link::Builtin => self.u8(0),
                    Link::Import { module, name } => {
                        self.u8(1);
                        self.str(module);
                        self.str(name);
                    }
                    Link::C(f) => {
                        self.u8(2);
                        self.str(&f.to_text());
                    }
                }
                self.span(e.span);
            }
            Decl::TypeConst(c) => {
                self.u8(4);
                self.str(&c.name);
                self.params(&c.params);
                self.sort(c.sort);
                self.span(c.span);
            }
        }
    }

    /// Writes `t`. One that a declaration has in several places is written once, and named by its number in the others: the type of
    /// `P.p(x, x)` has that of `x` twice, and written as a tree it would double with each such call.
    pub fn term(&mut self, t: &TermRef) {
        let long = self.out.len() > self.short;
        if let (true, Some(twice), Term::App { .. }, 2..) = (long, &mut self.twice, &**t, Rc::strong_count(t)) {
            match twice.seen.entry(Rc::as_ptr(t)) {
                Entry::Occupied(n) => {
                    let n = *n.get();
                    twice.first[n].1 = true;
                    self.out.push(AGAIN);
                    twice.again.push((self.out.len(), n));
                    return self.u32(0);
                }
                Entry::Vacant(e) => {
                    e.insert(twice.first.len());
                    twice.first.push((self.out.len(), false));
                }
            }
        }
        self.term_here(t);
    }

    fn term_here(&mut self, t: &Term) {
        match t {
            Term::Var { idx, span } => {
                self.u8(0);
                self.u32(*idx);
                self.span(*span);
            }
            Term::Global { name, span } => {
                self.u8(1);
                self.str(name);
                self.span(*span);
            }
            Term::Type { level, span } => {
                self.u8(2);
                self.u32(*level);
                self.span(*span);
            }
            Term::Pi { mult, name, dom, cod: body, span } | Term::Lam { mult, name, dom, body, span } => {
                self.u8(if matches!(t, Term::Pi { .. }) { 3 } else { 4 });
                self.mult(*mult);
                self.str(name);
                self.term(dom);
                self.term(body);
                self.span(*span);
            }
            Term::App { fun, arg, span } => {
                self.u8(5);
                self.term(fun);
                self.term(arg);
                self.span(*span);
            }
            Term::Let { mult, name, ty, val, body, span, run } => {
                self.u8(6);
                self.mult(*mult);
                self.run(*run);
                self.str(name);
                self.opt_term(ty);
                self.term(val);
                self.term(body);
                self.span(*span);
            }
            Term::Int { value, span } => {
                self.u8(7);
                self.out.extend_from_slice(&value.to_le_bytes());
                self.span(*span);
            }
            Term::Eq { ty, lhs, rhs, span } => {
                self.u8(8);
                for x in [ty, lhs, rhs] {
                    self.term(x);
                }
                self.span(*span);
            }
            Term::Refl { ty, val, span } => {
                self.u8(9);
                self.term(ty);
                self.term(val);
                self.span(*span);
            }
            Term::EqElim { ty, lhs, rhs, motive, proof, base, span } => {
                self.u8(10);
                for x in [ty, lhs, rhs, motive, proof, base] {
                    self.term(x);
                }
                self.span(*span);
            }
            Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } => {
                self.u8(11);
                self.term(scrut);
                self.opt_term(scrut_ty);
                self.opt_name(eq_name);
                match motive {
                    Some(m) => {
                        self.u8(1);
                        self.str(&m.name);
                        self.term(&m.body);
                    }
                    None => self.u8(0),
                }
                self.len(arms.len());
                for a in arms {
                    self.str(&a.ctor);
                    self.len(a.binders.len());
                    for b in &a.binders {
                        self.str(b);
                    }
                    self.len(a.mults.len());
                    for m in &a.mults {
                        self.mult(*m);
                    }
                    self.term(&a.body);
                    self.span(a.span);
                }
                self.u8(u8::from(*borrow));
                self.span(*span);
            }
            Term::Hole { span } => {
                self.u8(12);
                self.span(*span);
            }
            Term::Own { span } => {
                self.u8(13);
                self.span(*span);
            }
            Term::Str { bytes, span } => {
                self.u8(14);
                self.len(bytes.len());
                self.out.extend_from_slice(bytes);
                self.span(*span);
            }
            Term::Auto { span } => {
                self.u8(15);
                self.span(*span);
            }
            Term::Loop { vars, ret, ends, body, span } => {
                self.u8(16);
                self.len(vars.len());
                for v in vars {
                    self.mult(v.mult);
                    self.str(&v.name);
                    self.term(&v.ty);
                    self.term(&v.init);
                    self.span(v.span);
                }
                self.term(ret);
                self.u8(match ends {
                    Rounds::Unsaid => 0,
                    Rounds::By(_) => 1,
                    Rounds::Forever => 2,
                    Rounds::Apart => 3,
                });
                ends.measure().into_iter().for_each(|m| self.term(m));
                self.term(body);
                self.span(*span);
            }
            Term::Continue { args, span } => {
                self.u8(17);
                self.len(args.len());
                for a in args {
                    self.term(a);
                }
                self.span(*span);
            }
            Term::Break { value, span } => {
                self.u8(18);
                self.term(value);
                self.span(*span);
            }
            Term::Float { bits, span } => {
                self.u8(19);
                self.out.extend_from_slice(&bits.to_le_bytes());
                self.span(*span);
            }
            Term::LeftOut { span } => {
                self.u8(21);
                self.span(*span);
            }
            Term::ByType { form, args, span } => {
                self.u8(match form {
                    Form::At => 22,
                    Form::Show { floats: false } => 23,
                    Form::Take { floats: false } => 24,
                    Form::Show { floats: true } => 25,
                    Form::Take { floats: true } => 26,
                    Form::Equal => 27,
                    Form::Arith { op: Arith::Add, prove } => 28 + u8::from(*prove),
                    Form::Arith { op: Arith::Sub, prove } => 30 + u8::from(*prove),
                    Form::Arith { op: Arith::Mul, prove } => 32 + u8::from(*prove),
                });
                args.iter().for_each(|a| self.term(a));
                self.span(*span);
            }
            Term::Field { scrut, field, span } => {
                self.u8(20);
                self.term(scrut);
                self.str(field);
                self.span(*span);
            }
        }
    }
}

/// Serialises `d` with spans relative to its own span.
pub(crate) fn encode_decl(d: &Decl, anchor: Option<Anchor>) -> Vec<u8> {
    encode_from(d, anchor, SHORT)
}

/// The same for another thread, which reads a declaration that holds each term as often as `d` does, from the first byte on: so what is
/// written of it later has the same bytes.
pub(crate) fn encode_shared(d: &Decl) -> Vec<u8> {
    encode_from(d, None, 0)
}

fn encode_from(d: &Decl, anchor: Option<Anchor>, short: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let mut w = W { short, ..W::new(&mut out, Base::of(d.span()), anchor) };
    // The terms are alive while they are written, so an address stands for one of them.
    w.twice = Some(Twice::default());
    w.decl(d);
    let twice = w.twice.take().unwrap_or_default();
    twice.finish(out)
}

/// Serialises `d` without its spans, and its spans, relative to its own.
pub(crate) fn encode_apart(d: &Decl) -> (Vec<u8>, Vec<u8>) {
    let mut out = Vec::new();
    let mut w = W::new(&mut out, Base::of(d.span()), None);
    w.apart = Some(Vec::new());
    w.decl(d);
    let spans = w.apart.take().unwrap_or_default();
    (out, spans)
}

/// Why input was refused. Either way it is a cache miss; `TooDeep` lets a caller retry
/// with a higher limit on a bigger stack.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Bad {
    Malformed,
    TooDeep,
}

type R<T> = Result<T, Bad>;

pub(crate) struct Reader<'a> {
    b: &'a [u8],
    pos: usize,
    base: Base,
    resolve: Option<Resolver<'a>>,
    depth: usize,
    max_depth: usize,
    /// The deepest that a term was since this was set.
    deepest: usize,
    /// The terms with a number, and how deep each is itself.
    kept: Vec<(TermRef, usize)>,
}

impl<'a> Reader<'a> {
    pub fn new(b: &'a [u8], base: Base, resolve: Option<Resolver<'a>>, max_depth: usize) -> Reader<'a> {
        Reader { b, pos: 0, base, resolve, depth: 0, max_depth: max_depth.min(MAX_DEPTH), deepest: 0, kept: Vec::new() }
    }

    fn left(&self) -> usize {
        self.b.len() - self.pos
    }

    fn bytes(&mut self, n: usize) -> R<&'a [u8]> {
        if n > self.left() {
            return Err(Bad::Malformed);
        }
        let s = &self.b[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }

    fn u8(&mut self) -> R<u8> {
        Ok(self.bytes(1)?[0])
    }

    fn u32(&mut self) -> R<u32> {
        let s = self.bytes(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    fn i64(&mut self) -> R<i64> {
        let s = self.bytes(8)?;
        let mut a = [0u8; 8];
        a.copy_from_slice(s);
        Ok(i64::from_le_bytes(a))
    }

    /// A count of items that each take at least one byte: bounded by the bytes left.
    fn count(&mut self) -> R<usize> {
        let n = self.u32()? as usize;
        if n > self.left() {
            return Err(Bad::Malformed);
        }
        Ok(n)
    }

    fn name(&mut self) -> R<Name> {
        let n = self.u32()? as usize;
        let s = self.bytes(n)?;
        std::str::from_utf8(s).map(Name::from).map_err(|_| Bad::Malformed)
    }

    fn flag(&mut self) -> R<bool> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(Bad::Malformed),
        }
    }

    fn mult(&mut self) -> R<Mult> {
        match self.u8()? {
            0 => Ok(Mult::Ghost),
            1 => Ok(Mult::Many),
            2 => Ok(Mult::Linear),
            3 => Ok(Mult::Ref),
            _ => Err(Bad::Malformed),
        }
    }

    fn run(&mut self) -> R<Run> {
        match self.u8()? {
            0 => Ok(Run::Here),
            1 => Ok(Run::WithNext),
            2 => Ok(Run::Spawn),
            _ => Err(Bad::Malformed),
        }
    }

    fn sort(&mut self) -> R<Sort> {
        match self.u8()? {
            0 => Ok(Sort::Type(self.u32()?)),
            1 => Ok(Sort::Own),
            _ => Err(Bad::Malformed),
        }
    }

    fn kind(&mut self) -> R<FnKind> {
        match self.u8()? {
            0 => Ok(FnKind::Total),
            1 => Ok(FnKind::Proc),
            _ => Err(Bad::Malformed),
        }
    }

    /// A byte string: its length is checked against the bytes left before copying.
    fn byte_str(&mut self) -> R<Rc<[u8]>> {
        let n = self.u32()? as usize;
        Ok(Rc::from(self.bytes(n)?))
    }

    fn span(&mut self) -> R<Span> {
        match self.u8()? {
            0 => Ok(Span::NONE),
            1 => {
                let rel = self.u32()?;
                let len = self.u32()?;
                let start = self.base.start.checked_add(rel).ok_or(Bad::Malformed)?;
                let end = start.checked_add(len).ok_or(Bad::Malformed)?;
                Ok(Span { file: self.base.file, start, end })
            }
            2 => {
                let file = self.u32()?;
                let start = self.u32()?;
                let end = self.u32()?;
                Ok(Span { file, start, end })
            }
            3 => {
                let name = self.name()?;
                let rel = self.u32()?;
                let len = self.u32()?;
                let a = self.resolve.and_then(|f| f(&name)).ok_or(Bad::Malformed)?;
                let start = a.start.checked_add(rel).ok_or(Bad::Malformed)?;
                let end = start.checked_add(len).ok_or(Bad::Malformed)?;
                Ok(Span { file: a.file, start, end })
            }
            _ => Err(Bad::Malformed),
        }
    }

    fn params(&mut self) -> R<Vec<Param>> {
        let n = self.count()?;
        let mut v = Vec::new();
        for _ in 0..n {
            let mult = self.mult()?;
            let name = self.name()?;
            let ty = self.term()?;
            let span = self.span()?;
            v.push(Param { mult, name, ty, span });
        }
        Ok(v)
    }

    fn opt_term(&mut self) -> R<Option<TermRef>> {
        Ok(if self.flag()? { Some(self.term()?) } else { None })
    }

    /// Reads one declaration and requires that it is the whole input.
    pub fn whole_decl(mut self) -> R<Decl> {
        let d = self.decl()?;
        if self.left() != 0 {
            return Err(Bad::Malformed);
        }
        Ok(d)
    }

    fn lends(&mut self, params: usize) -> R<Lends> {
        if !self.flag()? {
            return Ok(None);
        }
        let n = self.count()?;
        let mut of = Vec::new();
        for _ in 0..n {
            let i = self.u32()?;
            if i as usize >= params || of.last().is_some_and(|l| *l >= i) {
                return Err(Bad::Malformed);
            }
            of.push(i);
        }
        Ok(Some(of))
    }

    fn nth(&mut self) -> R<Nth> {
        Ok(Nth { on: self.flag()?, n: self.u32()? })
    }

    fn function(&mut self) -> R<FnDecl> {
        let kind = self.kind()?;
        let name = self.name()?;
        let params = self.params()?;
        let ret = self.term()?;
        let lends = self.lends(params.len())?;
        let decreases = self.opt_term()?;
        let ends = match self.u8()? {
            0 => Ends::Unsaid,
            1 => Ends::Always,
            2 => Ends::Forever,
            _ => return Err(Bad::Malformed),
        };
        let mut assumes: Vec<Assumed> = Vec::new();
        for _ in 0..self.count()? {
            let param = self.u32()?;
            if param as usize >= params.len() || assumes.last().is_some_and(|a| a.param >= param) {
                return Err(Bad::Malformed);
            }
            let what = if self.flag()? { NoFunction::Inside } else { NoFunction::Itself };
            assumes.push(Assumed { param, what, at: self.span()? });
        }
        let mut limits: Vec<Limit> = Vec::new();
        for _ in 0..self.count()? {
            let param = self.u32()?;
            let not = match self.u8()? {
                0 => Not::Borrow,
                1 => Not::Lend(self.nth()?),
                2 => Not::Keep(self.nth()?),
                _ => return Err(Bad::Malformed),
            };
            let (with, of) = match self.u8()? {
                0 => (None, 0),
                1 => {
                    let t = self.u32()?;
                    (Some(With::Type(t)), t)
                }
                2 => {
                    let (n, k) = (self.nth()?, self.u32()?);
                    (Some(With::Keeps(k, n)), k)
                }
                _ => return Err(Bad::Malformed),
            };
            // The number of the parameters is that of the result.
            let known = param as usize <= params.len() && (with.is_none() || (of as usize) < params.len());
            if !known || limits.last().is_some_and(|l| (l.param, l.not, l.with) >= (param, not, with)) {
                return Err(Bad::Malformed);
            }
            limits.push(Limit { param, not, with, at: self.span()? });
        }
        let body = self.term()?;
        let export = self.flag()?;
        let compile = self.flag()?;
        let constant = self.flag()?;
        let member = if self.flag()? {
            let of = if self.flag()? { Some(self.name()?) } else { None };
            Some(MemberOf { of, member: self.name()? })
        } else {
            None
        };
        let span = self.span()?;
        Ok(FnDecl { kind, name, params, ret, lends, body, export, compile, constant, member, decreases, ends, assumes, limits, span })
    }

    fn decl(&mut self) -> R<Decl> {
        Ok(match self.u8()? {
            0 => {
                let name = self.name()?;
                let params = self.params()?;
                let sort = self.sort()?;
                let n = self.count()?;
                let mut ctors = Vec::new();
                for _ in 0..n {
                    let name = self.name()?;
                    let fields = self.params()?;
                    let span = self.span()?;
                    ctors.push(CtorDecl { name, fields, span });
                }
                let mut ends = Vec::new();
                for _ in 0..self.count()? {
                    let (ctor, field) = (self.u32()?, self.u32()?);
                    ends.push(Between { ctor, field, from: self.i64()?, to: self.i64()? });
                }
                let span = self.span()?;
                Decl::Data(DataDecl { name, params, sort, ctors, ends, span })
            }
            1 => Decl::Fn(self.function()?),
            2 => {
                let name = self.name()?;
                let ty = self.term()?;
                let span = self.span()?;
                Decl::Axiom(AxiomDecl { name, ty, span })
            }
            3 => {
                let kind = self.kind()?;
                let name = self.name()?;
                let params = self.params()?;
                let ret = self.term()?;
                let lends = self.lends(params.len())?;
                let link = match self.u8()? {
                    0 => Link::Builtin,
                    1 => {
                        let module = self.name()?;
                        let name = self.name()?;
                        Link::Import { module, name }
                    }
                    2 => Link::C(Rc::new(Foreign::from_text(&self.name()?).ok_or(Bad::Malformed)?)),
                    _ => return Err(Bad::Malformed),
                };
                let span = self.span()?;
                Decl::Extern(ExternDecl { kind, name, params, ret, lends, link, span })
            }
            4 => {
                let name = self.name()?;
                let params = self.params()?;
                let sort = self.sort()?;
                let span = self.span()?;
                Decl::TypeConst(TypeConstDecl { name, params, sort, span })
            }
            5 => {
                let first = self.function()?;
                let n = self.count()?;
                let mut rest = Vec::new();
                for _ in 0..n {
                    rest.push(self.function()?);
                }
                let span = self.span()?;
                Decl::Rec(RecDecl { first, rest, span })
            }
            _ => return Err(Bad::Malformed),
        })
    }

    fn term(&mut self) -> R<TermRef> {
        if self.depth >= self.max_depth {
            return Err(Bad::TooDeep);
        }
        if self.b.get(self.pos) == Some(&AGAIN) {
            self.pos += 1;
            let n = self.u32()? as usize;
            let (t, height) = self.kept.get(n).cloned().ok_or(Bad::Malformed)?;
            self.deepest = self.deepest.max(self.depth + height);
            return if self.deepest > self.max_depth { Err(Bad::TooDeep) } else { Ok(t) };
        }
        let keep = self.b.get(self.pos) == Some(&KEEP);
        let number = self.kept.len();
        let before = self.deepest;
        if keep {
            self.pos += 1;
            // Its number comes before those of its parts. Until it is read nothing can name it.
            self.kept.push((Rc::new(Term::Hole { span: Span::NONE }), usize::MAX / 2));
            self.deepest = 0;
        }
        self.depth += 1;
        self.deepest = self.deepest.max(self.depth);
        let t = self.term_here();
        self.depth -= 1;
        let t = Rc::new(t?);
        if keep {
            self.kept[number] = (t.clone(), self.deepest - self.depth);
            self.deepest = self.deepest.max(before);
        }
        Ok(t)
    }

    fn term_here(&mut self) -> R<Term> {
        Ok(match self.u8()? {
            0 => {
                let idx = self.u32()?;
                Term::Var { idx, span: self.span()? }
            }
            1 => {
                let name = self.name()?;
                Term::Global { name, span: self.span()? }
            }
            2 => {
                let level = self.u32()?;
                Term::Type { level, span: self.span()? }
            }
            tag @ (3 | 4) => {
                let mult = self.mult()?;
                let name = self.name()?;
                let dom = self.term()?;
                let body = self.term()?;
                let span = self.span()?;
                if tag == 3 {
                    Term::Pi { mult, name, dom, cod: body, span }
                } else {
                    Term::Lam { mult, name, dom, body, span }
                }
            }
            5 => {
                let fun = self.term()?;
                let arg = self.term()?;
                Term::App { fun, arg, span: self.span()? }
            }
            6 => {
                let mult = self.mult()?;
                let run = self.run()?;
                let name = self.name()?;
                let ty = self.opt_term()?;
                let val = self.term()?;
                let body = self.term()?;
                Term::Let { mult, name, ty, val, body, span: self.span()?, run }
            }
            7 => {
                let value = self.i64()?;
                Term::Int { value, span: self.span()? }
            }
            8 => {
                let ty = self.term()?;
                let lhs = self.term()?;
                let rhs = self.term()?;
                Term::Eq { ty, lhs, rhs, span: self.span()? }
            }
            9 => {
                let ty = self.term()?;
                let val = self.term()?;
                Term::Refl { ty, val, span: self.span()? }
            }
            10 => {
                let ty = self.term()?;
                let lhs = self.term()?;
                let rhs = self.term()?;
                let motive = self.term()?;
                let proof = self.term()?;
                let base = self.term()?;
                Term::EqElim { ty, lhs, rhs, motive, proof, base, span: self.span()? }
            }
            11 => {
                let scrut = self.term()?;
                let scrut_ty = self.opt_term()?;
                let eq_name = if self.flag()? { Some(self.name()?) } else { None };
                let motive = if self.flag()? {
                    let name = self.name()?;
                    Some(Motive { name, body: self.term()? })
                } else {
                    None
                };
                let n = self.count()?;
                let mut arms = Vec::new();
                for _ in 0..n {
                    let ctor = self.name()?;
                    let k = self.count()?;
                    let mut binders = Vec::new();
                    for _ in 0..k {
                        binders.push(self.name()?);
                    }
                    let k = self.count()?;
                    let mut mults = Vec::new();
                    for _ in 0..k {
                        mults.push(self.mult()?);
                    }
                    let body = self.term()?;
                    let span = self.span()?;
                    arms.push(Arm { ctor, binders, mults, body, span });
                }
                let borrow = self.flag()?;
                Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span: self.span()? }
            }
            12 => Term::Hole { span: self.span()? },
            13 => Term::Own { span: self.span()? },
            14 => {
                let bytes = self.byte_str()?;
                Term::Str { bytes, span: self.span()? }
            }
            15 => Term::Auto { span: self.span()? },
            16 => {
                let n = self.count()?;
                let mut vars = Vec::new();
                for _ in 0..n {
                    let mult = self.mult()?;
                    let name = self.name()?;
                    let ty = self.term()?;
                    let init = self.term()?;
                    let span = self.span()?;
                    vars.push(LoopVar { mult, name, ty, init, span });
                }
                let ret = self.term()?;
                let ends = match self.u8()? {
                    0 => Rounds::Unsaid,
                    1 => Rounds::By(self.term()?),
                    2 => Rounds::Forever,
                    3 => Rounds::Apart,
                    _ => return Err(Bad::Malformed),
                };
                let body = self.term()?;
                Term::Loop { vars, ret, ends, body, span: self.span()? }
            }
            17 => {
                let n = self.count()?;
                let mut args = Vec::new();
                for _ in 0..n {
                    args.push(self.term()?);
                }
                Term::Continue { args, span: self.span()? }
            }
            18 => {
                let value = self.term()?;
                Term::Break { value, span: self.span()? }
            }
            19 => {
                let bits = self.i64()? as u64;
                Term::Float { bits, span: self.span()? }
            }
            20 => {
                let scrut = self.term()?;
                let field = self.name()?;
                Term::Field { scrut, field, span: self.span()? }
            }
            21 => Term::LeftOut { span: self.span()? },
            tag @ (22..=33) => {
                let floats = 25 <= tag;
                let prove = tag % 2 == 1;
                let form = match tag {
                    22 => Form::At,
                    23 | 25 => Form::Show { floats },
                    27 => Form::Equal,
                    28 | 29 => Form::Arith { op: Arith::Add, prove },
                    30 | 31 => Form::Arith { op: Arith::Sub, prove },
                    32 | 33 => Form::Arith { op: Arith::Mul, prove },
                    _ => Form::Take { floats },
                };
                Term::ByType { form, args: [self.term()?, self.term()?], span: self.span()? }
            }
            _ => return Err(Bad::Malformed),
        })
    }
}

/// Reads a declaration written by [`encode_decl`], placing its relative spans at `base`.
/// Terms nested deeper than `max_depth` (at most [`MAX_DEPTH`]) are refused.
pub(crate) fn decode_decl(bytes: &[u8], base: Span, resolve: Option<Resolver>, max_depth: usize) -> Result<Decl, Bad> {
    Reader::new(bytes, Base::of(base), resolve, max_depth).whole_decl()
}

/// The immediate subterms of `t`.
fn children(t: &Term) -> Vec<&TermRef> {
    match t {
        Term::Var { .. }
        | Term::Global { .. }
        | Term::Type { .. }
        | Term::Int { .. }
        | Term::Hole { .. }
        | Term::LeftOut { .. }
        | Term::Own { .. }
        | Term::Str { .. }
        | Term::Auto { .. }
        | Term::Float { .. } => vec![],
        Term::Loop { vars, ret, ends, body, .. } => {
            let mut v: Vec<&TermRef> = Vec::new();
            for x in vars {
                v.push(&x.ty);
                v.push(&x.init);
            }
            v.push(ret);
            v.extend(ends.measure());
            v.push(body);
            v
        }
        Term::Continue { args, .. } => args.iter().collect(),
        Term::Break { value, .. } => vec![value],
        Term::Field { scrut, .. } => vec![scrut],
        Term::ByType { args: [a, b], .. } => vec![a, b],
        Term::Pi { dom, cod: b, .. } | Term::Lam { dom, body: b, .. } => vec![dom, b],
        Term::App { fun, arg, .. } => vec![fun, arg],
        Term::Let { ty, val, body, .. } => ty.iter().chain([val, body]).collect(),
        Term::Eq { ty, lhs, rhs, .. } => vec![ty, lhs, rhs],
        Term::Refl { ty, val, .. } => vec![ty, val],
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => vec![ty, lhs, rhs, motive, proof, base],
        Term::Match { scrut, scrut_ty, motive, arms, .. } => {
            let mut v: Vec<&TermRef> = vec![scrut];
            v.extend(scrut_ty);
            v.extend(motive.as_ref().map(|m| &m.body));
            v.extend(arms.iter().map(|a| &a.body));
            v
        }
    }
}

fn params(ps: &[Param]) -> Vec<&TermRef> {
    ps.iter().map(|p| &p.ty).collect()
}

/// The terms of a declaration, as the kernel's `deps` walks them.
fn decl_terms(d: &Decl) -> Vec<&TermRef> {
    match d {
        Decl::Data(d) => {
            let mut v = params(&d.params);
            for c in &d.ctors {
                v.extend(params(&c.fields));
            }
            v
        }
        Decl::Fn(_) | Decl::Rec(_) => {
            let mut v = Vec::new();
            for f in d.fns() {
                v.extend(params(&f.params));
                v.push(&f.ret);
                v.extend(&f.decreases);
                v.push(&f.body);
            }
            v
        }
        Decl::Axiom(a) => vec![&a.ty],
        Decl::Extern(e) => {
            let mut v = params(&e.params);
            v.push(&e.ret);
            v
        }
        Decl::TypeConst(c) => params(&c.params),
    }
}

/// Calls `f` with the terms of `d` and all in them until it says that it has seen enough. A term that stands in several places comes once.
fn each<'d>(d: &'d Decl, f: &mut dyn FnMut(&'d Term) -> bool) {
    let mut seen = HashSet::new();
    let mut todo = decl_terms(d);
    let mut visited = 0;
    while let Some(t) = todo.pop() {
        visited += 1;
        let again = visited > SHORT && matches!(&**t, Term::App { .. }) && Rc::strong_count(t) > 1 && !seen.insert(Rc::as_ptr(t));
        if !again {
            if f(t) {
                return;
            }
            todo.extend(children(t));
        }
    }
}

/// Global names `d` mentions, sorted and deduplicated, excluding itself (all members of a
/// group), (for a data type) its own constructors and the forms that nothing declares: exactly `vow_kernel::deps`, computed without recursion and
/// without a kernel thread.
pub(crate) fn deps(d: &Decl) -> Vec<Name> {
    let mut set = std::collections::BTreeSet::new();
    each(d, &mut |t| {
        if let Term::Global { name, .. } = t {
            set.insert(name.clone());
        }
        false
    });
    for n in d.names().map(|n| &**n).chain(vow_core::builtins::FORMS.iter().copied()) {
        set.remove(n);
    }
    if let Decl::Data(dd) = d {
        for c in &dd.ctors {
            set.remove(format!("{}.{}", dd.name, c.name).as_str());
        }
    }
    set.into_iter().collect()
}

/// Globals whose meaning checking `d` depends on although `d` does not name them: `Str`,
/// the type the kernel gives every string literal, `f64`, that of a float literal, and for a function
/// of an instance the type it is about and the member of the interface, whose type it must have.
/// Sorted.
pub(crate) fn implicit_deps(d: &Decl) -> Vec<Name> {
    let (mut string, mut float) = (false, false);
    each(d, &mut |t| {
        string |= matches!(t, Term::Str { .. });
        float |= matches!(t, Term::Float { .. });
        string && float
    });
    let mut out = Vec::new();
    if string {
        out.push(Name::from(vow_core::builtins::STR));
    }
    if float {
        out.push(Name::from(vow_core::builtins::F64));
    }
    for f in d.fns() {
        if let Some(MemberOf { of: Some(of), member }) = &f.member {
            out.extend([of.clone(), member.clone()]);
        }
    }
    out.sort();
    out.dedup();
    out
}

/// Whether `d` has a `?` that passes a failure on, as the parser writes it.
pub(crate) fn passes_on(d: &Decl) -> bool {
    let mut found = false;
    each(d, &mut |t| {
        found = matches!(t, Term::Match { arms, .. } if arms.iter().any(|a| &*a.ctor == vow_core::passing::SUCCESS));
        found
    });
    found
}

/// The deepest nesting of any term in `d`, computed without recursion.
pub(crate) fn decl_nesting(d: &Decl) -> usize {
    let mut todo: Vec<(&TermRef, usize)> = decl_terms(d).into_iter().map(|t| (t, 1)).collect();
    let mut deepest = 0;
    while let Some((t, n)) = todo.pop() {
        deepest = deepest.max(n);
        todo.extend(children(t).into_iter().map(|c| (c, n + 1)));
    }
    deepest
}
