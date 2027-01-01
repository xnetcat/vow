//! Serialisation round trips, by hand, at random and on real elaborated declarations,
//! plus deep terms.

mod common;
use common::*;

use std::rc::Rc;

use vow_cache::{testing, CachedEnv};
use vow_core::{
    Arm, AxiomDecl, Between, CtorDecl, DataDecl, Decl, Does, Ends, ExternDecl, FnDecl, FnKind, Link, LoopVar, Motive, Mult, Name, Not,
    Param, RecDecl, Rounds, Run, Sort, Span, Term, TermRef, TypeConstDecl, With,
};

fn mk(t: Term) -> TermRef {
    Rc::new(t)
}

/// `decode(encode(d))` at `d`'s own span gives `d` back exactly, and the encoding is
/// stable.
fn round_trip(d: &Decl) {
    let bytes = testing::encode_decl(d);
    let back = testing::decode_decl(&bytes, d.span()).expect("decodes");
    assert_eq!(format!("{d:?}"), format!("{back:?}"));
    assert_eq!(bytes, testing::encode_decl(&back));
}

/// A function of C, whose text in the cache has names, numbers and structs in it.
fn foreign() -> Link {
    use vow_core::foreign::{CArg, CStruct, CType, Foreign};
    let int = CType::Int { bytes: 4, signed: true };
    let pair = CStruct { name: "a.Pair".into(), fields: vec![("x".into(), int.clone()), ("日".into(), CType::Double)] };
    let args = vec![
        CArg::Value(CType::Handle { name: "z".into(), maybe: true }),
        CArg::In(CType::Struct(Rc::new(pair))),
        CArg::Is(-3),
        CArg::Rest,
    ];
    Link::C(Rc::new(Foreign { library: "sqlite3".into(), symbol: "-[A b:]".into(), args, ret: Some(int) }))
}

const BASE: Span = Span { file: 2, start: 100, end: 900 };

fn sp(start: u32) -> Span {
    Span::new(2, start, start + 3)
}

fn every_term_shape() -> TermRef {
    let v = |i| mk(Term::Var { idx: i, span: sp(101) });
    let g = |n: &str| mk(Term::Global { name: n.into(), span: sp(102) });
    let ty = mk(Term::Type { level: u32::MAX, span: Span::NONE });
    let int = mk(Term::Int { value: i64::MIN, span: Span::new(5, 1, 2) });
    let arms = vec![
        Arm { ctor: "zero".into(), binders: vec![], mults: vec![], body: v(0), span: sp(110) },
        Arm {
            ctor: "succ".into(),
            binders: vec!["k".into(), "λ".into()],
            mults: vec![Mult::Linear, Mult::Ref],
            body: mk(Term::Hole { span: sp(111) }),
            span: sp(112),
        },
        Arm { ctor: "cons".into(), binders: vec!["a".into(), "b".into()], mults: vec![Mult::Ghost, Mult::Many], body: v(0), span: sp(113) },
    ];
    let matches = [
        mk(Term::Match { scrut: v(1), scrut_ty: None, eq_name: None, motive: None, arms: arms.clone(), borrow: false, span: sp(120) }),
        mk(Term::Match {
            scrut: v(1),
            scrut_ty: Some(g("Nat")),
            eq_name: Some("h".into()),
            motive: Some(Motive { name: "z".into(), body: ty.clone() }),
            arms: vec![],
            borrow: false,
            span: sp(121),
        }),
    ];
    let lets = [
        mk(Term::Let {
            mult: Mult::Ghost,
            name: "x".into(),
            ty: None,
            val: int.clone(),
            body: v(0),
            span: sp(130),
            run: Default::default(),
        }),
        mk(Term::Let {
            mult: Mult::Many,
            name: "".into(),
            ty: Some(ty.clone()),
            val: int.clone(),
            body: v(0),
            span: sp(131),
            run: Default::default(),
        }),
    ];
    let eq = mk(Term::Eq { ty: ty.clone(), lhs: v(2), rhs: v(3), span: sp(140) });
    let refl = mk(Term::Refl { ty: ty.clone(), val: v(2), span: sp(141) });
    let elim =
        mk(Term::EqElim { ty: ty.clone(), lhs: v(0), rhs: v(1), motive: g("P"), proof: refl.clone(), base: eq.clone(), span: sp(142) });
    let own = mk(Term::Own { span: sp(160) });
    let strs = [
        mk(Term::Str { bytes: Rc::from(&b""[..]), span: sp(161) }),
        mk(Term::Str { bytes: Rc::from(&b"a\0\xff\n\"\xc3\xa9"[..]), span: sp(162) }),
    ];
    let floats = [0, 1 << 63, 1.5f64.to_bits(), 0x7ff8_0000_0000_0000, u64::MAX].map(|bits| mk(Term::Float { bits, span: sp(167) }));
    let auto = mk(Term::Auto { span: sp(163) });
    let brk = mk(Term::Break { value: v(1), span: sp(164) });
    let cont0 = mk(Term::Continue { args: vec![], span: sp(165) });
    let cont = mk(Term::Continue { args: vec![v(0), int.clone(), brk.clone()], span: sp(166) });
    let lv = |m, n: &str, at| LoopVar { mult: m, name: n.into(), ty: ty.clone(), init: v(4), span: sp(at) };
    let loops = [
        mk(Term::Loop { vars: vec![], ret: ty.clone(), ends: Rounds::Unsaid, body: cont0, span: sp(170) }),
        mk(Term::Loop {
            vars: vec![lv(Mult::Many, "i", 171), lv(Mult::Linear, "acc", 172), lv(Mult::Ghost, "", 173)],
            ret: own.clone(),
            ends: Rounds::By(v(2)),
            body: cont,
            span: sp(174),
        }),
        mk(Term::Loop { vars: vec![], ret: ty.clone(), ends: Rounds::Forever, body: v(3), span: sp(175) }),
    ];
    let parts = [
        matches[0].clone(),
        matches[1].clone(),
        lets[0].clone(),
        lets[1].clone(),
        elim,
        int,
        ty.clone(),
        own,
        strs[0].clone(),
        strs[1].clone(),
        auto,
        brk,
        loops[0].clone(),
        loops[1].clone(),
        loops[2].clone(),
    ];
    let body = parts.into_iter().chain(floats).fold(g("f"), |f, a| mk(Term::App { fun: f, arg: a, span: Span::new(2, 99, 950) }));
    let lam = mk(Term::Lam { mult: Mult::Ghost, name: "a".into(), dom: ty.clone(), body, span: sp(150) });
    mk(Term::Pi { mult: Mult::Many, name: "b".into(), dom: ty, cod: lam, span: sp(151) })
}

fn param(name: &str, ty: TermRef, mult: Mult, at: u32) -> Param {
    Param { mult, name: name.into(), ty, span: sp(at) }
}

#[test]
fn every_decl_and_term_shape_by_hand() {
    let t = every_term_shape();
    let ps = vec![
        param("A", t.clone(), Mult::Ghost, 200),
        param("", t.clone(), Mult::Many, 201),
        param("l", t.clone(), Mult::Linear, 202),
        param("r", t.clone(), Mult::Ref, 203),
    ];
    let f = |kind, name: &str, export, decreases: Option<TermRef>| {
        Decl::Fn(FnDecl {
            assumes: Vec::new(),
            limits: Vec::new(),
            kind,
            name: name.into(),
            params: ps.clone(),
            ret: t.clone(),
            body: t.clone(),
            export,
            compile: name == "compile",
            constant: name == "constant",
            member: None,
            decreases,
            ends: if export { Ends::Always } else { Ends::Forever },
            span: BASE,
            lends: None,
        })
    };
    let lending = |name: &str, of: Vec<u32>| match f(FnKind::Total, name, false, None) {
        Decl::Fn(d) => Decl::Fn(FnDecl { lends: Some(of), ..d }),
        d => d,
    };
    let ext = |kind, name: &str, link| {
        Decl::Extern(ExternDecl { kind, name: name.into(), params: ps.clone(), ret: t.clone(), link, span: BASE, lends: None })
    };
    let decls = [
        Decl::Data(DataDecl {
            name: "D".into(),
            params: ps.clone(),
            sort: Sort::Type(3),
            ctors: vec![
                CtorDecl { name: "c".into(), fields: ps.clone(), span: sp(300) },
                CtorDecl { name: "e".into(), fields: vec![], span: Span::NONE },
            ],
            ends: vec![Between { ctor: 0, field: 1, from: -1, to: i64::MAX }, Between { ctor: 1, field: 0, from: 0, to: 255 }],
            span: BASE,
        }),
        Decl::Data(DataDecl { name: "Empty".into(), params: vec![], sort: Sort::Type(0), ctors: vec![], ends: Vec::new(), span: BASE }),
        Decl::Data(DataDecl { name: "Lin".into(), params: vec![], sort: Sort::Own, ctors: vec![], ends: Vec::new(), span: BASE }),
        Decl::Data(DataDecl {
            name: "Top".into(),
            params: vec![],
            sort: Sort::Type(u32::MAX),
            ctors: vec![],
            ends: Vec::new(),
            span: BASE,
        }),
        f(FnKind::Total, "f", false, None),
        lending("l", vec![3]),
        f(FnKind::Total, "g", true, Some(t.clone())),
        f(FnKind::Total, "h", false, Some(mk(Term::Var { idx: 0, span: sp(400) }))),
        f(FnKind::Total, "constant", false, None),
        f(FnKind::Total, "compile", false, None),
        f(FnKind::Proc, "p", true, None),
        Decl::Fn(FnDecl {
            assumes: Vec::new(),
            limits: Vec::new(),
            kind: FnKind::Proc,
            name: "q".into(),
            params: vec![],
            ret: t.clone(),
            body: t.clone(),
            export: false,
            compile: false,
            constant: false,
            member: None,
            decreases: None,
            ends: vow_core::Ends::Unsaid,
            span: BASE,
            lends: None,
        }),
        ext(FnKind::Total, "b", Link::Builtin),
        ext(FnKind::Proc, "bp", Link::Builtin),
        ext(FnKind::Proc, "e", Link::Import { module: "env".into(), name: "log".into() }),
        ext(FnKind::Proc, "e2", Link::Import { module: "".into(), name: "日本 \" x".into() }),
        ext(FnKind::Proc, "c", foreign()),
        Decl::TypeConst(TypeConstDecl { name: "Array".into(), params: ps.clone(), sort: Sort::Own, span: BASE }),
        Decl::TypeConst(TypeConstDecl { name: "K".into(), params: vec![], sort: Sort::Type(2), span: Span::NONE }),
        Decl::Axiom(AxiomDecl { name: "ax".into(), ty: t, span: BASE }),
        Decl::Axiom(AxiomDecl { name: "none".into(), ty: mk(Term::Hole { span: Span::NONE }), span: Span::NONE }),
    ];
    for d in &decls {
        round_trip(d);
    }
}

#[test]
fn relative_spans_follow_the_base_and_others_stay() {
    let inside = mk(Term::Var { idx: 0, span: Span::new(2, 150, 160) });
    let outside = mk(Term::Var { idx: 1, span: Span::new(2, 50, 60) });
    let other_file = mk(Term::Var { idx: 2, span: Span::new(4, 150, 160) });
    let body = mk(Term::App { fun: mk(Term::App { fun: inside, arg: outside, span: Span::NONE }), arg: other_file, span: BASE });
    let d = Decl::Axiom(AxiomDecl { name: "a".into(), ty: body, span: BASE });
    let bytes = testing::encode_decl(&d);
    let moved = testing::decode_decl(&bytes, Span::new(8, 1000, 1800)).expect("decodes");
    let s = format!("{moved:?}");
    assert!(s.contains("Span { file: 8, start: 1050, end: 1060 }"), "{s}");
    assert!(s.contains("Span { file: 8, start: 1000, end: 1800 }"), "{s}");
    assert!(s.contains("Span { file: 2, start: 50, end: 60 }"), "{s}");
    assert!(s.contains("Span { file: 4, start: 150, end: 160 }"), "{s}");
    assert!(!s.contains("file: 2, start: 150"), "{s}");
}

/// A deterministic xorshift generator.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn u32(&mut self) -> u32 {
        match self.below(4) {
            0 => 0,
            1 => u32::MAX,
            _ => self.next() as u32,
        }
    }
    fn name(&mut self) -> Name {
        const NAMES: &[&str] = &["", "_", "x", "Nat.succ", "λ", "a much longer binder name", "%t0", "日本"];
        NAMES[self.below(NAMES.len() as u64) as usize].into()
    }
    fn mult(&mut self) -> Mult {
        [Mult::Ghost, Mult::Many, Mult::Linear, Mult::Ref][self.below(4) as usize]
    }
    fn run(&mut self) -> Run {
        [Run::Here, Run::WithNext, Run::Spawn][self.below(3) as usize]
    }
    fn sort(&mut self) -> Sort {
        if self.below(3) == 0 {
            Sort::Own
        } else {
            Sort::Type(self.u32())
        }
    }
    fn kind(&mut self) -> FnKind {
        if self.below(2) == 0 {
            FnKind::Total
        } else {
            FnKind::Proc
        }
    }
    fn bytes(&mut self) -> Rc<[u8]> {
        let n = self.below(6);
        (0..n).map(|_| self.next() as u8).collect::<Vec<u8>>().into()
    }
    fn span(&mut self) -> Span {
        match self.below(4) {
            0 => Span::NONE,
            1 => Span::new(self.u32(), self.u32(), self.u32()),
            _ => {
                let a = 100 + self.below(800) as u32;
                let b = a + self.below(u64::from(900 - a + 1)) as u32;
                Span::new(2, a, b)
            }
        }
    }
    fn opt_term(&mut self, depth: u32) -> Option<TermRef> {
        if self.below(2) == 0 {
            None
        } else {
            Some(self.term(depth))
        }
    }
    fn term(&mut self, depth: u32) -> TermRef {
        let leaf = depth == 0;
        let d = depth.saturating_sub(1);
        let span = self.span();
        let kind = if leaf { [0, 1, 2, 3, 4, 13, 14, 15, 19][self.below(9) as usize] } else { self.below(20) };
        mk(match kind {
            0 => Term::Var { idx: self.u32(), span },
            1 => Term::Global { name: self.name(), span },
            2 => Term::Type { level: self.u32(), span },
            3 => Term::Int { value: self.next() as i64, span },
            4 => Term::Hole { span },
            5 => Term::Pi { mult: self.mult(), name: self.name(), dom: self.term(d), cod: self.term(d), span },
            6 => Term::Lam { mult: self.mult(), name: self.name(), dom: self.term(d), body: self.term(d), span },
            7 => Term::App { fun: self.term(d), arg: self.term(d), span },
            8 => Term::Let {
                mult: self.mult(),
                name: self.name(),
                ty: self.opt_term(d),
                val: self.term(d),
                body: self.term(d),
                span,
                run: self.run(),
            },
            9 => Term::Eq { ty: self.term(d), lhs: self.term(d), rhs: self.term(d), span },
            10 => Term::Refl { ty: self.term(d), val: self.term(d), span },
            11 => Term::EqElim {
                ty: self.term(d),
                lhs: self.term(d),
                rhs: self.term(d),
                motive: self.term(d),
                proof: self.term(d),
                base: self.term(d),
                span,
            },
            13 => Term::Own { span },
            14 => Term::Str { bytes: self.bytes(), span },
            15 => Term::Auto { span },
            16 => {
                let n = self.below(3);
                let vars = (0..n)
                    .map(|_| LoopVar { mult: self.mult(), name: self.name(), ty: self.term(d), init: self.term(d), span: self.span() })
                    .collect();
                let ret = self.term(d);
                let ends = match self.below(4) {
                    0 => Rounds::Unsaid,
                    2 => Rounds::Apart,
                    1 => Rounds::By(self.term(d)),
                    _ => Rounds::Forever,
                };
                Term::Loop { vars, ret, ends, body: self.term(d), span }
            }
            17 => {
                let n = self.below(3);
                Term::Continue { args: (0..n).map(|_| self.term(d)).collect(), span }
            }
            18 => Term::Break { value: self.term(d), span },
            19 => Term::Float { bits: self.next(), span },
            _ => {
                let n = self.below(4);
                let arms = (0..n)
                    .map(|_| {
                        let k = self.below(4);
                        let m = self.below(2) * k;
                        Arm {
                            ctor: self.name(),
                            binders: (0..k).map(|_| self.name()).collect(),
                            mults: (0..m).map(|_| self.mult()).collect(),
                            body: self.term(d),
                            span: self.span(),
                        }
                    })
                    .collect();
                let motive = if self.below(2) == 0 { None } else { Some(Motive { name: self.name(), body: self.term(d) }) };
                let eq_name = if self.below(2) == 0 { None } else { Some(self.name()) };
                Term::Match { scrut: self.term(d), scrut_ty: self.opt_term(d), eq_name, motive, arms, borrow: false, span }
            }
        })
    }
    fn params(&mut self) -> Vec<Param> {
        let n = self.below(3);
        (0..n).map(|_| Param { mult: self.mult(), name: self.name(), ty: self.term(3), span: self.span() }).collect()
    }
    fn function(&mut self, name: Name) -> FnDecl {
        let kind = self.kind();
        let params = self.params();
        let ret = self.term(4);
        let decreases = self.opt_term(3);
        let export = self.below(2) == 0;
        let compile = self.below(2) == 0;
        let constant = self.below(2) == 0;
        let member = (self.below(4) == 0).then(|| {
            let of = (self.below(2) == 0).then(|| self.name());
            vow_core::MemberOf { of, member: self.name() }
        });
        let ends = [Ends::Unsaid, Ends::Always, Ends::Forever][self.below(3) as usize];
        let lent = u32::try_from(params.len()).ok().filter(|n| *n > 0 && self.below(2) == 0);
        let lends = lent.map(|n| (0..n).filter(|i| *i == 0 || self.below(2) == 0).collect());
        let assumes = (0..lent.unwrap_or(0)).filter(|i| i % 2 == 0).map(|param| vow_core::Assumed {
            param,
            what: if self.below(2) == 0 { vow_core::NoFunction::Itself } else { vow_core::NoFunction::Inside },
            at: self.span(),
        });
        let assumes = assumes.collect();
        let mut limits = std::collections::BTreeSet::new();
        for param in (0..=lent.unwrap_or(0)).filter(|_| lent.is_some()) {
            for _ in 0..self.below(3) {
                let mut nth = || vow_core::Nth { n: u32::try_from(self.below(5)).unwrap(), on: self.below(2) == 0 };
                let (a, b) = (nth(), nth());
                let of = u32::try_from(self.below(lent.unwrap_or(0).max(1).into())).unwrap();
                let does = [Does::Borrow, Does::Keep, Does::Lend, Does::Give, Does::Hand];
                let mut not = || Not { does: does[self.below(5) as usize], at: a, of: b };
                let (not, other) = (not(), not());
                let with = [None, Some(With::Type(of)), Some(With::Also(of, other))][self.below(3) as usize];
                limits.insert((param, not, with.filter(|_| lent.unwrap_or(0) > 0)));
            }
        }
        let limits = limits.into_iter().map(|(param, not, with)| vow_core::Limit { param, not, with, at: self.span() }).collect();
        FnDecl {
            assumes,
            limits,
            kind,
            name,
            params,
            ret,
            body: self.term(6),
            export,
            compile,
            constant,
            member,
            decreases,
            ends,
            span: BASE,
            lends,
        }
    }

    fn decl(&mut self) -> Decl {
        let name = self.name();
        match self.below(6) {
            0 => {
                let n = self.below(3);
                let ctors = (0..n).map(|_| CtorDecl { name: self.name(), fields: self.params(), span: self.span() }).collect();
                Decl::Data(DataDecl { name, params: self.params(), sort: self.sort(), ctors, ends: Vec::new(), span: BASE })
            }
            1 => Decl::Fn(self.function(name)),
            2 => {
                let kind = self.kind();
                let link = match self.below(3) {
                    0 => Link::Builtin,
                    1 => Link::Import { module: self.name(), name: self.name() },
                    _ => foreign(),
                };
                Decl::Extern(ExternDecl { kind, name, params: self.params(), ret: self.term(4), link, span: BASE, lends: None })
            }
            3 => Decl::TypeConst(TypeConstDecl { name, params: self.params(), sort: self.sort(), span: BASE }),
            4 => {
                let n = self.below(3);
                let rest = (0..n).map(|_| self.name()).collect::<Vec<_>>().into_iter().map(|n| self.function(n)).collect();
                Decl::Rec(RecDecl { first: self.function(name), rest, span: BASE })
            }
            _ => Decl::Axiom(AxiomDecl { name, ty: self.term(6), span: BASE }),
        }
    }
}

#[test]
fn random_declarations_round_trip() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    for _ in 0..2000 {
        let d = rng.decl();
        round_trip(&d);
        assert_eq!(testing::deps(&d), vow_kernel::deps(&d));
    }
}

/// A declaration that stands at another place has no position left of the one before, in what its types were found to assume either.
#[test]
fn a_declaration_moves_with_all_its_positions() {
    let mut rng = Rng(0x51_7cc1_b727_220a);
    let (from, to) = (Span::new(2, 0, u32::MAX), Span::new(77, 11, 12));
    let mut assumed = 0;
    for _ in 0..2000 {
        let d = rng.decl();
        assumed += d.fns().map(|f| f.assumes.len()).sum::<usize>();
        let all = format!("{:?}", vow_core::place::at(&d, to));
        let (spans, moved) = (all.matches("Span { file: ").count(), all.matches("Span { file: 77, start: 11, end: 12 }").count());
        assert_eq!(spans, moved, "{all}");
        let other = format!("{:?}", vow_core::place::in_file(&d, from.file, to.file, 5));
        assert!(!other.contains("Span { file: 2,"), "{other}");
    }
    assert!(assumed > 50, "{assumed}");
}

#[test]
fn every_elaborated_fixture_declaration_round_trips() {
    let mut n = 0;
    for (_, src) in FIXTURES {
        let mut env = CachedEnv::new(None);
        for d in parse(src) {
            round_trip(&d);
            assert_eq!(testing::deps(&d), vow_kernel::deps(&d));
            if let Ok(elab) = env.check_decl(&d) {
                round_trip(&elab);
                n += 1;
            }
        }
    }
    assert!(n > 30, "{n} declarations");
}

/// Every declaration of the standard library and of the version 1 fixtures, as parsed
/// and as elaborated, round trips; the cache's dependencies equal the kernel's.
#[test]
fn every_elaborated_std_and_v1_declaration_round_trips() {
    let mut elaborated = 0;
    let mut shapes = std::collections::BTreeSet::new();
    for (name, files) in V1_FIXTURES {
        let mut env = CachedEnv::new(None);
        for d in parse_with_std(files) {
            round_trip(&d);
            assert_eq!(testing::deps(&d), vow_kernel::deps(&d), "{name}");
            if let Ok(elab) = env.check_decl(&d) {
                round_trip(&elab);
                assert_eq!(testing::deps(&elab), vow_kernel::deps(&elab), "{name}");
                shapes.insert(match &elab {
                    Decl::Data(_) => "data",
                    Decl::Fn(f) if f.decreases.is_some() => "decreases",
                    Decl::Fn(_) => "fn",
                    Decl::Rec(_) => "rec",
                    Decl::Axiom(_) => "axiom",
                    Decl::Extern(e) if e.link == Link::Builtin => "builtin",
                    Decl::Extern(_) => "extern",
                    Decl::TypeConst(_) => "typeconst",
                });
                elaborated += 1;
            }
        }
    }
    assert!(elaborated > 200, "{elaborated} declarations");
    for s in ["data", "fn", "rec", "axiom", "builtin", "extern", "typeconst"] {
        assert!(shapes.contains(s), "no elaborated {s} declaration among {shapes:?}");
    }
}

/// `((0 + 1) + 1) + ..` with `n` additions: nested `2n + 1` deep.
fn deep(n: usize) -> TermRef {
    let g = |s: &str| mk(Term::Global { name: s.into(), span: Span::NONE });
    let lit = |v| mk(Term::Int { value: v, span: Span::NONE });
    let app = |f, a| mk(Term::App { fun: f, arg: a, span: Span::NONE });
    (0..n).fold(lit(0), |acc, _| app(app(g("i64.add"), acc), lit(1)))
}

fn deep_fn(n: usize) -> Decl {
    let i64t = mk(Term::Global { name: "i64".into(), span: Span::NONE });
    Decl::Fn(FnDecl {
        assumes: Vec::new(),
        limits: Vec::new(),
        kind: FnKind::Total,
        name: "deep".into(),
        params: vec![],
        ret: i64t,
        body: deep(n),
        export: false,
        compile: false,
        constant: false,
        member: None,
        decreases: None,
        ends: vow_core::Ends::Unsaid,
        span: BASE,
        lends: None,
    })
}

/// Byte-level round trip, for terms too deep to format with `Debug`.
fn round_trip_bytes(d: &Decl) {
    let bytes = testing::encode_decl(d);
    let back = testing::decode_decl(&bytes, d.span()).expect("decodes");
    assert_eq!(bytes, testing::encode_decl(&back));
}

/// On the test thread's default stack: encoding, decoding, caching and dropping a term
/// nested 8001 deep must not overflow.
#[test]
fn deep_terms_round_trip_and_cache() {
    let d = deep_fn(4000);
    round_trip_bytes(&d);
    let dir = TempDir::new("deep");
    let mut cold = cached(dir.path());
    let a = cold.check_decl(&d).expect("checks");
    let mut warm = cached(dir.path());
    let b = warm.check_decl(&d).expect("reused");
    assert_eq!(warm.reused(), 1);
    assert_eq!(testing::encode_decl(&a), testing::encode_decl(&b));
    drop((a, b, cold, warm, d));
}

#[test]
fn decoder_bounds_nesting() {
    // 19_001 nested nodes decode (the kernel accepts up to 20_000 deep). Building
    // and dropping such a term in the test itself needs a big stack.
    std::thread::Builder::new().stack_size(1 << 28).spawn(|| round_trip_bytes(&deep_fn(9_500))).expect("spawn").join().expect("round trip");
    // ... and a forged input nesting far deeper is refused without overflowing the stack.
    let mut bytes = vec![2u8];
    bytes.extend_from_slice(&1u32.to_le_bytes());
    bytes.push(b'a');
    bytes.extend(std::iter::repeat_n(5u8, 1_000_000));
    assert!(testing::decode_decl(&bytes, BASE).is_none());
}

#[test]
fn decoder_refuses_huge_lengths_without_allocating() {
    // An axiom whose name claims 4 GiB.
    let mut bytes = vec![2u8];
    bytes.extend_from_slice(&u32::MAX.to_le_bytes());
    assert!(testing::decode_decl(&bytes, BASE).is_none());
    // A data type claiming u32::MAX parameters.
    let mut bytes = vec![0u8, 1, 0, 0, 0, b'D'];
    bytes.extend_from_slice(&u32::MAX.to_le_bytes());
    assert!(testing::decode_decl(&bytes, BASE).is_none());
    // Trailing bytes after a valid declaration.
    let mut bytes = testing::encode_decl(&deep_fn(3));
    bytes.push(0);
    assert!(testing::decode_decl(&bytes, BASE).is_none());
}

/// Damaged encodings of declarations of every shape (bytes flipped, removed, inserted or
/// cut) never panic the decoder; whatever decodes round trips.
#[test]
fn damaged_encodings_of_every_shape_never_panic() {
    let mut rng = Rng(0x0dd_ba11_cafe_f00d);
    let mut decoded = 0;
    for _ in 0..3000 {
        let d = rng.decl();
        let mut bytes = testing::encode_decl(&d);
        for _ in 0..1 + rng.below(3) {
            let n = bytes.len() as u64;
            let i = rng.below(n.max(1)) as usize;
            match rng.below(4) {
                0 if !bytes.is_empty() => bytes[i] ^= 1 << rng.below(8),
                1 if !bytes.is_empty() => {
                    bytes.remove(i);
                }
                2 => bytes.insert(i.min(bytes.len()), rng.next() as u8),
                _ => bytes.truncate(i),
            }
        }
        if let Some(back) = testing::decode_decl(&bytes, BASE) {
            decoded += 1;
            // An absolute span that happens to lie inside the base is written back
            // relative, so compare the declarations rather than the bytes.
            round_trip(&back);
        }
    }
    assert!(decoded < 3000, "{decoded}");
}

/// `f(x, x)` of `f(x, x)` of ..: as a tree it has 2^40 parts.
fn doubled(levels: usize) -> TermRef {
    let f = mk(Term::Global { name: "pair".into(), span: Span::NONE });
    (0..levels).fold(mk(Term::Int { value: 1, span: Span::NONE }), |x, _| {
        let half = mk(Term::App { fun: f.clone(), arg: x.clone(), span: Span::NONE });
        mk(Term::App { fun: half, arg: x, span: Span::NONE })
    })
}

#[test]
fn a_term_that_stands_twice_is_written_once() {
    let of = |body: TermRef| match deep_fn(1) {
        Decl::Fn(f) => Decl::Fn(vow_core::FnDecl { body, ..f }),
        d => d,
    };
    let few = testing::encode_decl(&of(doubled(10)));
    let many = testing::encode_decl(&of(doubled(40)));
    assert!(many.len() - few.len() < 30 * 40, "{} and {} bytes", few.len(), many.len());
    let back = testing::decode_decl(&many, BASE).expect("decodes");
    assert_eq!(testing::encode_decl(&back), many);
    assert_eq!(testing::deps(&back), ["i64".into(), "pair".into()]);
    // Small enough to be compared as a tree. What else holds the term makes no difference.
    let d = of(doubled(10));
    round_trip(&d);
    let Decl::Fn(f) = &d else { panic!() };
    let held = f.body.clone();
    assert_eq!(testing::encode_decl(&d), few);
    drop(held);
    // A number that no term has.
    let numbers: Vec<usize> = (0..few.len() - 4).filter(|i| few[*i] == 255 && few[*i + 1] < 12 && few[*i + 2..*i + 5] == [0; 3]).collect();
    let with = |at: usize, n: u32| {
        let mut bytes = few.clone();
        bytes[at + 1..at + 5].copy_from_slice(&n.to_le_bytes());
        testing::decode_decl(&bytes, BASE)
    };
    assert!(numbers.len() > 4, "{numbers:?}");
    for at in &numbers {
        assert!(with(*at, 1000).is_none() && with(*at, u32::MAX).is_none());
    }
    // That of a term around it, which would be a term without an end.
    let around = numbers.iter().filter(|at| few[**at + 1] > 0 && with(**at, u32::from(few[**at + 1]) - 1).is_none());
    assert!(around.count() > 0);
}

/// The same for a part of any term: written as a tree each of these has 2^40 parts.
#[test]
fn any_term_that_stands_twice_is_written_once() {
    let end = || mk(Term::Int { value: 1, span: Span::NONE });
    let ty = mk(Term::Global { name: "i64".into(), span: Span::NONE });
    let arm = |ctor: &str, body: TermRef| Arm { ctor: ctor.into(), binders: vec![], mults: vec![], body, span: Span::NONE };
    let twice: [&dyn Fn(TermRef) -> Term; 7] = [
        &|x| Term::Pi { mult: Mult::Many, name: "a".into(), dom: x.clone(), cod: x, span: Span::NONE },
        &|x| Term::Lam { mult: Mult::Many, name: "a".into(), dom: x.clone(), body: x, span: Span::NONE },
        &|x| Term::Eq { ty: ty.clone(), lhs: x.clone(), rhs: x, span: Span::NONE },
        &|x| Term::Refl { ty: x.clone(), val: x, span: Span::NONE },
        &|x| {
            let (ty, val) = (Some(x.clone()), x.clone());
            Term::Let { mult: Mult::Many, name: "a".into(), ty, val, body: x, span: Span::NONE, run: Default::default() }
        },
        &|x| {
            let arms = vec![arm("true", x.clone()), arm("false", x.clone())];
            Term::Match { scrut: x, scrut_ty: None, eq_name: None, motive: None, arms, borrow: false, span: Span::NONE }
        },
        &|x| Term::EqElim {
            ty: ty.clone(),
            lhs: x.clone(),
            rhs: x.clone(),
            motive: x.clone(),
            proof: x.clone(),
            base: x,
            span: Span::NONE,
        },
    ];
    for (i, twice) in twice.iter().enumerate() {
        let of = |levels: usize| match deep_fn(1) {
            Decl::Fn(f) => Decl::Fn(vow_core::FnDecl { body: (0..levels).fold(end(), |x, _| mk(twice(x))), ..f }),
            d => d,
        };
        let (few, many) = (testing::encode_decl(&of(10)), testing::encode_decl(&of(40)));
        assert!(many.len() - few.len() < 130 * 30, "{i}: {} and {} bytes", few.len(), many.len());
        let back = testing::decode_decl(&many, BASE).expect("decodes");
        assert_eq!(testing::encode_decl(&back), many, "{i}");
        // What goes through a declaration comes to each part once as well.
        assert!(testing::deps(&back).len() <= 1, "{i}");
        let small = of(4);
        round_trip(&small);
    }
}
