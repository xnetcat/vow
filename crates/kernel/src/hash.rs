//! Dependencies and content hashes of declarations.

use std::collections::BTreeSet;
use std::rc::Rc;

use vow_core::builtins::FORMS;
use vow_core::{Arith, Decl, Ends, FnDecl, FnKind, Form, Lends, Link, Mult, Name, Not, Param, Rounds, Sort, Term, With};

use crate::term_util::{collect_globals, spine};

/// Identifies this build of the kernel. It ends in a fingerprint of the kernel's source
/// and of the term definitions in `vow-core` (computed by `build.rs`), so it changes
/// whenever the checking rules could have changed and cached results are never reused
/// across kernel changes.
pub const KERNEL_VERSION: &str = concat!("vow-kernel/0.1+", env!("VOW_KERNEL_FINGERPRINT"));

fn param_terms(ps: &[Param]) -> Vec<&Term> {
    ps.iter().map(|p| &*p.ty).collect()
}

pub(crate) fn decl_terms(decl: &Decl) -> Vec<&Term> {
    let params = param_terms;
    match decl {
        Decl::Data(d) => {
            let mut v = params(&d.params);
            for c in &d.ctors {
                v.extend(params(&c.fields));
            }
            v
        }
        Decl::Fn(_) | Decl::Rec(_) => {
            let mut v = Vec::new();
            for f in decl.fns() {
                v.extend(params(&f.params));
                v.push(&f.ret);
                v.extend(f.decreases.as_deref());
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
        Decl::TypeConst(t) => params(&t.params),
    }
}

/// Global names a declaration mentions, sorted and deduplicated, excluding itself (for a
/// group, every member), for a data type its own constructors, and the forms that nothing declares.
pub fn deps(decl: &Decl) -> Vec<Name> {
    crate::stack::on_big_stack(|| deps_here(decl))
}

fn deps_here(decl: &Decl) -> Vec<Name> {
    let mut set = BTreeSet::new();
    for t in decl_terms(decl) {
        collect_globals(t, &mut set);
    }
    for n in decl.names().map(|n| &**n).chain(FORMS.iter().copied()) {
        set.remove(n);
    }
    if let Decl::Data(d) = decl {
        for c in &d.ctors {
            set.remove(format!("{}.{}", d.name, c.name).as_str());
        }
    }
    set.into_iter().collect()
}

/// SHA-256 over a canonical serialisation of `decl` (without spans or binder names, with the names of fields),
/// `KERNEL_VERSION`, and the hash of each dependency as given by `dep_hash`.
pub fn decl_hash(decl: &Decl, dep_hash: &dyn Fn(&str) -> Option<[u8; 32]>) -> [u8; 32] {
    crate::stack::on_big_stack(|| hash_here(decl, dep_hash))
}

fn hash_here(decl: &Decl, dep_hash: &dyn Fn(&str) -> Option<[u8; 32]>) -> [u8; 32] {
    let mut b = Out { bytes: Vec::new(), canonical: false, proofs: None };
    put_str(&mut b, KERNEL_VERSION);
    ser_decl(decl, &mut b);
    let ds = deps_here(decl);
    put_len(&mut b, ds.len());
    for d in &ds {
        put_str(&mut b, d);
        match dep_hash(d) {
            Some(h) => {
                b.push(1);
                b.extend_from_slice(&h);
            }
            None => b.push(0),
        }
    }
    sha256(&b)
}

fn put_u32(b: &mut Vec<u8>, n: u32) {
    b.extend_from_slice(&n.to_le_bytes());
}

fn put_len(b: &mut Vec<u8>, n: usize) {
    b.extend_from_slice(&(n as u64).to_le_bytes());
}

fn put_str(b: &mut Vec<u8>, s: &str) {
    put_len(b, s.len());
    b.extend_from_slice(s.as_bytes());
}

fn put_mult(b: &mut Vec<u8>, m: Mult) {
    b.push(match m {
        Mult::Ghost => 0,
        Mult::Many => 1,
        Mult::Linear => 2,
        Mult::Ref => 3,
    });
}

fn put_kind(b: &mut Vec<u8>, k: FnKind) {
    b.push(match k {
        FnKind::Total => 0,
        FnKind::Proc => 1,
    });
}

fn put_sort(b: &mut Vec<u8>, s: Sort) {
    match s {
        Sort::Type(level) => {
            b.push(0);
            put_u32(b, level);
        }
        Sort::Own => b.push(1),
    }
}

fn put_opt(b: &mut Out, t: Option<&Term>) {
    match t {
        Some(t) => {
            b.push(1);
            ser_term(t, b);
        }
        None => b.push(0),
    }
}

/// Which parameters of a global are proofs whose identity does not matter.
pub(crate) type ProofParams<'a> = dyn Fn(&str) -> Rc<[bool]> + 'a;

/// Where a term is written: the bytes, and whether to leave out what definitional equality
/// ignores.
struct Out<'a> {
    bytes: Vec<u8>,
    canonical: bool,
    /// Where given, an argument for a proof is not written.
    proofs: Option<&'a ProofParams<'a>>,
}

impl std::ops::Deref for Out<'_> {
    type Target = Vec<u8>;
    fn deref(&self) -> &Vec<u8> {
        &self.bytes
    }
}

impl std::ops::DerefMut for Out<'_> {
    fn deref_mut(&mut self) -> &mut Vec<u8> {
        &mut self.bytes
    }
}

impl Out<'_> {
    /// The multiplicity of a binder. `Many` and `Linear` differ only in what the type of the
    /// binder is, which is written next to it.
    fn mult(&mut self, m: Mult) {
        let m = if self.canonical && m == Mult::Linear { Mult::Many } else { m };
        put_mult(self, m);
    }
}

/// The canonical serialisation of a term, without spans, binder names, the multiplicities
/// of the binders of an arm, whether a match borrows and how a `let` runs. Two terms have the same
/// serialisation exactly when they are the same term up to those, none of which changes
/// what a term means: the same field access is a borrowing match on a borrowed variable
/// and an ordinary one on a variable that may be copied.
pub(crate) fn term_bytes(t: &Term) -> Vec<u8> {
    let mut b = Out { bytes: Vec::new(), canonical: true, proofs: None };
    ser_term(t, &mut b);
    b.bytes
}

/// The same, but for the arguments for the parameters that `proofs` names: two terms that
/// differ in these only have the same serialisation.
pub(crate) fn term_bytes_without(t: &Term, proofs: &ProofParams<'_>) -> Vec<u8> {
    let mut b = Out { bytes: Vec::new(), canonical: true, proofs: Some(proofs) };
    ser_term(t, &mut b);
    b.bytes
}

fn put_params(b: &mut Out, ps: &[Param]) {
    put_len(b, ps.len());
    for p in ps {
        put_mult(b, p.mult);
        ser_term(&p.ty, b);
    }
}

fn put_lends(b: &mut Out, lends: &Lends) {
    b.push(u8::from(lends.is_some()));
    if let Some(of) = lends {
        put_len(b, of.len());
        of.iter().for_each(|i| put_len(b, *i as usize));
    }
}

fn ser_fn(f: &FnDecl, b: &mut Out) {
    put_kind(b, f.kind);
    put_str(b, &f.name);
    put_params(b, &f.params);
    ser_term(&f.ret, b);
    put_lends(b, &f.lends);
    ser_term(&f.body, b);
    b.push(u8::from(f.export) | u8::from(f.constant) << 1 | u8::from(f.compile) << 2);
    put_opt(b, f.decreases.as_deref());
    b.push(u8::from(f.member.is_some()));
    if let Some(m) = &f.member {
        b.push(u8::from(m.of.is_some()));
        put_str(b, m.of.as_deref().unwrap_or(""));
        put_str(b, &m.member);
    }
    b.push(match f.ends {
        Ends::Unsaid => 0,
        Ends::Always => 1,
        Ends::Forever => 2,
    });
    put_len(b, f.assumes.len());
    for a in &f.assumes {
        b.extend(&a.param.to_le_bytes());
        b.push(a.what as u8);
    }
    put_len(b, f.limits.len());
    for l in &f.limits {
        b.extend(&l.param.to_le_bytes());
        put_not(b, l.not);
        match l.with {
            None => b.push(0),
            Some(With::Type(t)) => {
                b.push(1);
                b.extend(&t.to_le_bytes());
            }
            Some(With::Also(w, not)) => {
                b.push(2);
                b.extend(&w.to_le_bytes());
                put_not(b, not);
            }
        }
    }
}

fn put_not(b: &mut Out, not: Not) {
    b.push(not.does as u8);
    for n in [not.at, not.of] {
        b.push(u8::from(n.on));
        b.extend(&n.n.to_le_bytes());
    }
}

fn ser_decl(decl: &Decl, b: &mut Out) {
    match decl {
        Decl::Data(d) => {
            b.push(0);
            put_str(b, &d.name);
            put_params(b, &d.params);
            put_sort(b, d.sort);
            put_len(b, d.ctors.len());
            for c in &d.ctors {
                put_str(b, &c.name);
                put_params(b, &c.fields);
                // These are no binder names: `x.f` finds the field by its name, so which field has it is a
                // part of what the type means.
                c.fields.iter().for_each(|f| put_str(b, &f.name));
            }
        }
        Decl::Fn(f) => {
            b.push(1);
            ser_fn(f, b);
        }
        Decl::Rec(r) => {
            b.push(5);
            put_len(b, r.members().count());
            r.members().for_each(|f| ser_fn(f, b));
        }
        Decl::Axiom(a) => {
            b.push(2);
            put_str(b, &a.name);
            ser_term(&a.ty, b);
        }
        Decl::Extern(e) => {
            b.push(3);
            put_kind(b, e.kind);
            put_str(b, &e.name);
            put_params(b, &e.params);
            ser_term(&e.ret, b);
            put_lends(b, &e.lends);
            match &e.link {
                Link::Builtin => b.push(0),
                Link::Import { module, name } => {
                    b.push(1);
                    put_str(b, module);
                    put_str(b, name);
                }
                Link::C(f) => {
                    b.push(2);
                    put_str(b, &f.to_text());
                }
            }
        }
        Decl::TypeConst(t) => {
            b.push(4);
            put_str(b, &t.name);
            put_params(b, &t.params);
            put_sort(b, t.sort);
        }
    }
}

/// The first byte of a call that is written without its proofs. Every kind of term has its own, which
/// makes two terms with the same bytes the same term.
const WITHOUT_PROOFS: u8 = 21;

fn ser_term(t: &Term, b: &mut Out) {
    match t {
        Term::Var { idx, .. } => {
            b.push(0);
            put_u32(b, *idx);
        }
        Term::Global { name, .. } => {
            b.push(1);
            put_str(b, name);
        }
        Term::Type { level, .. } => {
            b.push(2);
            put_u32(b, *level);
        }
        Term::Pi { mult, dom, cod, .. } => {
            b.push(3);
            b.mult(*mult);
            ser_term(dom, b);
            ser_term(cod, b);
        }
        Term::Lam { mult, dom, body, .. } => {
            b.push(4);
            b.mult(*mult);
            ser_term(dom, b);
            ser_term(body, b);
        }
        Term::App { fun, arg, .. } => {
            if let (Some(proofs), (head @ Term::Global { name, .. }, args)) = (b.proofs, spine(t)) {
                let proofs = proofs(name);
                if proofs.contains(&true) {
                    b.push(WITHOUT_PROOFS);
                    ser_term(head, b);
                    put_len(b, args.len());
                    for (i, (a, _)) in args.iter().enumerate() {
                        if proofs.get(i) != Some(&true) {
                            ser_term(a, b);
                        }
                    }
                    return;
                }
            }
            b.push(5);
            ser_term(fun, b);
            ser_term(arg, b);
        }
        Term::Let { mult, ty, val, body, run, .. } => {
            b.push(6);
            b.mult(*mult);
            if !b.canonical {
                b.push(*run as u8);
            }
            put_opt(b, ty.as_deref());
            ser_term(val, b);
            ser_term(body, b);
        }
        Term::Int { value, .. } => {
            b.push(7);
            b.extend_from_slice(&value.to_le_bytes());
        }
        Term::Eq { ty, lhs, rhs, .. } => {
            b.push(8);
            for x in [ty, lhs, rhs] {
                ser_term(x, b);
            }
        }
        Term::Refl { ty, val, .. } => {
            b.push(9);
            ser_term(ty, b);
            ser_term(val, b);
        }
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            b.push(10);
            for x in [ty, lhs, rhs, motive, proof, base] {
                ser_term(x, b);
            }
        }
        Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, .. } => {
            b.push(11);
            ser_term(scrut, b);
            put_opt(b, scrut_ty.as_deref());
            b.push(u8::from(eq_name.is_some()));
            match motive {
                Some(m) => {
                    b.push(1);
                    ser_term(&m.body, b);
                }
                None => b.push(0),
            }
            put_len(b, arms.len());
            for a in arms {
                put_str(b, &a.ctor);
                put_len(b, a.binders.len());
                if !b.canonical {
                    put_len(b, a.mults.len());
                    for m in &a.mults {
                        put_mult(b, *m);
                    }
                }
                ser_term(&a.body, b);
            }
            if !b.canonical {
                b.push(u8::from(*borrow));
            }
        }
        Term::Hole { .. } => b.push(12),
        Term::Own { .. } => b.push(13),
        Term::Str { bytes, .. } => {
            b.push(14);
            put_len(b, bytes.len());
            b.extend_from_slice(bytes);
        }
        Term::Auto { .. } => b.push(15),
        Term::Loop { vars, ret, ends, body, .. } => {
            b.push(16);
            put_len(b, vars.len());
            for v in vars {
                put_mult(b, v.mult);
                ser_term(&v.ty, b);
                ser_term(&v.init, b);
            }
            ser_term(ret, b);
            b.push(match ends {
                Rounds::Unsaid => 0,
                Rounds::By(_) => 1,
                Rounds::Forever => 2,
                Rounds::Apart => 3,
            });
            ends.measure().into_iter().for_each(|m| ser_term(m, b));
            ser_term(body, b);
        }
        Term::Continue { args, .. } => {
            b.push(17);
            put_len(b, args.len());
            for a in args {
                ser_term(a, b);
            }
        }
        Term::Break { value, .. } => {
            b.push(18);
            ser_term(value, b);
        }
        Term::Float { bits, .. } => {
            b.push(19);
            b.extend_from_slice(&vow_core::canonical_f64(*bits).to_le_bytes());
        }
        Term::Field { scrut, field, .. } => {
            b.push(20);
            ser_term(scrut, b);
            put_str(b, field);
        }
        Term::LeftOut { .. } => b.push(25),
        Term::ByType { form, args, .. } => {
            b.push(match form {
                Form::At => 22,
                Form::Show { floats: false } => 23,
                Form::Take { floats: false } => 24,
                Form::Show { floats: true } => 26,
                Form::Take { floats: true } => 27,
                Form::Equal => 28,
                Form::Arith { op, prove } => {
                    let op = match op {
                        Arith::Add => 0,
                        Arith::Sub => 1,
                        Arith::Mul => 2,
                    };
                    29 + op + if *prove { 3 } else { 0 }
                }
            });
            args.iter().for_each(|a| ser_term(a, b));
        }
    }
}

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be,
    0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa,
    0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85,
    0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f,
    0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// SHA-256 (FIPS 180-4).
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let mut msg = data.to_vec();
    let bits = (data.len() as u64).wrapping_mul(8);
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bits.to_be_bytes());
    for chunk in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (wi, c) in w.iter_mut().zip(chunk.as_chunks::<4>().0) {
            *wi = u32::from_be_bytes(*c);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let mut s = h;
        for (k, wi) in K.iter().zip(w.iter()) {
            let [a, b, c, d, e, f, g, hh] = s;
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(*k).wrapping_add(*wi);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            s = [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g];
        }
        for (hi, si) in h.iter_mut().zip(s) {
            *hi = hi.wrapping_add(si);
        }
    }
    let mut out = [0u8; 32];
    for (o, hi) in out.as_chunks_mut::<4>().0.iter_mut().zip(h) {
        o.copy_from_slice(&hi.to_be_bytes());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{sha256, term_bytes, term_bytes_without};
    use crate::term_util::mk;
    use vow_core::{Arith, Form, LoopVar, Mult, Name, Run, Span, Term};

    /// One of each kind of term: no two of them start with the same byte.
    #[test]
    fn every_kind_of_term_has_its_own_tag() {
        let span = Span::NONE;
        let x = || mk(Term::Var { idx: 0, span });
        let n = || Name::from("x");
        let global = || mk(Term::Global { name: n(), span });
        let mut all = vec![
            Term::Var { idx: 0, span },
            Term::Global { name: n(), span },
            Term::Type { level: 0, span },
            Term::Pi { mult: Mult::Many, name: n(), dom: x(), cod: x(), span },
            Term::Lam { mult: Mult::Many, name: n(), dom: x(), body: x(), span },
            Term::App { fun: global(), arg: x(), span },
            Term::Let { mult: Mult::Many, name: n(), ty: None, val: x(), body: x(), span, run: Run::Here },
            Term::Int { value: 0, span },
            Term::Eq { ty: x(), lhs: x(), rhs: x(), span },
            Term::Refl { ty: x(), val: x(), span },
            Term::EqElim { ty: x(), lhs: x(), rhs: x(), motive: x(), proof: x(), base: x(), span },
            Term::Match { scrut: x(), scrut_ty: None, eq_name: None, motive: None, arms: vec![], borrow: false, span },
            Term::Hole { span },
            Term::Own { span },
            Term::Str { bytes: std::rc::Rc::from([]), span },
            Term::Auto { span },
            Term::Loop {
                vars: vec![LoopVar { mult: Mult::Many, name: n(), ty: x(), init: x(), span }],
                ret: x(),
                ends: vow_core::Rounds::Unsaid,
                body: x(),
                span,
            },
            Term::Continue { args: vec![], span },
            Term::Break { value: x(), span },
            Term::Float { bits: 0, span },
            Term::Field { scrut: x(), field: n(), span },
            Term::LeftOut { span },
        ];
        let shown = [false, true].into_iter().flat_map(|floats| [Form::Show { floats }, Form::Take { floats }]);
        let arith = [Arith::Add, Arith::Sub, Arith::Mul].into_iter().flat_map(|op| [false, true].map(|prove| Form::Arith { op, prove }));
        all.extend([Form::At, Form::Equal].into_iter().chain(shown).chain(arith).map(|form| Term::ByType { form, args: [x(), x()], span }));
        let mut tags: Vec<u8> = all.iter().map(|t| term_bytes(t)[0]).collect();
        tags.push(term_bytes_without(&Term::App { fun: global(), arg: x(), span }, &|_| [true].into())[0]);
        let count = tags.len();
        tags.sort_unstable();
        tags.dedup();
        assert_eq!((tags.len(), tags.last()), (count, Some(&(count as u8 - 1))), "{tags:?}");
    }

    fn hex(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }

    #[test]
    fn sha256_vectors() {
        assert_eq!(hex(&sha256(b"")), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(hex(&sha256(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        let long = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
        assert_eq!(hex(&sha256(long)), "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
    }
}
