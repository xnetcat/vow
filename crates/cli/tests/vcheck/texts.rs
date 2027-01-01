//! Texts: what `Str.len` and `Str.byte` of one are, when two are equal, and that `Str` is the same in every program. Who owns one is in owned.rs.

use super::owned::{base, tagged};
use super::*;
use vow_core::{ExternDecl, TypeConstDecl};

fn text(t: &[u8]) -> TermRef {
    mk(Term::Str { bytes: t.into(), span: Span::NONE })
}
fn len(t: TermRef) -> TermRef {
    app(gl("Str.len"), &[t])
}
fn truth(b: bool) -> TermRef {
    gl(if b { "Bool.true" } else { "Bool.false" })
}
/// `Str.byte(t, i, lo, hi)`, where both proofs say that `b` is `b`.
fn byte_by(t: TermRef, i: i64, b: bool) -> TermRef {
    let p = refl(gl("Bool"), truth(b));
    app(gl("Str.byte"), &[t, int(i), p.clone(), p])
}
fn byte(t: &[u8], i: i64) -> TermRef {
    byte_by(text(t), i, true)
}
fn on_a_large_stack(run: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// The second checker refuses the first of each and takes the second, and so does the third.
#[test]
fn what_a_text_is_computed_to() {
    on_a_large_stack(|| {
        // `a == b`, because `b` is `b`.
        let same = |ty: &str, a: TermRef, b: TermRef| (eq(gl(ty), a, b.clone()), refl(gl(ty), b));
        let n = |a: TermRef, k: i64| same("i64", a, int(k));
        let of = |ty: &str, t: TermRef| (gl(ty), t);
        let lent = || lam(Mult::Ref, gl("Str"), refl(gl("i64"), len(var(0))));
        let for_all = |k: TermRef| pi(Mult::Ref, gl("Str"), eq(gl("i64"), len(var(0)), k));
        // What is said, and the proof.
        type Claim = (TermRef, TermRef);
        let cases: Vec<(&str, Claim, Claim)> = vec![
            ("the length", n(len(text(b"ab")), 3), n(len(text(b"ab")), 2)),
            ("the length of nothing", n(len(text(b"")), 1), n(len(text(b"")), 0)),
            ("a 0 in the middle", n(len(text(b"a\0b")), 1), n(len(text(b"a\0b")), 3)),
            ("bytes and not letters", n(len(text("zażółć".as_bytes())), 6), n(len(text("zażółć".as_bytes())), 10)),
            ("a byte", n(byte(b"ab", 1), 97), n(byte(b"ab", 1), 98)),
            ("a byte above 127", n(byte(b"\xc8", 0), -56), n(byte(b"\xc8", 0), 200)),
            ("a byte behind the text", n(byte(b"ab", 2), -1), n(byte(b"abc", 2), 99)),
            ("a byte before the text", n(byte(b"ab", -1), -1), n(byte(b"ab", 0), 97)),
            ("a proof of something else", n(byte_by(text(b"ab"), 1, false), 98), n(byte_by(text(b"ab"), 1, true), 98)),
            ("another byte", same("Str", text(b"ab"), text(b"ac")), same("Str", text(b"ab"), text(b"ab"))),
            ("one byte more", same("Str", text(b"ab\0"), text(b"ab")), same("Str", text(b"ab\0"), text(b"ab\0"))),
            ("one byte less", same("Str", text(b""), text(b"a")), same("Str", text(b""), text(b""))),
            ("equal lengths", same("Str", text(b"ab"), text(b"ba")), same("i64", len(text(b"ab")), len(text(b"ba")))),
            ("a text as a number", of("i64", text(b"ab")), of("i64", int(2))),
            ("a number as a text", of("Str", int(2)), of("Str", text(b"2"))),
            ("the length of a number", of("i64", len(int(2))), of("i64", len(text(b"2")))),
            ("the length of any text", (for_all(int(2)), lent()), (for_all(len(var(0))), lent())),
        ];
        let b = base(&[]);
        let (mut all, mut second) = (b.decls.clone(), Rechecker::new());
        all.iter().for_each(|d| second.add(d).expect("the library"));
        for (i, (what, bad, good)) in cases.iter().enumerate() {
            for (kind, (ty, body)) in [("bad", bad), ("good", good)] {
                let d = function(&format!("{kind}{i}"), vec![], ty.clone(), body.clone());
                assert_eq!(second.add(&d).is_ok(), kind == "good", "{what}: {kind}");
                all.push(d);
            }
        }
        let said: BTreeMap<_, _> = judge("texts", &all).into_iter().map(|v| (v.1, (v.0, v.2))).collect();
        for (i, (what, ..)) in cases.iter().enumerate() {
            assert_eq!(said[&format!("bad{i}")], ("refused".into(), String::new()), "{what}");
            // Nothing is believed for it: `Str.len` and `Str.byte` are what the rules say.
            assert_eq!(said[&format!("good{i}")], ("proved".into(), String::new()), "{what}");
        }
    });
}

/// Random texts beside each other, and what somebody says of them: the third checker says what the second says.
#[test]
fn random_texts_are_judged_alike() {
    on_a_large_stack(|| {
        let b = base(&[]);
        let (mut all, mut second) = (b.decls.clone(), Rechecker::new());
        all.iter().for_each(|d| second.add(d).expect("the library"));
        let (mut rng, mut want) = (Rng(0x7e57), BTreeMap::new());
        for i in 0..600 {
            let mut t: Vec<u8> = (0..rng.below(5)).map(|_| [0, 1, 97, 98, 127, 128, 255][rng.below(7)]).collect();
            let a = text(&t);
            let n = t.len() as i64;
            let at = rng.below(6) as i64 - 1;
            let (ty, one, other) = match rng.below(3) {
                0 => ("i64", len(a), int(n + rng.below(3) as i64 - 1)),
                1 => ("i64", byte(&t, at), int([t.get(at.max(0) as usize).map_or(-1, |b| i64::from(*b)), -1, 97, 0][rng.below(4)])),
                _ => {
                    if !t.is_empty() && rng.below(2) == 0 {
                        let k = rng.below(t.len());
                        t[k] = [97, 98, 0][rng.below(3)];
                    }
                    ("Str", a, text(&t))
                }
            };
            let d = function(&format!("r{i}"), vec![], eq(gl(ty), one, other.clone()), refl(gl(ty), other));
            want.insert(format!("r{i}"), second.add(&d).is_ok());
            all.push(d);
        }
        let right = want.values().filter(|ok| **ok).count();
        assert!(right > 100 && want.len() - right > 100, "{right} of {}", want.len());
        for (kind, name, why) in judge("random", &all) {
            let Some(ok) = want.get(&name) else { continue };
            assert_eq!(kind, if *ok { "proved" } else { "refused" }, "{name}: {why}: {:?}", all.iter().find(|d| **d.name() == *name));
        }
    });
}

/// The three declarations in every program that say what a text is. A file says them again, and one that says something else of them is refused there. What
/// comes after is judged with the right ones.
#[test]
fn every_program_has_the_same_str() {
    on_a_large_stack(|| {
        let b = base(&[]);
        let of = |n: &str| b.decls.iter().find(|d| **d.name() == *n).expect("declared").clone();
        let (ty, length, at) = (of("Str"), of("Str.len"), of("Str.byte"));
        let changed = |d: &Decl, f: &dyn Fn(&mut ExternDecl)| {
            let Decl::Extern(e) = d else { unreachable!() };
            let mut e = e.clone();
            f(&mut e);
            Decl::Extern(e)
        };
        let Decl::TypeConst(t) = &ty else { unreachable!() };
        let sort = |sort: Sort, params: Vec<Param>| Decl::TypeConst(TypeConstDecl { sort, params, ..t.clone() });
        let pairs: Vec<(&str, Decl)> = vec![
            ("a type without an owner", sort(Sort::Type(0), vec![])),
            ("a type with a parameter", sort(Sort::Own, vec![param(Mult::Many, gl("i64"))])),
            ("a data type", data("Str", vec![], Sort::Own, vec![])),
            ("a name for another type", function("Str", vec![], mk(Term::Own { span: Span::NONE }), gl("i64"))),
            ("the length is a truth value", changed(&length, &|e| e.ret = gl("Bool"))),
            ("the length takes the text", changed(&length, &|e| e.params[0].mult = Mult::Linear)),
            ("the length of nothing", changed(&length, &|e| e.params.clear())),
            ("the length acts", changed(&length, &|e| e.kind = FnKind::Proc)),
            ("the length is a part of the text", changed(&length, &|e| e.lends = Some(vec![0]))),
            (
                "the length is an axiom",
                Decl::Axiom(AxiomDecl { name: "Str.len".into(), ty: pi(Mult::Ref, gl("Str"), gl("i64")), span: Span::NONE }),
            ),
            ("the length is a function", function("Str.len", vec![param(Mult::Ref, gl("Str"))], gl("i64"), int(7))),
            ("a byte without its second proof", changed(&at, &|e| _ = e.params.pop())),
            ("a byte with a proof that is there", changed(&at, &|e| e.params[2].mult = Mult::Many)),
            ("a byte anywhere", changed(&at, &|e| e.params[3].ty = e.params[2].ty.clone())),
        ];
        let after = function("after", vec![], eq(gl("i64"), len(text(b"ab")), int(2)), refl(gl("i64"), int(2)));
        let said = |tag: &str, ds: &[Decl]| {
            judge(tag, &[ds, std::slice::from_ref(&after)].concat()).into_iter().map(|v| (v.1, (v.0, v.2))).collect::<BTreeMap<_, _>>()
        };
        let right = said("right", &[ty.clone(), length.clone(), at.clone()]);
        for n in ["Str", "Str.len", "Str.byte"] {
            assert_eq!(right[n].0, "believed", "{n}");
        }
        assert_eq!(right["after"], ("proved".into(), String::new()));
        for (i, (what, d)) in pairs.iter().enumerate() {
            let ds: Vec<Decl> = [&ty, &length, &at].into_iter().map(|k| if k.name() == d.name() { d.clone() } else { k.clone() }).collect();
            let found = said(&format!("other{i}"), &ds);
            // A second declaration of a name has none in the report.
            let v = found.get(&d.name().to_string()).or_else(|| found.get("?")).expect("said");
            assert_eq!(v.0, "refused", "{what}");
            assert_eq!(found["after"], ("proved".into(), String::new()), "{what}");
        }
    });
}

/// A large text is cloned each time that a term is, so it counts as the nodes that would take its room.
#[test]
fn large_texts_end() {
    on_a_large_stack(|| {
        let b = base(&[]);
        let big = vec![b'x'; 1 << 16];
        let mut body = refl(gl("i64"), int(1 << 16));
        for _ in 0..40 {
            body = mk(Term::Let {
                mult: Mult::Ghost,
                name: "x".into(),
                ty: Some(gl("Str")),
                val: text(&big),
                body,
                run: vow_core::Run::Here,
                span: Span::NONE,
            });
        }
        let d = function("large", vec![], eq(gl("i64"), len(text(&big)), int(1 << 16)), body);
        let mut all = b.decls.clone();
        all.extend(tagged(&[d], "t."));
        checker();
        let begun = std::time::Instant::now();
        let said = judge("large", &all);
        let v = said.iter().find(|v| v.1 == "t.large").expect("said");
        assert!(v.0 == "proved" || v.0 == "not judged", "{v:?}");
        assert!(begun.elapsed() < Duration::from_secs(60), "{:?}", begun.elapsed());
    });
}

/// The conditions of the rules about texts, each left out alone, and the derivations that are right without it.
#[test]
fn each_condition_on_a_text_is_needed() {
    let text = include_str!("forged.txt");
    let rules = std::fs::read_to_string(repo("apps/vcheck/rules.vow")).expect("rules");
    let bad: BTreeSet<String> = text.lines().filter_map(|l| Some(format!("bad{}", l.strip_prefix("fn bad")?.split('(').next()?))).collect();
    let cases: [(&str, &str, &[&str]); 6] = [
        ("if 0 <= k && k < tt.Letters.len(b) {", "if k < tt.Letters.len(b) {", &["bad_text_byte_before"]),
        ("if 0 <= k && k < tt.Letters.len(b) {", "if 0 <= k {", &["bad_text_byte_behind"]),
        ("text(_) => tt.Term.eq(a, tt.str()),", "text(_) => true,", &["bad_text_type"]),
        ("if tt.size(l) < 34 {", "if tt.size(l) < 31 {", &["bad_text_len_believed", "bad_text_other_type"]),
        ("op == 27 { 1 }", "op == 27 { 2 }", &["bad_text_len_more"]),
        ("tt.Value.is(tt.len_of(tt.arg(a, 0)), b)", "true", &["bad_text_len", "bad_text_len_number"]),
    ];
    weakened(text, &rules, &bad, &cases);
}
