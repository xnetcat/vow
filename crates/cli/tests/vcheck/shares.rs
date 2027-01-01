//! What follows from a number that is not below 0: bounds of its quotients, of shifts to the right and of `&`, step 20 of a plan.

use super::*;

/// The conditions of the rule, each left out alone, and the claims that it takes then. They are false for some numbers.
#[test]
fn each_condition_on_a_share_is_needed() {
    let text = include_str!("shares.txt");
    let file = std::fs::read_to_string(repo("apps/vcheck/share.vow")).expect("rules");
    // Without the proofs, which are wrong for other rules.
    let (rules, _) = file.split_once("// ----- Why -----").expect("the rules come first");
    let bad: BTreeSet<String> = text.lines().filter_map(|l| Some(format!("bad{}", l.strip_prefix("fn bad")?.split('(').next()?))).collect();
    assert_eq!(refused_beside(text, "share.vow", rules), bad);
    let cases: [(&str, &str, &[&str]); 8] = [
        (" && 0 < tt.width(op, y) {", " {", &["bad_share_by_0", "bad_share_by_less", "bad_share_other_way"]),
        ("op == 8 || op == 9", "op == 7 || op == 8 || op == 9", &["bad_share_other_way"]),
        ("how == 3 && op == 4", "how == 3", &["bad_share_other_number"]),
        ("how == 5 && op == 4", "how == 5", &["bad_share_or_by"]),
        (
            "\n    && tt.num.Fact.eq(g, tt.Told.fact(tt.Told.most(tt.Term.int(0), z), ts))",
            "",
            &["bad_share_and_ground", "bad_share_ground"],
        ),
        ("tt.Told.pair_ok(ts, tt.Term.int(0), z)\n    && ", "", &["bad_share_ground_no_place"]),
        (" && tt.Told.ok(f, ts)", "", &["bad_share_and_no_place"]),
        ("\n      && tt.Pair.order_ok(tt.Terms.share_rows(ts, z, k, t, tt.share_rest(k, high)), high)", "", &["bad_share_no_place"]),
    ];
    weakened_in("share.vow", text, rules, &bad, &cases);
}

/// What a claim says of `x` and `n`, which is `x op k`, with `*` around 2^64.
const CLAIMS: [&str; 6] = ["0 <= n", "n <= x", "n <= most / k", "k n <= x", "x - k n <= k - 1", "n <= k"];

/// The plan that the writer has for a claim about one operation of a number from 0 on, put below each other operation, and below the same claim for
/// a number from -1 on: what is proved is true for all of these numbers.
#[test]
fn bounds_by_what_is_not_below_0_are_true() {
    const OPS: [&str; 6] = ["and", "shl", "shr_u", "shr_s", "div", "rem"];
    let near = |n: i64| [n.wrapping_sub(1), n, n.wrapping_add(1)];
    let mut numbers: Vec<i64> = (0..64).flat_map(|i| near(1 << i)).collect();
    numbers.extend((0..40).flat_map(|i| [i, i64::MAX - i]));
    let number = |op: &str, x: i64, y: i64| match &*by_the_language(op, x, y)? {
        Term::Int { value, .. } => Some(*value),
        _ => None,
    };
    // The divisor: a shift by `k` is a division by 2^k.
    let by = |op: &str, k: i64| if op.starts_with("sh") { 1i64.wrapping_shl(k as u32) } else { k };
    let holds = |claim: usize, op: &str, k: i64, least: i64| {
        numbers.iter().chain([&-1]).filter(|x| **x >= least).all(|x| {
            let (x, n, d) = (*x, number(op, *x, k).expect("a number"), by(op, k));
            match claim {
                0 => 0 <= n,
                1 => n <= x,
                2 => n <= i64::MAX / d,
                3 => d.wrapping_mul(n) <= x,
                4 => x.wrapping_sub(d.wrapping_mul(n)) <= d.wrapping_sub(1),
                _ => n <= k,
            }
        })
    };
    let goal = |name: String, claim: usize, op: &str, k: i64, least: i64| {
        let (bool_, yes) = (gl("Bool"), gl("Bool.true"));
        let says = |a: TermRef, b: TermRef| eq(bool_.clone(), app(gl("i64.le"), &[a, b]), yes.clone());
        let call = |op: &str, a: TermRef, b: TermRef| app(gl(&format!("i64.{op}")), &[a, b]);
        let (x, d) = (var(1), by(op, k));
        let mut args = vec![x.clone(), int(k)];
        args.extend(["div", "rem"].contains(&op).then(|| refl(bool_.clone(), gl("Bool.false"))));
        let n = app(gl(&format!("i64.{op}")), &args);
        let times = call("mul", int(d), n.clone());
        let said = match claim {
            0 => says(int(0), n),
            1 => says(n, x),
            2 => says(n, int(i64::MAX / d)),
            3 => says(times, x),
            4 => says(call("sub", x, times), int(d.wrapping_sub(1))),
            _ => says(n, int(k)),
        };
        let params = vec![param(Mult::Many, gl("i64")), param(Mult::Many, says(int(least), var(0)))];
        function(&name, params, said, mk(Term::Auto { span: Span::NONE }))
    };
    let auto_of = |d: &Decl| match d {
        Decl::Fn(f) => (vow_core::written::address(&f.body), 2),
        _ => panic!("a function"),
    };
    let (mut all, mut said, mut want, mut none) = (Vec::new(), Reasons::new(), BTreeMap::new(), Vec::new());
    for k in [1, 2, 7, 10, 31, 60, 62, 63, 255, 65536, 1 << 60] {
        for (claim, text) in CLAIMS.iter().enumerate() {
            let right: Vec<Decl> = OPS.iter().map(|op| goal(format!("{op}.{k}.{claim}"), claim, op, k, 0)).collect();
            let known = reasons(&right);
            for (from, d) in OPS.iter().zip(&right) {
                let has = known.get(&auto_of(d)).filter(|r| matches!(r, Reason::Facts { plan: Some(_), .. }));
                let Some(plan) = has else {
                    // What is true of these has a plan.
                    let asked =
                        *from == "and" && [0, 1, 5].contains(&claim) || (*from == "div" || from.starts_with("shr") && k <= 60) && claim < 5;
                    if asked && holds(claim, from, k, 0) {
                        none.push(format!("{text} of {from} by {k}"));
                    }
                    continue;
                };
                for op in OPS {
                    for least in [0, -1] {
                        let name = format!("{op}.{k}.{claim}.{from}.{}", least + 1);
                        let d = goal(name.clone(), claim, op, k, least);
                        said.insert(auto_of(&d), plan.clone());
                        all.push(d);
                        want.insert(name, (holds(claim, op, k, least), op == *from && least == 0));
                    }
                }
            }
        }
    }
    // The writer takes `1 n` for another number than `n`.
    assert_eq!(none, ["n <= x of div by 1"]);
    let r = report("shares", &vow_core::written::write(&all, &said).0);
    let (mut own, mut no) = (0, 0);
    for (kind, name, why) in verdicts(&r.stdout) {
        let Some((truth, is)) = want.get(&name) else { continue };
        assert!(kind == "proved" || kind == "not judged" && why == "`auto`", "{kind} {name}: {why}");
        assert!(kind != "proved" || *truth, "{name} is false and was proved");
        assert!(kind == "proved" || !is, "{name} has a plan and was not proved");
        own += usize::from(*is);
        no += usize::from(!truth);
    }
    println!("{own} bounds proved, {no} false ones not judged");
    assert!(own > 150 && no > 150, "{own} {no}");
}
