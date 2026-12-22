//! A printed measurement: a warm run of a few hundred generated declarations against a
//! cold one. Only the reuse counts are asserted, not the times, to stay deterministic.

mod common;
use common::*;

use std::fmt::Write;
use std::time::Instant;

use vow_cache::CachedEnv;

fn numeral(k: usize) -> String {
    (0..k).fold("Nat.zero".to_string(), |acc, _| format!("Nat.succ({acc})"))
}

fn program(n: usize) -> String {
    let mut s = String::from(
        "type Nat {\n  zero,\n  succ(n: Nat),\n}\n\n\
         fn add(n: Nat, m: Nat) -> Nat {\n  match n {\n    zero => m,\n    succ(k) => Nat.succ(add(k, m)),\n  }\n}\n\n\
         fn mul(n: Nat, m: Nat) -> Nat {\n  match n {\n    zero => Nat.zero,\n    succ(k) => add(m, mul(k, m)),\n  }\n}\n\n",
    );
    writeln!(s, "fn big() -> Nat {{\n  {}\n}}\n", numeral(20)).expect("write");
    for i in 0..n {
        let extra = numeral(i % 5);
        // Commutativity of a product, by computation: both sides normalise to a numeral.
        // The unused parameter keeps the statement under a binder, so registering the
        // type does not compute it; only checking the proof does.
        writeln!(
            s,
            "fn p{i}(u: Nat) -> Eq(Nat, mul(big(), add(big(), {extra})), mul(add(big(), {extra}), big())) {{\n  refl(Nat, mul(big(), add(big(), {extra})))\n}}\n"
        )
        .expect("write");
    }
    s
}

#[test]
fn warm_run_is_faster_than_cold() {
    let decls = parse(&program(300));
    let dir = TempDir::new("timing");
    let t = Instant::now();
    let mut plain = CachedEnv::new(None);
    let plain_out = run(&mut plain, &decls);
    let none = t.elapsed();
    let expected = describe_all(&plain_out);
    let t = Instant::now();
    let mut cold = cached(dir.path());
    let cold_out = run(&mut cold, &decls);
    let cold_t = t.elapsed();
    let c = describe_all(&cold_out);
    let t = Instant::now();
    let mut warm = cached(dir.path());
    let warm_out = run(&mut warm, &decls);
    let warm_t = t.elapsed();
    let w = describe_all(&warm_out);
    assert!(expected.iter().all(|r| r.starts_with("ok")));
    assert_eq!(c, expected);
    assert_eq!(w, expected);
    assert_eq!((warm.reused(), warm.checked()), (decls.len(), 0));
    eprintln!(
        "{} declarations: no cache {:?}, cold cache {:?}, warm cache {:?} ({:.1}x faster than cold)",
        decls.len(),
        none,
        cold_t,
        warm_t,
        cold_t.as_secs_f64() / warm_t.as_secs_f64().max(1e-9)
    );
}
