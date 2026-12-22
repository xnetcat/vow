//! Test 1: every declaration the kernel accepts in the real programs (standard library,
//! examples, syntax fixtures, CLI test programs, and the programs embedded in the kernel,
//! lowering, CLI and cache tests) is accepted by the rechecker.

mod common;

use common::*;
use vow_recheck::Rechecker;

#[test]
fn rechecker_accepts_everything_the_kernel_accepts() {
    // On one big stack, so the kernel does not start a thread per declaration.
    let (programs, agreed, failures) = vow_kernel::with_big_stack(|| {
        let std = elaborate(&Program { name: "std".into(), sources: Vec::new(), retry: true }).expect("std parses");
        assert_eq!(std.kernel_rejected, 0, "the kernel rejects the standard library");
        let mut base = Rechecker::new();
        let mut failures = Vec::new();
        for d in &std.decls {
            if let Err(e) = base.add(d) {
                failures.push(format!("std: `{}`: {e:?}", d.name()));
            }
        }
        let n_std = std.decls.len();
        let (mut programs, mut agreed) = (1usize, n_std);
        for p in corpus().into_iter().skip(1) {
            let Some(e) = elaborate(&p) else { continue };
            if e.decls.len() <= n_std {
                continue;
            }
            programs += 1;
            let mut rc = base.clone();
            for d in &e.decls[n_std..] {
                match rc.add(d) {
                    Ok(()) => agreed += 1,
                    Err(diags) => {
                        failures.push(format!("{}: `{}`: {:?}", p.name, d.name(), diags));
                        break;
                    }
                }
            }
        }
        (programs, agreed, failures)
    });
    eprintln!("agreement: {programs} programs, {agreed} declarations accepted by both");
    assert!(failures.is_empty(), "{} disagreements:\n{}", failures.len(), failures.join("\n"));
    assert!(agreed > 300, "too few declarations checked: {agreed}");
}
