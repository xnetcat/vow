//! Test 1, part 2: the kernel's own test programs (crates/kernel/tests), run unchanged
//! against the kernel, with every declaration the kernel accepts re-verified by the
//! rechecker. A disagreement fails the kernel test it occurs in.

#[path = "../../kernel/tests/common/mod.rs"]
mod kc;

mod common {
    pub use super::kc::*;

    use std::cell::RefCell;
    use std::collections::{HashMap, HashSet};

    use vow_core::Decl;
    use vow_kernel::Env;
    use vow_recheck::Rechecker;

    thread_local! {
        static SHADOW: RefCell<HashMap<usize, (Rechecker, HashSet<String>)>> = RefCell::new(HashMap::new());
    }

    /// The kernel's `ok`, then the rechecker on everything the kernel has accepted.
    pub fn ok(env: &mut Env, d: Decl) -> Decl {
        let e = super::kc::ok(env, d);
        recheck(env);
        e
    }

    /// Brings the rechecker for `env` up to date with every declaration `env` accepted.
    pub fn recheck(env: &Env) {
        if env.has_errors() {
            return; // a failed declaration's signature stays in the kernel; not comparable
        }
        let key = env as *const Env as usize;
        SHADOW.with(|s| {
            let mut s = s.borrow_mut();
            let fresh = || (Rechecker::new(), ["Bool", "Unit"].iter().map(|n| n.to_string()).collect::<HashSet<_>>());
            let entry = s.entry(key).or_insert_with(fresh);
            if entry.1.iter().any(|n| !env.is_checked(n)) {
                *entry = fresh(); // an earlier environment at the same address
            }
            let (rc, names) = entry;
            let mut last_err = Vec::new();
            loop {
                let mut progress = false;
                last_err.clear();
                for d in env.decls() {
                    if names.contains(&**d.name()) {
                        continue;
                    }
                    match rc.add(d) {
                        Ok(()) => {
                            names.insert(d.name().to_string());
                            progress = true;
                        }
                        Err(e) => last_err.push(format!("`{}`: {e:?}", d.name())),
                    }
                }
                if !progress {
                    break;
                }
            }
            assert!(last_err.is_empty(), "RECHECK DISAGREEMENT: kernel accepted, rechecker rejected:\n{}", last_err.join("\n"));
            KERNEL_SUITE_AGREED.with(|c| c.set(c.get() + 1));
            if std::env::var_os("RECHECK_TRACE").is_some() {
                eprintln!("RECHECKED {} declarations", names.len());
            }
        });
    }

    thread_local! {
        pub static KERNEL_SUITE_AGREED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }
}

macro_rules! kernel_tests {
    ($($m:ident = $f:literal;)*) => {$(
        #[allow(unused_imports, dead_code, clippy::all)]
        mod $m {
            use super::common;
            include!(concat!(env!("OUT_DIR"), "/", $f));
        }
    )*};
}

kernel_tests! {
    positive = "positive.rs";
    v1 = "v1.rs";
    with_solver = "with_solver.rs";
    infer_match = "infer_match.rs";
    negative = "negative.rs";
    attacks = "attacks.rs";
}
