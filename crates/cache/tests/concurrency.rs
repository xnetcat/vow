//! Several environments, and several threads, sharing one cache directory.

mod common;
use common::*;

use std::sync::{Arc, Barrier};

use vow_cache::CachedEnv;

#[test]
fn two_envs_interleaved_on_one_directory() {
    for (name, src) in FIXTURES {
        let dir = TempDir::new("inter");
        let decls = parse(src);
        let expected = describe_all(&run(&mut CachedEnv::new(None), &decls));
        let mut a = cached(dir.path());
        let mut b = cached(dir.path());
        let (mut ra, mut rb) = (Vec::new(), Vec::new());
        for d in &decls {
            ra.push(a.check_decl(d));
            rb.push(b.check_decl(d));
        }
        assert_eq!(describe_all(&ra), expected, "{name}");
        assert_eq!(describe_all(&rb), expected, "{name}");
        assert_eq!(a.reused(), 0, "{name}: `a` always goes first");
        assert_eq!(b.reused() + a.checked(), decls.len() + b.reused(), "{name}");
        let ok = expected.iter().filter(|r| r.starts_with("ok")).count();
        assert!(b.reused() > 0 && b.reused() <= ok, "{name}: `b` reuses what `a` stored");
        assert_eq!(tmp_count(&open(dir.path())), 0);
    }
}

#[test]
fn threads_writing_the_same_keys() {
    let dir = TempDir::new("threads");
    let path = dir.path().to_path_buf();
    let expected: Vec<Vec<String>> =
        FIXTURES.iter().map(|(_, src)| describe_all(&run(&mut CachedEnv::new(None), &parse(src)))).collect();
    let threads = 8;
    let barrier = Arc::new(Barrier::new(threads));
    let handles: Vec<_> = (0..threads)
        .map(|t| {
            let (path, barrier) = (path.clone(), barrier.clone());
            std::thread::spawn(move || {
                barrier.wait();
                // Each thread starts at a different fixture so writes race on every key.
                (0..FIXTURES.len())
                    .map(|i| {
                        let k = (i + t) % FIXTURES.len();
                        let mut env = cached(&path);
                        (k, describe_all(&run(&mut env, &parse(FIXTURES[k].1))))
                    })
                    .collect::<Vec<_>>()
            })
        })
        .collect();
    for h in handles {
        for (k, got) in h.join().expect("thread") {
            assert_eq!(got, expected[k], "{}", FIXTURES[k].0);
        }
    }
    let cache = open(&path);
    assert_eq!(tmp_count(&cache), 0, "no temporaries left");
    // Every entry is intact: a final run reuses everything reusable and agrees.
    for (k, (name, src)) in FIXTURES.iter().enumerate() {
        let mut env = cached(&path);
        assert_eq!(describe_all(&run(&mut env, &parse(src))), expected[k], "{name}");
        let failed = expected[k].iter().filter(|r| r.starts_with("err")).count();
        if failed == 0 {
            assert_eq!(env.checked(), 0, "{name}");
        }
    }
}
