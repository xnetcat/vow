//! A cache in one text, for a compiler without a disk: it is as good as the directory it was made from.

mod common;

use std::collections::BTreeSet;

use vow_cache::{Cache, CachedEnv};
use vow_core::{Decl, Diag};
use vow_syntax::{parse_file_partly, Globals, ParseOptions};

const FIRST: &str = "fn pos(n: i64, ghost h: Eq(Bool, 0 < n, true)) -> i64 { n }\nfn two() -> i64 { pos(2) }\n";
const MORE: &str = "fn three(n: i64) -> i64 { if two() < n { pos(n) } else { 1 } }\n";

fn check(cache: &Cache, src: &str) -> (Vec<Result<Decl, Vec<Diag>>>, CachedEnv) {
    let mut globals = Globals::with_builtins();
    let decls = parse_file_partly(&mut globals, 0, src, &ParseOptions::default(), &mut Vec::new(), &mut Vec::new()).0;
    let mut env = CachedEnv::with_recheck(Some(cache.clone()));
    (decls.iter().map(|d| env.check_decl(d)).collect(), env)
}

#[test]
fn packed_entries_are_used_as_those_of_the_directory() {
    let dir = common::TempDir::new("packed");
    let cache = Cache::open(dir.path()).expect("a cache");
    let mut packed = BTreeSet::new();
    let (_, env) = check(&cache, FIRST);
    assert_eq!((env.reused(), env.checked()), (0, 2));
    let first = cache.pack(&mut packed).expect("a pack");
    let all = format!("{FIRST}{MORE}");
    let (want, _) = check(&cache, &all);
    let second = cache.pack(&mut packed).expect("a pack");
    assert_eq!(packed.len(), 3);
    assert!(second.len() < first.len(), "only what is new");

    // Clones share what is added, also later.
    let ours = Cache::packed();
    let clone = ours.clone();
    assert_eq!(check(&clone, &all).1.reused(), 0);
    ours.add(first.clone()).expect("the first pack");
    let (got, env) = check(&clone, &all);
    assert_eq!((format!("{got:?}"), env.reused(), env.checked(), env.rechecked()), (format!("{want:?}"), 2, 1, 1));
    // What was checked is not kept: nothing writes to a pack.
    assert_eq!(check(&clone, &all).1.reused(), 2);
    ours.add(second).expect("the second pack");
    let (got, env) = check(&clone, &all);
    assert_eq!((format!("{got:?}"), env.reused(), env.checked()), (format!("{want:?}"), 3, 0));

    // A declaration that is another one is checked, and so is what depends on what it says.
    let (got, env) = check(&clone, &all.replace("0 < n, true", "2 < n, true"));
    assert_eq!(env.reused(), 0);
    assert!(got[0].is_ok() && got[1].is_err(), "{got:?}");

    assert!(cache.add(first.clone()).is_err(), "a directory takes no pack");
    assert!(ours.add(first[..first.len() - 1].to_vec()).is_err());
}

/// An entry that somebody damaged gets into no pack.
#[test]
fn only_intact_entries_are_packed() {
    let dir = common::TempDir::new("packed-damaged");
    let cache = Cache::open(dir.path()).expect("a cache");
    check(&cache, FIRST);
    let entry = std::fs::read_dir(cache.entries_dir()).expect("the entries").next().expect("one").expect("a file").path();
    let mut bytes = std::fs::read(&entry).expect("the entry");
    *bytes.last_mut().expect("it has bytes") ^= 1;
    std::fs::write(&entry, bytes).expect("written");
    let error = cache.pack(&mut BTreeSet::new()).expect_err("it is damaged");
    assert!(error.to_string().contains("is not an intact entry"), "{error}");
}
