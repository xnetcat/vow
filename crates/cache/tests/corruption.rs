//! Damaged, misplaced or unwritable cache contents are misses: they never panic and never
//! change what checking returns.

mod common;
use common::*;

use std::fs;
use std::path::PathBuf;

use vow_cache::{testing, Cache, CachedEnv};
use vow_core::{Decl, FnDecl, Span, Term};

const SRC: &str = include_str!("../../syntax/tests/fixtures/nat.vow");

/// The cache key of every declaration, in order.
fn keys(decls: &[Decl]) -> Vec<[u8; 32]> {
    let dir = TempDir::new("keys");
    let mut env = cached(dir.path());
    decls
        .iter()
        .map(|d| {
            let k = env.key_for(d).expect("key");
            env.check_decl(d).expect("checks");
            k
        })
        .collect()
}

struct Setup {
    dir: TempDir,
    decls: Vec<Decl>,
    keys: Vec<[u8; 32]>,
    expected: Vec<String>,
}

impl Setup {
    fn new() -> Setup {
        let dir = TempDir::new("corrupt");
        let decls = parse(SRC);
        let keys = keys(&decls);
        let expected = describe_all(&run(&mut CachedEnv::new(None), &decls));
        let mut cold = cached(dir.path());
        assert_eq!(describe_all(&run(&mut cold, &decls)), expected);
        Setup { dir, decls, keys, expected }
    }

    fn cache(&self) -> Cache {
        open(self.dir.path())
    }

    fn index(&self, name: &str) -> usize {
        self.decls.iter().position(|d| &**d.name() == name).expect("declaration")
    }

    fn path(&self, i: usize) -> PathBuf {
        self.cache().entries_dir().join(testing::entry_file_name(&self.keys[i]))
    }

    /// A warm run after damaging the entry of `name` with `damage`: identical results,
    /// exactly that declaration checked, and the entry repaired for the next run.
    fn damaged(&self, name: &str, damage: impl FnOnce(&PathBuf)) {
        let i = self.index(name);
        let p = self.path(i);
        damage(&p);
        let mut warm = cached(self.dir.path());
        assert_eq!(describe_all(&run(&mut warm, &self.decls)), self.expected, "{name}");
        assert_eq!((warm.reused(), warm.checked()), (self.decls.len() - 1, 1), "{name}: one miss");
        let mut again = cached(self.dir.path());
        assert_eq!(describe_all(&run(&mut again, &self.decls)), self.expected);
        assert_eq!(again.checked(), 0, "{name}: the entry was rewritten");
        assert_eq!(tmp_count(&self.cache()), 0);
    }
}

fn edit(p: &PathBuf, f: impl FnOnce(&mut Vec<u8>)) {
    let mut b = fs::read(p).expect("entry exists");
    f(&mut b);
    fs::write(p, b).expect("write");
}

#[test]
fn truncated_file() {
    Setup::new().damaged("add", |p| edit(p, |b| b.truncate(b.len() / 2)));
}

#[test]
fn flipped_payload_byte() {
    Setup::new().damaged("add", |p| edit(p, |b| b[50] ^= 0x10));
}

#[test]
fn flipped_checksum_byte() {
    Setup::new().damaged("add_zero", |p| edit(p, |b| *b.last_mut().expect("nonempty") ^= 1));
}

#[test]
fn wrong_magic() {
    Setup::new().damaged("Nat", |p| edit(p, |b| b[0] = b'X'));
}

#[test]
fn empty_file() {
    Setup::new().damaged("three", |p| fs::write(p, b"").expect("write"));
}

#[test]
fn valid_checksum_but_undecodable_payload() {
    let s = Setup::new();
    let key = s.keys[s.index("add")];
    s.damaged("add", |p| fs::write(p, testing::encode_entry_raw(&key, b"\x01\x00garbage")).expect("write"));
}

/// An intact entry that `assume_decl` refuses: `add` with a hole for a body.
#[test]
fn entry_refused_by_assume_decl() {
    let s = Setup::new();
    let i = s.index("add");
    let key = s.keys[i];
    let Decl::Fn(f) = &s.decls[i] else { panic!("fn") };
    let bad = Decl::Fn(FnDecl { body: std::rc::Rc::new(Term::Hole { span: Span::NONE }), ..f.clone() });
    s.damaged("add", |p| fs::write(p, testing::encode_entry(&key, &bad)).expect("write"));
}

/// An intact entry for `three` copied under `add`'s file name. The key is inside the
/// checksummed payload, so the loader sees the mismatch: a miss.
#[test]
fn valid_entry_under_another_key() {
    let s = Setup::new();
    let from = s.path(s.index("three"));
    s.damaged("add", |p| {
        fs::copy(&from, p).expect("copy");
    });
    // Even re-wrapped under `add`'s key, `three` is refused: the name does not match.
    let i = s.index("add");
    let mut env = CachedEnv::new(None);
    let mut three = None;
    for d in &s.decls {
        let r = env.check_decl(d).expect("checks");
        if &**d.name() == "three" {
            three = Some(r);
        }
    }
    let key = s.keys[i];
    s.damaged("add", |p| fs::write(p, testing::encode_entry(&key, &three.expect("three"))).expect("write"));
}

#[test]
fn directory_where_the_file_should_be() {
    let s = Setup::new();
    let i = s.index("add");
    let p = s.path(i);
    fs::remove_file(&p).expect("remove");
    fs::create_dir(&p).expect("mkdir");
    for _ in 0..2 {
        let mut warm = cached(s.dir.path());
        assert_eq!(describe_all(&run(&mut warm, &s.decls)), s.expected);
        assert_eq!((warm.reused(), warm.checked()), (s.decls.len() - 1, 1), "still a miss: cannot be replaced");
        assert!(p.is_dir());
        assert_eq!(tmp_count(&s.cache()), 0, "no temporary left behind");
    }
}

#[cfg(unix)]
#[test]
fn unwritable_cache_directory() {
    use std::os::unix::fs::PermissionsExt;
    let dir = TempDir::new("readonly");
    let decls = parse(SRC);
    let expected = describe_all(&run(&mut CachedEnv::new(None), &decls));
    let cache = open(dir.path());
    let set = |mode| fs::set_permissions(cache.entries_dir(), fs::Permissions::from_mode(mode)).expect("chmod");
    set(0o555);
    // Root ignores permissions; then there is nothing to test.
    let probe = cache.entries_dir().join("probe");
    if fs::write(&probe, b"").is_ok() {
        let _ = fs::remove_file(&probe);
        set(0o755);
        eprintln!("skipped: the directory is writable despite its mode");
        return;
    }
    for _ in 0..2 {
        let mut env = CachedEnv::new(Some(cache.clone()));
        assert_eq!(describe_all(&run(&mut env, &decls)), expected);
        assert_eq!((env.reused(), env.checked()), (0, decls.len()));
    }
    assert_eq!(entry_count(&cache) + tmp_count(&cache), 0);
    // Opening a cache whose format directory cannot be created is an error to report.
    let sub = dir.path().join("sub");
    fs::create_dir(&sub).expect("mkdir");
    fs::set_permissions(&sub, fs::Permissions::from_mode(0o555)).expect("chmod");
    assert!(Cache::open(&sub).is_err());
    fs::set_permissions(&sub, fs::Permissions::from_mode(0o755)).expect("chmod");
    set(0o755);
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
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
}

fn mutate(rng: &mut Rng, b: &mut Vec<u8>) {
    for _ in 0..1 + rng.below(4) {
        let n = b.len();
        match rng.below(7) {
            0 if n > 0 => {
                let i = rng.below(n);
                b[i] ^= 1 << rng.below(8);
            }
            1 if n > 0 => {
                let i = rng.below(n);
                b[i] = [0, 1, 2, 3, 0xff, 0x7f, 12, 11][rng.below(8)];
            }
            2 => b.truncate(rng.below(n + 1)),
            3 => {
                let i = rng.below(n + 1);
                b.insert(i, rng.next() as u8);
            }
            4 if n > 0 => {
                let i = rng.below(n);
                b.remove(i);
            }
            5 if n > 4 => {
                // A length field blown up.
                let i = rng.below(n - 4);
                b[i..i + 4].copy_from_slice(&[0xff, 0xff, 0xff, rng.next() as u8]);
            }
            _ if n > 0 => {
                let (i, j) = (rng.below(n), rng.below(n));
                let (lo, hi) = (i.min(j), i.max(j));
                let chunk = b[lo..hi].to_vec();
                b.splice(lo..lo, chunk);
            }
            _ => {}
        }
    }
}

/// Thousands of mutated entry files through the loader: raw mutations (which the
/// checksum catches) and mutations of the payload re-wrapped with a valid checksum (which
/// reach the deserialiser). Then a few hundred through the full path, file and all.
#[test]
fn fuzz_mutated_entries() {
    let s = Setup::new();
    let cache = s.cache();
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    let mut decoded = 0;
    for round in 0..4000 {
        let i = rng.below(s.decls.len());
        let key = s.keys[i];
        let file = fs::read(s.path(i)).expect("entry");
        let base = s.decls[i].span();
        let bytes = if round % 2 == 0 {
            let mut f = file.clone();
            mutate(&mut rng, &mut f);
            f
        } else {
            // Strip magic, key and checksum, mutate the declaration, wrap it again.
            let mut payload = file[8 + 32..file.len() - 32].to_vec();
            mutate(&mut rng, &mut payload);
            testing::encode_entry_raw(&key, &payload)
        };
        if testing::decode_entry(&bytes, &key, base).is_some() {
            decoded += 1;
        }
        if round % 2 == 0 && bytes != file {
            assert!(testing::decode_entry(&bytes, &key, base).is_none(), "the checksum catches raw damage");
        }
    }
    eprintln!("{decoded} of 2000 re-checksummed mutations still decoded");
    // Full path: damage one entry on disk, run, compare. Raw damage must not change the
    // result; re-checksummed damage is believed if it decodes and is accepted (the cache
    // is trusted), so there only the absence of panics is checked.
    for round in 0..300 {
        let i = rng.below(s.decls.len());
        let p = s.path(i);
        let good = fs::read(&p).expect("entry");
        let raw = round % 2 == 0;
        let bytes = if raw {
            let mut f = good.clone();
            mutate(&mut rng, &mut f);
            f
        } else {
            let mut payload = good[8 + 32..good.len() - 32].to_vec();
            mutate(&mut rng, &mut payload);
            testing::encode_entry_raw(&s.keys[i], &payload)
        };
        fs::write(&p, &bytes).expect("write");
        let mut env = CachedEnv::new(Some(cache.clone()));
        let got = describe_all(&run(&mut env, &s.decls));
        if raw {
            assert_eq!(got, s.expected);
        }
        fs::write(&p, &good).expect("restore");
    }
    assert_eq!(tmp_count(&cache), 0);
}
