//! The hashes of `std/table/key.vow` with the secret of the process (docs/LIBRARY.md):
//! what they compute on every target, against models in Rust; that keys made to collide for a
//! secret that is known cost no more than other keys under the one the process drew; and that
//! keys with a structure, which programs use, spread over the index as well as random ones.

mod common;

use common::*;
use vow_backend::{Exit, Interpreter, DEFAULT_SECRET};

const VEC: &str = "std/vec.vow";
const OPTION: &str = "std/option.vow";
const KEY: &str = "std/table/key.vow";
const TABLE: &str = "std/table.vow";
const INTMAP: &str = "std/intmap.vow";

fn shr(x: i64, n: u32) -> i64 {
    ((x as u64) >> n) as i64
}

/// `table.mix` of the library, with the words `s` of the secret.
fn mix(s: &[i64], x: i64) -> i64 {
    let a = x.wrapping_add(s[0]);
    let b = (a ^ shr(a, 32)).wrapping_mul(s[1] | 1);
    (b ^ shr(b, 32)).wrapping_mul(s[2] | 1)
}

fn round(v: &mut [u64; 4]) {
    v[0] = v[0].wrapping_add(v[1]);
    v[2] = v[2].wrapping_add(v[3]);
    v[1] = v[1].rotate_left(13) ^ v[0];
    v[3] = v[3].rotate_left(16) ^ v[2];
    v[0] = v[0].rotate_left(32).wrapping_add(v[3]);
    v[2] = v[2].wrapping_add(v[1]);
    v[1] = v[1].rotate_left(17) ^ v[2];
    v[3] = v[3].rotate_left(21) ^ v[0];
    v[2] = v[2].rotate_left(32);
}

/// SipHash-1-3 of `m` with the key `k0`, `k1` (Aumasson and Bernstein, with one round for each word
/// and three at the end), which `table.hash_str` is with words 3 and 4 of the secret.
fn sip13(k0: i64, k1: i64, m: &[u8]) -> i64 {
    let (k0, k1) = (k0 as u64, k1 as u64);
    let mut v = [k0 ^ 0x736f_6d65_7073_6575, k1 ^ 0x646f_7261_6e64_6f6d, k0 ^ 0x6c79_6765_6e65_7261, k1 ^ 0x7465_6462_7974_6573];
    let (words, rest) = m.as_chunks::<8>();
    let word = |v: &mut [u64; 4], w: u64| {
        v[3] ^= w;
        round(v);
        v[0] ^= w;
    };
    for c in words {
        word(&mut v, u64::from_le_bytes(*c));
    }
    let last = rest.iter().enumerate().fold((m.len() as u64 & 255) << 56, |l, (i, b)| l | u64::from(*b) << (8 * i));
    word(&mut v, last);
    v[2] ^= 0xff;
    (0..3).for_each(|_| round(&mut v));
    (v[0] ^ v[1] ^ v[2] ^ v[3]) as i64
}

/// The bytes of the strings of the tests: `n` of them, the `i`th `(7 i + 11 n + 3) mod 256`.
fn bytes(n: usize) -> Vec<u8> {
    (0..n).map(|i| ((7 * i + 11 * n + 3) & 255) as u8).collect()
}

/// `sip13` is SipHash-1-3: what Rust's `std::hash::DefaultHasher` (SipHasher13) gives with the key
/// 0, 0, for the bytes `7 i + 3`.
#[test]
fn the_model_is_siphash_1_3() {
    let known: [(usize, u64); 11] = [
        (0, 0xd1fb_a762_150c_532c),
        (1, 0x486b_0606_7755_d7c9),
        (7, 0x8a71_5eaa_f555_49aa),
        (8, 0x36c1_86f0_aa4c_dbeb),
        (9, 0x5176_191e_3d24_cbff),
        (15, 0x19ed_3f1b_38f7_e4e2),
        (16, 0xd1c9_4d62_751d_7b7b),
        (17, 0xbe51_61a7_2304_2d60),
        (63, 0x42ed_5c08_7e0b_fe5d),
        (64, 0x6513_4a36_595a_21fb),
        (300, 0x37ba_751d_a8b6_82e3),
    ];
    for (n, h) in known {
        let m: Vec<u8> = (0..n).map(|i| (i * 7 + 3) as u8).collect();
        assert_eq!(sip13(0, 0, &m) as u64, h, "{n} bytes");
        let mut d = std::hash::DefaultHasher::new();
        std::hash::Hasher::write(&mut d, &m);
        assert_eq!(std::hash::Hasher::finish(&d), h, "{n} bytes: Rust's default hasher has changed");
    }
}

/// Words 3 and 4 of the secret, then for each length from 0 to 40 the hash of a string of that
/// length and whether the same bytes give it in a string made otherwise: in a block that held
/// other bytes, by joining two halves, and as a copy.
const STRINGS: &str = r#"
proc build(s: Str, from: i64, to: i64, n: i64) -> Str {
  loop (i: i64 = from, s: Str = s) -> Str {
    if i < to { continue(i + 1, Str.push(s, i64.and(((7 * i) + (11 * n)) + 3, 255))) } else { break(s) }
  }
}
// A string of bytes 255 that is freed, so that the next one of its size may get its block.
proc junk(n: i64) -> Unit {
  let s = loop (i: i64 = 0, s: Str = "") -> Str { if i < n { continue(i + 1, Str.push(s, 255)) } else { break(s) } };
  Str.drop(s)
}
proc main() -> i64 {
  io.print_i64(table.secret3());
  io.print_i64(table.secret4());
  loop (n: i64 = 0) -> i64 {
    if n <= 40 {
      let a = build("", 0, n, n);
      let h = table.hash_str(a);
      io.print_i64(h);
      junk(n + 9);
      let b = build("", 0, n, n);
      let second = build("", i64.shr_u(n, 1), n, n);
      let c = Str.concat(build("", 0, i64.shr_u(n, 1), n), second);
      let d = Str.clone(a);
      let same = h == table.hash_str(b) && h == table.hash_str(c) && h == table.hash_str(d);
      io.print_i64(if same { 1 } else { 0 });
      Str.drop(a); Str.drop(b); Str.drop(c); Str.drop(d); Str.drop(second);
      continue(n + 1)
    } else { break(0) }
  }
}
"#;

fn numbers(out: &str) -> Vec<i64> {
    out.lines().map(|l| l.parse().expect("a number")).collect()
}

#[test]
fn the_hash_of_strings_is_siphash_1_3_on_every_target() {
    let mut keys = Vec::new();
    for (target, out) in outputs_all_files(&[VEC, OPTION, KEY, TABLE, STRINGS]) {
        let got = numbers(&out);
        let (k0, k1) = (got[0], got[1]);
        let want: Vec<i64> = [k0, k1].into_iter().chain((0..=40).flat_map(|n| [sip13(k0, k1, &bytes(n)), 1])).collect();
        assert_eq!(got, want, "{target}");
        keys.push((target, k0, k1));
    }
    // The interpreter's words are fixed; the others are drawn, each time.
    assert_eq!((keys[0].1, keys[0].2), (DEFAULT_SECRET[3], DEFAULT_SECRET[4]));
    for (t, k0, k1) in &keys[1..] {
        assert!(*k0 != DEFAULT_SECRET[3] && *k1 != DEFAULT_SECRET[4], "{t}");
    }
    assert_ne!(keys[2].1, keys[3].1, "two processes drew the same");
}

#[test]
fn the_hash_of_numbers_is_the_model_on_every_target() {
    let xs: [i64; 8] = [0, 1, -1, i64::MIN, i64::MAX, 1 << 32, 0x7f12_3456_7890, -0x0123_4567_89ab_cdef];
    let prints: String = xs.iter().map(|x| format!("io.print_i64(table.mix({x}));\n")).collect();
    let src = format!("proc main() -> i64 {{\n io.print_i64(table.secret0()); io.print_i64(table.secret1()); io.print_i64(table.secret2());\n{prints} 0\n}}\n");
    for (target, out) in outputs_all_files(&[VEC, OPTION, KEY, TABLE, &src]) {
        let got = numbers(&out);
        let want: Vec<i64> = got[..3].iter().copied().chain(xs.iter().map(|x| mix(&got[..3], *x))).collect();
        assert_eq!(got, want, "{target}");
    }
}

/// Keys whose hashes under the secret `G` (the interpreter's words, written into the program as an
/// attacker who knew them would) have the same high half, so that they start their searches at the
/// same slot of every index: `table.mix` is undone with the inverses of its odd factors. `mode` 0
/// gives keys whose hashes under `G` are spread instead, with as much work. The program puts `n`
/// keys into a map, looks each up, and prints how many it found.
fn flood(n: i64, mode: i64) -> String {
    let [g0, g1, g2, ..] = DEFAULT_SECRET;
    format!(
        r#"
fn better(a: i64, x: i64) -> i64 {{ x * (2 - (a * x)) }}
fn inverse(a: i64) -> i64 {{ better(a, better(a, better(a, better(a, better(a, a))))) }}
// `x ^ (x >>> 32)` is its own inverse.
fn unmix(h: i64) -> i64 {{
  let f = h * inverse(i64.or({g2}, 1));
  let b = i64.xor(f, i64.shr_u(f, 32)) * inverse(i64.or({g1}, 1));
  i64.xor(b, i64.shr_u(b, 32)) - {g0}
}}
fn key(j: i64) -> i64 {{ if {mode} == 0 {{ unmix(j * -7046029254386353131) }} else {{ unmix(i64.or(305419896 * 4294967296, j)) }} }}
proc main() -> i64 {{
  let m = loop (j: i64 = 0, m: intmap.Map(i64) = intmap.new(i64)) -> intmap.Map(i64) {{
    if j < {n} {{ continue(j + 1, intmap.set(i64, m, key(j), j)) }} else {{ break(m) }}
  }};
  let found = loop (j: i64 = 0, found: i64 = 0) -> i64 {{
    if j < {n} {{ continue(j + 1, if intmap.get(i64, m, key(j), -1) == j {{ found + 1 }} else {{ found }}) }} else {{ break(found) }}
  }};
  io.print_i64(found);
  intmap.free(i64, m, fn(x: i64) => Unit.unit);
  0
}}
"#
    )
}

/// The steps the interpreter takes for `flood(n, mode)` with the secret `words`.
fn steps(n: i64, mode: i64, words: [i64; 5]) -> u64 {
    let src = flood(n, mode);
    let env = check_files(&[VEC, OPTION, KEY, TABLE, INTMAP, &src]).unwrap_or_else(|d| panic!("{d:#?}"));
    let p = vow_lower::lower(&env).unwrap_or_else(|d| panic!("{d:#?}"));
    let mut it = Interpreter::new(&p).expect("valid");
    let fuel = 1 << 40;
    it.set_fuel(fuel);
    it.set_secret(words);
    assert_eq!(it.run_main().expect("runs"), Exit::Return(0));
    assert_eq!(it.output(), format!("{n}\n").as_bytes());
    fuel - it.fuel()
}

#[test]
fn keys_made_for_a_known_secret_cost_what_other_keys_cost() {
    let n = 1500;
    let other = [0x0bad_5eed_1234_5678, -0x3c6e_f372_fe94_f82b, 0x5851_f42d_4c95_7f2d, 7, 9];
    let plain = steps(n, 0, other);
    let flooded = steps(n, 1, other);
    // The keys do what they are made for under the secret they were made for: the test has teeth.
    let known = steps(n, 1, DEFAULT_SECRET);
    let spread = steps(n, 0, DEFAULT_SECRET);
    eprintln!("{n} keys: {known} steps made for the secret, {spread} spread; under another {flooded} and {plain}");
    assert!(known > 20 * spread, "{known} steps under the known secret, {spread} for spread keys");
    assert!(flooded * 100 < plain * 110, "{flooded} steps under another secret, {plain} for spread keys");
}

/// 100,000 keys made for the interpreter's secret, natively: before the secret, 100,000 keys made
/// for the fixed hash took 16 seconds.
#[test]
fn keys_made_for_a_known_secret_are_fast_natively() {
    let src = flood(100_000, 1);
    let env = check_files(&[VEC, OPTION, KEY, TABLE, INTMAP, &src]).unwrap_or_else(|d| panic!("{d:#?}"));
    let here = vow_lower::lower_for(&env, host()).unwrap_or_else(|d| panic!("{d:#?}"));
    let start = std::time::Instant::now();
    let o = native_with(&here, &vow_backend::Options::default());
    let took = start.elapsed();
    eprintln!("100000 keys made for the interpreter's secret: {took:?} natively");
    assert_eq!(o.output, b"100000\n");
    assert!(took < std::time::Duration::from_secs(3), "{took:?}");
}

// ----- Keys with a structure, under many secrets -----

/// splitmix64: the secrets, and the homes of a random function to compare with.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

/// Linear probing as the index does it: the home of a hash `h` is `(h >>> 32) & (cap - 1)` and the
/// index is the smallest power of two that is at least 4/3 of the keys. The mean number of slots a
/// search for a key that is there looks at, the most, and the pairs of keys with the same high half.
fn probes(hashes: &[i64]) -> (f64, usize, usize) {
    let cap = (hashes.len() * 4).div_ceil(3).next_power_of_two();
    let mut slots = vec![false; cap];
    let (mut total, mut most) = (0, 0);
    for h in hashes {
        let mut i = (shr(*h, 32) as usize) & (cap - 1);
        let mut n = 1;
        while slots[i] {
            i = (i + 1) & (cap - 1);
            n += 1;
        }
        slots[i] = true;
        total += n;
        most = most.max(n);
    }
    let mut tags: Vec<i64> = hashes.iter().map(|h| shr(*h, 32)).collect();
    tags.sort_unstable();
    let same = tags.windows(2).filter(|w| w[0] == w[1]).count();
    (total as f64 / hashes.len() as f64, most, same)
}

const SECRETS: usize = 64;

/// For each family of keys, under `SECRETS` secrets: the mean of the mean searches is within 6% of
/// a random function's, no secret makes one worse than 1.5 times the worst of the random function,
/// the longest search stays below 3 times the random function's longest, and the high halves are
/// as rarely equal as a random function's.
fn spread<K: Ord + Clone>(families: &[(&str, Vec<K>)], hash: impl Fn(&[i64; 5], &K) -> i64) {
    let mut rng = Rng(0x5eed);
    let secrets: Vec<[i64; 5]> = (0..SECRETS).map(|_| std::array::from_fn(|_| rng.next() as i64)).collect();
    for (name, keys) in families {
        // A key once, as in a map.
        let mut keys = keys.clone();
        keys.sort_unstable();
        keys.dedup();
        let random: Vec<(f64, usize, usize)> =
            (0..SECRETS).map(|_| probes(&keys.iter().map(|_| rng.next() as i64).collect::<Vec<_>>())).collect();
        let got: Vec<(f64, usize, usize)> = secrets.iter().map(|s| probes(&keys.iter().map(|k| hash(s, k)).collect::<Vec<_>>())).collect();
        let mean = |v: &[(f64, usize, usize)]| v.iter().map(|x| x.0).sum::<f64>() / v.len() as f64;
        let worst = |v: &[(f64, usize, usize)]| v.iter().map(|x| x.0).fold(0.0, f64::max);
        let longest = |v: &[(f64, usize, usize)]| v.iter().map(|x| x.1).max().unwrap();
        let same = |v: &[(f64, usize, usize)]| v.iter().map(|x| x.2).sum::<usize>();
        let (m, r) = (mean(&got), mean(&random));
        assert!(m < r * 1.06, "{name}: {m:.3} slots per search, a random function {r:.3}");
        assert!(worst(&got) < worst(&random) * 1.5, "{name}: {:.3} under one secret, a random function {:.3}", worst(&got), worst(&random));
        assert!(longest(&got) < 3 * longest(&random), "{name}: {} slots at most, a random function {}", longest(&got), longest(&random));
        assert!(
            same(&got) <= same(&random) + 4,
            "{name}: {} pairs with the same high half, a random function {}",
            same(&got),
            same(&random)
        );
    }
}

#[test]
fn numbers_with_a_structure_spread_as_random_ones() {
    let n = 3000i64;
    let mut families: Vec<(String, Vec<i64>)> = vec![
        ("0, 1, 2, ..".into(), (0..n).collect()),
        ("-1500 to 1500".into(), (-n / 2..n / 2).collect()),
        ("pointers to blocks of 16".into(), (0..n).map(|i| 0x7f3a_4c00_0000 + 16 * i).collect()),
        ("pointers to blocks of 48".into(), (0..n).map(|i| 0x5555_5555_4000 + 48 * i).collect()),
        ("pages".into(), (0..n).map(|i| 0x7ffd_0000_0000 + 4096 * i).collect()),
        ("a grid of high and low halves".into(), (0..n).map(|i| (i % 64) << 32 | (i / 64)).collect()),
        ("a grid of millions".into(), (0..n).map(|i| (i % 55) * 1_000_000 + i / 55).collect()),
        ("floats 0, 1, 2, ..".into(), (0..n).map(|i| (i as f64).to_bits() as i64).collect()),
        ("floats 0, 0.001, ..".into(), (0..n).map(|i| (i as f64 / 1000.0).to_bits() as i64).collect()),
        ("repeated bytes".into(), (0..n).map(|i| (i % 256).wrapping_mul(0x0101_0101_0101_0101) ^ (i / 256) << 56).collect()),
        ("times 10^9 + 7".into(), (0..n).map(|i| i * 1_000_000_007).collect()),
        ("times the golden ratio".into(), (0..n).map(|i| i.wrapping_mul(-7046029254386353131)).collect()),
        ("the same in both halves".into(), (0..n).map(|i| i << 32 | i).collect()),
        ("times 2^32 + 1".into(), (0..n).map(|i| i.wrapping_mul(0x1_0000_0001)).collect()),
        ("n and 7 n in the halves".into(), (0..n).map(|i| i << 32 | (7 * i)).collect()),
        ("n and -n in the halves".into(), (0..n).map(|i| i << 32 | (-i & 0xffff_ffff)).collect()),
        ("the same in four quarters".into(), (0..n).map(|i| i.wrapping_mul(0x0001_0001_0001_0001)).collect()),
        ("a grid in three places".into(), (0..n).map(|i| (i % 16) << 48 | ((i / 16) % 16) << 24 | (i / 256)).collect()),
    ];
    for k in [1, 3, 4, 8, 12, 16, 20, 24, 31, 32, 33, 40, 48, 52] {
        families.push((format!("multiples of 2^{k}"), (0..n).map(|i| i << k).collect()));
        families.push((format!("multiples of 2^{k} plus 1"), (0..n).map(|i| (i << k) | 1).collect()));
    }
    let families: Vec<(&str, Vec<i64>)> = families.iter().map(|(a, b)| (a.as_str(), b.clone())).collect();
    spread(&families, |s, x| mix(s, *x));
}

#[test]
fn strings_with_a_structure_spread_as_random_ones() {
    let n = 3000usize;
    let text = |v: Vec<String>| v.into_iter().map(String::into_bytes).collect::<Vec<_>>();
    let families: Vec<(&str, Vec<Vec<u8>>)> = vec![
        ("decimal numbers", text((0..n).map(|i| i.to_string()).collect())),
        ("key0, key1, ..", text((0..n).map(|i| format!("key{i}")).collect())),
        ("a long prefix and a number", text((0..n).map(|i| format!("/api/v2/users/0000000000000000/items/{i}")).collect())),
        ("two bytes", (0..n).map(|i| vec![(i & 255) as u8, (i >> 8) as u8]).collect()),
        ("one or two bytes", (0..n).map(|i| if i < 256 { vec![i as u8] } else { vec![(i & 255) as u8, (i >> 8) as u8] }).collect()),
        ("zeros of each length", (0..600).map(|i| vec![0; i]).collect()),
        (
            "one byte different",
            (0..n)
                .map(|i| {
                    let mut v = vec![b'a'; 16];
                    v[i % 16] = (i / 16) as u8;
                    v
                })
                .collect(),
        ),
        (
            "eight bytes, one bit each",
            (0..n)
                .map(|i| {
                    let mut v = vec![0u8; 8 + i / 64];
                    v[(i % 64) / 8] = 1 << (i % 8);
                    v
                })
                .collect(),
        ),
        ("words of a text", text((0..n).map(|i| format!("{}{}", ["the", "of", "and", "a", "to", "in"][i % 6], i / 6)).collect())),
    ];
    spread(&families, |s, k| sip13(s[3], s[4], k));
}
