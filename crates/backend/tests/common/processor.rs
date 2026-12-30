//! What the processor of this machine has, asked in another way than the programs ask (`crypt/x86.rs` and `crypt/a64.rs` in the backend): of the
//! standard library of Rust on x86-64, and of the text of the kernel on ARM64.

use vow_backend::{Options, Vectors};
use vow_ir::processor::{AES, FOLD, SHA1, SHA256, SHA512, SHUFFLE};

/// The bits of `vow_ir::processor` that a program built here with these options has to see.
pub fn has(options: &Options) -> i64 {
    let vectors = options.optimize && !options.bounds_checks && !matches!(options.vectors, Vectors::Off | Vectors::Words);
    there(options.vectors == Vectors::Base)
        .iter()
        .filter(|(there, bit)| *there && (vectors || *bit != SHUFFLE))
        .fold(0, |all, (_, bit)| all | bit)
}

/// `short`: only with vectors of 16 bytes.
#[cfg(target_arch = "x86_64")]
fn there(short: bool) -> [(bool, i64); 6] {
    use std::is_x86_feature_detected as has;
    let some = has!("pclmulqdq") && has!("ssse3") && has!("sse4.1");
    [
        (some, FOLD),
        (some && has!("aes"), AES),
        (some && has!("sha"), SHA1),
        (some && has!("sha"), SHA256),
        (some && has!("avx2") && has!("bmi2"), SHA512),
        (has!("avx2") && !short, SHUFFLE),
    ]
}

/// Every Mac with an ARM64 processor has all of them.
#[cfg(target_arch = "aarch64")]
fn there(_short: bool) -> [(bool, i64); 6] {
    let text = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    let words: Vec<&str> = text.lines().find(|l| l.starts_with("Features")).unwrap_or_default().split_whitespace().collect();
    let has = |what| cfg!(not(target_os = "linux")) || words.contains(&what);
    [
        (has("pmull"), FOLD),
        (has("aes") && has("pmull"), AES),
        (has("sha1"), SHA1),
        (has("sha2"), SHA256),
        (has("sha512"), SHA512),
        (true, SHUFFLE),
    ]
}
