//! Computes a fingerprint of the whole compiler: the sources of all its crates, the standard
//! library, the scripts for browsers and the documents that `vow guide` prints. `vow test` remembers results under it (`remember.rs`), so that a changed compiler runs
//! every test again.

use std::fs;
use std::path::{Path, PathBuf};

fn files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        panic!("cannot read {}", dir.display());
    };
    for entry in entries {
        let path = entry.expect("directory entry").path();
        if path.is_dir() {
            files(&path, out);
        } else {
            out.push(path);
        }
    }
}

/// 64-bit FNV-1a. This identifies a source version; it is not a security boundary.
fn fnv1a(hash: &mut u64, bytes: &[u8]) {
    for b in bytes {
        *hash ^= u64::from(*b);
        *hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
}

fn main() {
    let manifest = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let root = manifest.join("../..");
    let mut crates: Vec<PathBuf> = fs::read_dir(root.join("crates")).expect("crates").map(|e| e.expect("directory entry").path()).collect();
    crates.sort();
    let mut roots: Vec<PathBuf> = crates.iter().map(|c| c.join("src")).filter(|d| d.is_dir()).collect();
    roots.extend([root.join("std"), root.join("web"), root.join("docs")]);
    // How the crates are compiled: checks of overflow, for one.
    let mut all = vec![root.join("Cargo.toml"), manifest.join("build.rs")];
    for dir in &roots {
        println!("cargo:rerun-if-changed={}", dir.display());
        files(dir, &mut all);
    }
    for file in &all[..2] {
        println!("cargo:rerun-if-changed={}", file.display());
    }
    all.sort();
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for file in all {
        let rel = file.strip_prefix(&root).unwrap_or(&file);
        let bytes = fs::read(&file).unwrap_or_else(|e| panic!("cannot read {}: {e}", file.display()));
        fnv1a(&mut hash, rel.to_string_lossy().as_bytes());
        fnv1a(&mut hash, &(bytes.len() as u64).to_le_bytes());
        fnv1a(&mut hash, &bytes);
    }
    // How they are compiled beside that: a compiler with checks for overflow is another one.
    for name in ["TARGET", "PROFILE", "OPT_LEVEL", "DEBUG"] {
        println!("cargo:rerun-if-env-changed={name}");
        fnv1a(&mut hash, std::env::var(name).unwrap_or_default().as_bytes());
        fnv1a(&mut hash, b";");
    }
    let rustc = std::env::var("RUSTC").ok().and_then(|r| std::process::Command::new(r).arg("-vV").output().ok());
    fnv1a(&mut hash, &rustc.map(|o| o.stdout).unwrap_or_default());
    println!("cargo:rustc-env=VOW_COMPILER_FINGERPRINT={hash:016x}");
}
