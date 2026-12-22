//! Computes a fingerprint of the kernel's own source, of the shared term definitions it
//! checks, and of the arithmetic solver and ownership checker it trusts, so that
//! `KERNEL_VERSION` changes whenever any of them does. Cached check results are keyed by
//! that version: a fixed kernel never reuses verdicts of the kernel before it.

use std::fs;
use std::path::{Path, PathBuf};

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        panic!("cannot read {}", dir.display());
    };
    for entry in entries {
        let path = entry.expect("directory entry").path();
        if path.is_dir() {
            rust_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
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
    let roots = [
        manifest.join("src"),
        manifest.join("../core/src"),
        manifest.join("../arith/src"),
        manifest.join("../linear/src"),
    ];
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for (i, root) in roots.iter().enumerate() {
        println!("cargo:rerun-if-changed={}", root.display());
        let mut files = Vec::new();
        rust_files(root, &mut files);
        files.sort();
        for file in files {
            let rel = file.strip_prefix(root).expect("file under root");
            let bytes = fs::read(&file).unwrap_or_else(|e| panic!("cannot read {}: {e}", file.display()));
            fnv1a(&mut hash, &[i as u8]);
            fnv1a(&mut hash, rel.to_string_lossy().as_bytes());
            fnv1a(&mut hash, &(bytes.len() as u64).to_le_bytes());
            fnv1a(&mut hash, &bytes);
        }
    }
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rustc-env=VOW_KERNEL_FINGERPRINT={hash:016x}");
}
