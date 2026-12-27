//! Computes a fingerprint of the whole compiler: the sources of all its crates, the standard
//! library, the scripts for browsers and the documents that `vow guide` prints. `vow test` remembers results under it (`remember.rs`), so that a changed compiler runs
//! every test again.
//!
//! It also writes the names that the library declares, as the front end finds them, to `library_names.txt` (`library_names.rs`).

use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use vow_syntax::{imports, parse_file, Globals, ParseOptions};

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

/// The files of the library, by their paths in `std/`, which are written with `/` everywhere.
fn library(std: &Path) -> BTreeMap<String, String> {
    let mut all = Vec::new();
    files(std, &mut all);
    all.retain(|f| f.extension().is_some_and(|e| e == "vow"));
    let name = |f: &Path| f.strip_prefix(std).expect("a file of the library").to_string_lossy().replace('\\', "/");
    all.iter().map(|f| (name(f), fs::read_to_string(f).unwrap_or_else(|e| panic!("cannot read {}: {e}", f.display())))).collect()
}

/// `ui/window.vow` has the names of `ui/dom.vow`, for a page in a window, and is there in its place.
const WINDOW: &str = "ui/window.vow";
const PAGE: &str = "ui/dom.vow";

/// A program made of files of the library.
struct Program<'l> {
    library: &'l BTreeMap<String, String>,
    /// Whether it has its window.
    window: bool,
    globals: Globals,
    /// The files, by their numbers.
    order: Vec<&'l str>,
    seen: HashSet<&'l str>,
}

impl<'l> Program<'l> {
    fn new(library: &'l BTreeMap<String, String>, window: bool) -> Program<'l> {
        Program { library, window, globals: Globals::with_builtins(), order: Vec::new(), seen: HashSet::new() }
    }

    /// Parses `file` after what it imports, unless it was.
    fn add(&mut self, file: &str) {
        let file = if self.window && file == PAGE { WINDOW } else { file };
        let (file, text) = self.library.get_key_value(file).unwrap_or_else(|| panic!("std/{file} is imported and not there"));
        if !self.seen.insert(file) {
            return;
        }
        for import in imported(file, text) {
            self.add(&import);
        }
        let options = ParseOptions { allow_builtin: true, visible: None };
        parse_file(&mut self.globals, self.order.len() as u32, text, &options).unwrap_or_else(|e| panic!("std/{file}: {e:?}"));
        self.order.push(file);
    }
}

/// The files of the library that `text` imports.
fn imported(file: &str, text: &str) -> Vec<String> {
    let all = imports(0, text).unwrap_or_else(|e| panic!("std/{file}: {e:?}"));
    all.iter().map(|i| i.path.strip_prefix("std/").unwrap_or_else(|| panic!("std/{file} imports {}", i.path)).to_string()).collect()
}

/// Whether `file` is `ui/window.vow` or imports it.
fn has_window<'l>(library: &'l BTreeMap<String, String>, file: &'l str, known: &mut BTreeMap<&'l str, bool>) -> bool {
    if let Some(known) = known.get(file) {
        return *known;
    }
    let (file, text) = library.get_key_value(file).unwrap_or_else(|| panic!("std/{file} is imported and not there"));
    let has =
        file == WINDOW || imported(file, text).iter().any(|i| has_window(library, library.get_key_value(i).map_or("", |(n, _)| n), known));
    known.insert(file, has);
    has
}

/// Each name that a file of the library declares, with that file: one line for each, `NAME FILE`, in the order of the names.
fn library_names(library: &BTreeMap<String, String>) -> String {
    let mut known = BTreeMap::new();
    let mut out: BTreeMap<String, &str> = BTreeMap::new();
    for window in [false, true] {
        let mut program = Program::new(library, window);
        for file in ["builtins.vow", "std.vow"].into_iter().chain(library.keys().map(String::as_str)) {
            if ["builtins.vow", "std.vow"].contains(&file) || has_window(library, file, &mut known) == window {
                program.add(file);
            }
        }
        for (name, file) in program.globals.declared() {
            out.entry(name.to_string()).or_insert(program.order[file as usize]);
        }
    }
    out.into_iter().map(|(name, file)| format!("{name} {file}\n")).collect()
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
    let names = library_names(&library(&root.join("std")));
    let to = PathBuf::from(std::env::var("OUT_DIR").expect("OUT_DIR")).join("library_names.txt");
    fs::write(&to, names).unwrap_or_else(|e| panic!("cannot write {}: {e}", to.display()));
}
