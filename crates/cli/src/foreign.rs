//! Programs that call C (docs/FFI.md): which files may say so, what is assumed of the functions,
//! and which file of the system each library is.

use std::collections::BTreeMap;

use vow_core::{Decl, Diag, Link, Span};

use crate::pkg::manifest::LibraryFile;
use crate::{codes, load, Checked, Target};

/// A function of C that a program declares. Nothing checks that it does what the declaration says.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assumed {
    pub package: String,
    /// Its name in Vow.
    pub name: String,
    pub library: String,
    /// As C declares it.
    pub prototype: String,
    pub span: Span,
}

/// The functions of C that `decls` of the file `f` declare.
pub(crate) fn assumed(f: &load::LoadedFile, decls: &[Decl]) -> Vec<Assumed> {
    let package = f.package.as_ref().map_or("", |p| &p.name);
    let one = |d: &Decl| match d {
        Decl::Extern(e) => match &e.link {
            Link::C(c) => Some(Assumed {
                package: package.to_string(),
                name: e.name.to_string(),
                library: c.library.to_string(),
                prototype: c.to_string(),
                span: e.span,
            }),
            _ => None,
        },
        _ => None,
    };
    decls.iter().filter_map(one).collect()
}

/// `E4040` for a file that calls C without a package that says so: at its first function.
pub(crate) fn undeclared(f: &load::LoadedFile, first: &Assumed, ffi: &BTreeMap<String, Vec<LibraryFile>>) -> Option<Diag> {
    if f.library {
        return None;
    }
    let what = format!("`{}` is a function of C, whose declaration nothing checks", first.name);
    match &f.package {
        Some(p) if ffi.contains_key(&p.name) => None,
        Some(p) => Some(
            Diag::new(codes::E_FFI_NOT_ALLOWED, first.span, what)
                .note(format!("if package `{}` is to call C, write the line `ffi` after `version` in its `vow.pkg`", p.name)),
        ),
        None => Some(Diag::new(codes::E_FFI_NOT_ALLOWED, first.span, what).note(
            "only a file of a package may call C: put a `vow.pkg` beside it, with the lines `package NAME`, `version 0.1.0` and `ffi`",
        )),
    }
}

/// The lines about the functions of C that the program declares: each of them, or how many.
pub fn listed(all: &[Assumed], each: bool) -> String {
    let mut out = String::new();
    let mut packages: Vec<&str> = all.iter().map(|a| &a.package[..]).collect();
    packages.sort_unstable();
    packages.dedup();
    for p in packages {
        let of: Vec<&Assumed> = all.iter().filter(|a| a.package == p).collect();
        let by = if p.is_empty() { "the standard library".to_string() } else { format!("package {p}") };
        out.push_str(&format!("\nassumed of C by {by}: {} function{}", of.len(), if of.len() == 1 { "" } else { "s" }));
        if !each {
            out.push_str(", which `vow check` lists");
            continue;
        }
        for a in of {
            out.push_str(&format!("\n  {} is \"{}\" {}", a.name, a.library, a.prototype));
        }
    }
    out
}

/// The system of a target, as a `link` line has it.
fn system(target: Target) -> Option<&'static str> {
    match target {
        Target::Wasm | Target::Wasi | Target::Component => None,
        Target::LinuxX86_64 | Target::LinuxArm64 => Some("linux"),
        Target::MacosArm64 | Target::MacosX86_64 => Some("macos"),
        Target::WindowsX86_64 => Some("windows"),
        Target::FreebsdX86_64 => Some("freebsd"),
    }
}

/// Where the library `name` is when no `link` line says it.
fn usual(name: &str, system: &str) -> Option<String> {
    match (system, name) {
        ("macos", "c" | "m") => Some("/usr/lib/libSystem.B.dylib".into()),
        // Frameworks begin with a capital letter, and no library in /usr/lib does.
        ("macos", n) if n.starts_with(|c: char| c.is_ascii_uppercase()) => Some(format!("/System/Library/Frameworks/{n}.framework/{n}")),
        ("macos", n) => Some(format!("/usr/lib/lib{n}.dylib")),
        ("linux", "c") => Some("libc.so.6".into()),
        ("linux", "m") => Some("libm.so.6".into()),
        _ => None,
    }
}

/// Gives every library of C in `program` the file that it is on `target`.
pub(crate) fn find_libraries(checked: &Checked, program: &mut vow_ir::Program, target: Target) -> Result<(), Vec<Diag>> {
    let Some(system) = system(target) else { return Ok(()) };
    let mut diags = Vec::new();
    let mut refused: Vec<String> = Vec::new();
    for import in program.imports.iter_mut().filter(|i| i.c.is_some()) {
        let lines = checked.libraries.iter().flat_map(|(p, links)| links.iter().map(move |l| (p, l)));
        let mut files: Vec<(&String, &String)> = lines
            .filter(|(_, l)| l.name == import.module)
            .flat_map(|(p, l)| l.files.iter().filter(|(s, _)| s == system).map(move |(_, f)| (p, f)))
            .collect();
        files.dedup_by(|a, b| a.1 == b.1);
        let file = match &files[..] {
            [] => usual(&import.module, system),
            [(_, f)] => Some((*f).clone()),
            _ => None,
        };
        if let Some(f) = file {
            import.module = f;
            continue;
        }
        if refused.contains(&import.module) {
            continue;
        }
        refused.push(import.module.clone());
        let span = checked.foreign.iter().find(|a| a.library == import.module).map_or(Span::NONE, |a| a.span);
        diags.push(if let [(p, f), (q, g), ..] = &files[..] {
            Diag::new(codes::E_NO_LIBRARY, span, format!("two packages have different files for the library `{}`", import.module))
                .note(format!("package `{p}` has \"{f}\" and package `{q}` has \"{g}\"; one program can have one of them"))
        } else {
            Diag::new(codes::E_NO_LIBRARY, span, format!("nothing says which file the library `{}` is on {}", import.module, target.name()))
                .note(format!(
                    "write it into `vow.pkg` after `ffi`: `link {} {system} \"lib{}.so.1\"`, with the version that programs are linked to",
                    import.module, import.module
                ))
        });
    }
    if diags.is_empty() {
        Ok(())
    } else {
        Err(diags)
    }
}

/// The declaration of a function of C, for a diagnostic: where it is and what to call it.
fn declared(checked: &Checked, library: &str, symbol: &str) -> (Span, String) {
    let declared = checked.foreign.iter().find(|a| a.library == library && a.prototype.contains(symbol));
    declared.map_or_else(|| (Span::NONE, format!("\"{library}\" \"{symbol}\"")), |a| (a.span, format!("`{}`", a.name)))
}

/// `E3900` for a program that calls C on a target without it.
pub(crate) fn no_c(checked: &Checked, target: Target, library: &str, symbol: &str) -> Diag {
    let (span, what) = declared(checked, library, symbol);
    Diag::new(
        codes::E_UNSUPPORTED_ON_TARGET,
        span,
        format!("{what} is a function of C and is reachable at run time, but {} has no C", target.name()),
    )
    .note("build for a native target, or do not call it from `main`")
}

/// `E4070` for a program that calls C and is built for Windows.
pub(crate) fn not_on_windows(checked: &Checked, library: &str, symbol: &str) -> Diag {
    let (span, what) = declared(checked, library, symbol);
    Diag::new(codes::E_NO_C_ON_WINDOWS, span, format!("{what} is a function of C, and a program for Windows cannot call C yet"))
        .note("build for Linux or macOS, or do not call it from `main`")
}

/// `E3900` for a program that calls C and is built for FreeBSD.
pub(crate) fn not_on_freebsd(checked: &Checked, library: &str, symbol: &str) -> Diag {
    let (span, what) = declared(checked, library, symbol);
    Diag::new(codes::E_UNSUPPORTED_ON_TARGET, span, format!("{what} is a function of C, and a program for FreeBSD cannot call C yet"))
        .note("build for Linux or macOS, or do not call it from `main`")
}
