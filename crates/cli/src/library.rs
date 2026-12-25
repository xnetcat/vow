//! `vow build --emit obj|lib|shared`: a program as a library for C, and the header that says how to call it (docs/FFI.md).

use std::collections::BTreeSet;
use std::fmt::Write;

use vow_core::{Diag, Span};
use vow_lower::{library_functions, HostType, Interface, LibraryFunction};

use crate::{codes, Checked, Target};
pub use vow_backend::Kind;

/// The first line of every header: a file without it is somebody's work, and stays.
pub const MARK: &str = "/* Made by `vow build`. */";

pub struct Built {
    pub bytes: Vec<u8>,
    pub header: String,
}

/// The kind of library that `--emit` names.
pub fn kind(name: &str) -> Option<Kind> {
    Some(match name {
        "obj" => Kind::Object,
        "lib" => Kind::Archive,
        "shared" => Kind::Shared,
        _ => return None,
    })
}

/// Whether there are libraries for `target`. The memory of a program for x86-64 is below 4 GiB, which macOS keeps for
/// itself in programs that are not Vow's.
pub fn possible(target: Target) -> bool {
    !matches!(target, Target::Wasm | Target::MacosX86_64)
}

/// The usual name of the file of the library `name`.
pub fn file_name(name: &str, kind: Kind, target: Target) -> String {
    match kind {
        Kind::Object => format!("{name}.o"),
        Kind::Archive => format!("lib{name}.a"),
        Kind::Shared if target == Target::MacosArm64 => format!("lib{name}.dylib"),
        Kind::Shared => format!("lib{name}.so"),
    }
}

/// What a library is called because of the file of its program: letters, digits and `_`.
pub fn name_of(stem: &str) -> String {
    let name: String = stem.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
    if name.starts_with(|c: char| c.is_ascii_digit()) || name.is_empty() {
        format!("_{name}")
    } else {
        name
    }
}

/// Builds the library `name`, whose file will be called `file`.
pub fn build(
    checked: &Checked,
    target: Target,
    kind: Kind,
    (name, file): (&str, &str),
    options: &vow_backend::Options,
) -> Result<Built, Vec<Diag>> {
    if !checked.ok() {
        return Err(checked.diags.clone());
    }
    let env = checked.checker.env();
    let interface = vow_lower::interface(env);
    let functions = library_functions(&interface);
    if functions.is_empty() {
        return Err(vec![Diag::new(
            codes::E_NO_EXPORTS,
            Span::NONE,
            "a library needs a function that C can call, and this program exports none",
        )
        .note("write `export` in front of a `fn` or `proc`; docs/FFI.md says which types it can have")]);
    }
    let symbols = symbols(checked, name, &functions)?;
    let program = vow_lower::lower_library(env)?;
    // Programs that are linked with it look for it in the places that they list, as is usual for each system.
    let file = if target == Target::MacosArm64 { format!("@rpath/{file}") } else { file.to_string() };
    let library = vow_backend::Library { kind, name: file, symbols: symbols.clone() };
    let options = vow_backend::Options { library: Some(library), ..options.clone() };
    let bytes = crate::emit(checked, program, target, &options)?;
    Ok(Built { bytes, header: header(name, &interface, &functions, &symbols) })
}

/// The name in C of each function.
fn symbols(checked: &Checked, library: &str, functions: &[LibraryFunction]) -> Result<Vec<String>, Vec<Diag>> {
    let span = |name: &str| checked.user_decls.iter().find(|d| **d.name() == *name).map_or(Span::NONE, |d| d.span());
    let mut seen: Vec<(String, &str)> = Vec::new();
    let mut diags = Vec::new();
    for f in functions {
        let name = &f.sig.name[..];
        let mut symbol = if name.contains('.') { name.replace('.', "_") } else { format!("{library}_{name}") };
        if !f.tests {
            symbol.push_str("_unchecked");
        }
        let fine = symbol.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !symbol.starts_with(|c: char| c.is_ascii_digit());
        if !fine {
            diags.push(Diag::new(codes::E_NAME_IN_C, span(name), format!("`export {name}`: C has no names like `{symbol}`")));
        } else if let Some((_, other)) = seen.iter().find(|(s, _)| *s == symbol) {
            diags.push(
                Diag::new(codes::E_NAME_IN_C, span(name), format!("`{other}` and `{name}` would both be called `{symbol}` in C"))
                    .note("rename one of them"),
            );
        }
        seen.push((symbol, name));
    }
    if diags.is_empty() {
        Ok(seen.into_iter().map(|(s, _)| s).collect())
    } else {
        Err(diags)
    }
}

/// Words that C or C++ have for themselves, and that a parameter can be called in Vow.
const WORDS: &str = " alignas alignof and and_eq asm auto bitand bitor bool break case catch char class compl concept const consteval \
constexpr constinit const_cast continue co_await co_return co_yield decltype default delete do double dynamic_cast else enum explicit \
export extern false float for friend goto if inline int long mutable namespace new noexcept not not_eq nullptr operator or or_eq \
private protected public register reinterpret_cast requires restrict return short signed sizeof static static_assert static_cast \
struct switch template this thread_local throw true try typedef typeid typename typeof typeof_unqual union unsigned using virtual \
void volatile wchar_t while xor xor_eq NULL EOF ";

/// `name` for a parameter in C that no other of the same function has.
fn parameter(name: &str, taken: &mut BTreeSet<String>) -> String {
    let mut c: String = name.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
    // Names that start with `_` belong to the compilers.
    if !c.starts_with(|c: char| c.is_ascii_alphabetic()) {
        c.insert(0, 'p');
    }
    while WORDS.contains(&format!(" {c} ")) || !taken.insert(c.clone()) {
        c.push('_');
    }
    c
}

/// The names in C of the types of values that only Vow looks into.
fn handles(library: &str, interface: &Interface, symbols: &[String]) -> Vec<String> {
    let mut taken: BTreeSet<String> = symbols.iter().cloned().collect();
    let name = |t: &String| {
        let words: Vec<&str> = t.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').filter(|w| !w.is_empty()).collect();
        let mut name = words.join("_");
        if !t.contains('.') {
            name = format!("{library}_{name}");
        }
        while !taken.insert(name.clone()) {
            name.push('_');
        }
        name
    };
    interface.types.iter().map(name).collect()
}

/// Text for a comment.
fn quoted(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ").replace("*/", "* /").replace("/*", "/ *")
}

fn header(library: &str, interface: &Interface, functions: &[LibraryFunction], symbols: &[String]) -> String {
    let guard = format!("{}_H", library.to_ascii_uppercase());
    let guard = guard.trim_start_matches('_');
    let types = handles(library, interface, symbols);
    let mut out =
        format!("{MARK}\n#ifndef VOW_{guard}\n#define VOW_{guard}\n\n#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n\n");
    out.push_str(
        "/* A text is a pointer and a number of bytes, which are UTF-8 only if the program says so. A function copies what it is given.\n   \
         A text that a function returns ends with a 0 that its size does not count; give it back with free().\n   \
         Only one thread at a time runs a function of the library; others wait. A failure (exit status 133) ends the process. */\n\n",
    );
    out.push_str("#ifdef __cplusplus\nextern \"C\" {\n#endif\n");
    if !types.is_empty() {
        out.push_str("\n/* Values of the library. C has only pointers to them, and one is valid until a function takes it. */\n");
    }
    for (c, vow) in types.iter().zip(&interface.types) {
        let _ = writeln!(out, "typedef struct {c} {c}; /* {} */", quoted(vow));
    }
    for (f, symbol) in functions.iter().zip(symbols) {
        out.push('\n');
        out.push_str(&prototype(f, symbol, &types));
    }
    let _ = write!(out, "\n#ifdef __cplusplus\n}}\n#endif\n\n#endif\n");
    out
}

/// The declaration of one function, below a comment with what the caller has to know.
fn prototype(f: &LibraryFunction, symbol: &str, types: &[String]) -> String {
    let mut taken = BTreeSet::new();
    let (mut params, mut notes) = (Vec::new(), vec![format!("`{}`", f.sig.name)]);
    for ((t, borrowed), name) in f.sig.params.iter().zip(&f.sig.names) {
        let c = parameter(name, &mut taken);
        if c != *name {
            notes.push(format!("{c} is `{name}`"));
        }
        match t {
            HostType::Str => {
                let size = parameter(&format!("{c}_size"), &mut taken);
                params.push(format!("const char *{c}, size_t {size}"));
            }
            HostType::Handle(n) => {
                notes.push(if *borrowed { format!("{c} stays valid") } else { format!("takes {c}: it is not valid any more") });
                params.push(format!("{} *{c}", types.get(*n).map_or("void", |t| t)));
            }
            HostType::F64 => params.push(format!("double {c}")),
            HostType::Bool => params.push(format!("bool {c}")),
            HostType::I64 | HostType::Unit => params.push(format!("int64_t {c}")),
        }
    }
    let ret = match &f.sig.ret {
        HostType::I64 => "int64_t ".to_string(),
        HostType::F64 => "double ".into(),
        HostType::Bool => "bool ".into(),
        HostType::Unit => "void ".into(),
        HostType::Handle(n) => format!("{} *", types.get(*n).map_or("void", |t| t)),
        HostType::Str => {
            let size = parameter("size", &mut taken);
            notes.push(format!("the number of bytes goes to *{size}, unless {size} is null; free() the result"));
            params.push(format!("size_t *{size}"));
            "char *".into()
        }
    };
    for c in &f.sig.conditions {
        let text = quoted(&c.text);
        notes.push(match (c.tested, f.tests) {
            (true, true) => format!("ends the process unless {text}"),
            (true, false) => format!("YOU PROMISE, and nothing tests: {text}"),
            (false, _) => format!("YOU PROMISE, and nothing can test: {text}"),
        });
    }
    let params = if params.is_empty() { "void".into() } else { params.join(", ") };
    format!("/* {} */\n{ret}{symbol}({params});\n", notes.join("\n   "))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_of_parameters_are_names_in_c() {
        let mut taken = BTreeSet::new();
        let names = ["int", "int_", "x'", "_a", "n", "n", "ü"].map(|n| parameter(n, &mut taken));
        assert_eq!(names, ["int_", "int__", "x_", "p_a", "n", "n_", "p_"]);
    }

    #[test]
    fn a_library_has_a_name_in_c() {
        assert_eq!(["calc", "my-lib.v2", "2d", ""].map(name_of), ["calc", "my_lib_v2", "_2d", "_"]);
    }

    #[test]
    fn a_comment_ends_where_it_should() {
        assert_eq!(quoted("a */ b\n  /* c"), "a * / b / * c");
    }
}
