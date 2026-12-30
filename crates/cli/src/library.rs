//! `vow build --emit obj|lib|shared`: a program as a library for C, and the header that says how to call it (docs/FFI.md).

use std::collections::BTreeSet;
use std::fmt::Write;
use std::rc::Rc;

use vow_core::foreign::{CStruct, CType};
use vow_core::{Diag, Span};
use vow_lower::{library_functions, CInterface, CParam, CSig, CWhat, How, LibraryFunction, Part};

use crate::{codes, Checked, Target};
pub use vow_backend::Kind;

/// The first line of every header: a file without it is somebody's work, and stays.
pub const MARK: &str = "/* Made by `vow build`. */";

pub struct Built {
    pub bytes: Vec<u8>,
    pub header: String,
    /// What a program for Windows is linked with that uses a shared library.
    pub import: Option<Vec<u8>>,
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

/// Whether there are libraries for `target`. The memory of a program for x86-64 macOS is below 4 GiB, which that keeps for
/// itself in programs that are not Vow's.
pub fn possible(target: Target) -> bool {
    matches!(target, Target::LinuxX86_64 | Target::LinuxArm64 | Target::MacosArm64 | Target::WindowsX86_64)
}

/// The usual name of the file of the library `name`.
pub fn file_name(name: &str, kind: Kind, target: Target) -> String {
    if target == Target::WindowsX86_64 {
        // As its linkers call them, which look for `NAME.lib` where it says `NAME`.
        return format!(
            "{name}.{}",
            if kind == Kind::Object {
                "obj"
            } else if kind == Kind::Archive {
                "lib"
            } else {
                "dll"
            }
        );
    }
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
    let interface = vow_lower::c_interface(checked.given_for(target));
    let functions = library_functions(&interface);
    if functions.is_empty() {
        // An `export` that C cannot have is not in the interface, and this says why.
        vow_lower::lower_library_counted(checked.given_for(target))?;
        return Err(vec![Diag::new(
            codes::E_NO_EXPORTS,
            Span::NONE,
            "a library needs a function that C can call, and this program exports none",
        )
        .note("write `export` in front of a `fn` or `proc`; docs/FFI.md says which types it can have")]);
    }
    let (program, nesting) = vow_lower::lower_library_counted(checked.given_for(target))?;
    // An axiom may be false, so each address of such a program is tested, and nothing knows where the memory of C ends. The code would be
    // made without the tests: what decides that is asked here, too.
    if checked.declares_axioms() || options.bounds_checks {
        let sig = vow_backend::lent_memory(&program).first().and_then(|k| of_export(functions.get(*k)?));
        if let Some((sig, _)) = sig {
            return Err(vec![no_memory_of_c(sig, span(checked, &sig.name))]);
        }
    }
    let used: Vec<&str> = program.imports.iter().filter(|i| i.c.is_some()).map(|i| &i.name[..]).collect();
    let exports: Vec<(&CSig, bool)> = functions.iter().filter_map(of_export).collect();
    let mut symbols = symbols(checked, name, &exports, &used)?;
    let types = TypeNames::of(name, &interface, &symbols);
    for f in &functions {
        if let LibraryFunction::Part { ty, part } = f {
            symbols.push(types.part(*ty, *part, &symbols));
        }
    }
    // Programs that are linked with it look for it in the places that they list, as is usual for each system.
    let import = (target == Target::WindowsX86_64 && kind == Kind::Shared).then(|| vow_backend::import_library(file, &symbols));
    let import = import
        .transpose()
        .map_err(|e| vec![Diag::new(codes::E_UNSUPPORTED_ON_TARGET, Span::NONE, format!("not supported on this target: {}", e.message))])?;
    let file = if target == Target::MacosArm64 { format!("@rpath/{file}") } else { file.to_string() };
    let library = vow_backend::Library { kind, name: file, symbols: symbols.clone() };
    let options = vow_backend::Options { library: Some(library), ..options.clone() };
    let bytes = crate::native_code(checked, program, &nesting, target, &options)?;
    Ok(Built { bytes, header: header(name, &interface, &functions, &symbols, &types), import })
}

/// The error for an export to which C lends memory, in a program whose addresses are all tested.
fn no_memory_of_c(sig: &CSig, span: Span) -> Diag {
    let named = |f: &dyn Fn(&CWhat) -> bool| sig.params.iter().find(|p| f(&p.what)).map(|p| format!("`{}`", p.name));
    let array = named(&|w| matches!(w, CWhat::Array { .. }));
    let pointer = named(&|w| matches!(w, CWhat::Pointer(_)));
    let part = sig.result.iter().find(|p| p.how == How::Out).map(|p| format!("`{}` of the result", p.name));
    let all: Vec<String> = [&array, &pointer, &part].into_iter().flatten().cloned().collect();
    let msg = format!(
        "`export {}`: a program with an `axiom` of its own can use no memory of C, which it would for {}",
        sig.name,
        if all.is_empty() { "this function".into() } else { all.join(", ") }
    );
    let mut d = Diag::new(vow_lower::codes::E_EXPORT_SIG, span, msg)
        .note("each address of such a program is tested, and nothing knows where the memory of C ends")
        .note("prove the axiom as a `lemma`, or do without that memory:");
    for (there, instead) in [
        (array, "in place of an array, a `Str`, which is copied, or a value of the library that C fills with calls"),
        (pointer, "in place of a `ptr.To(T)`, a `T`"),
        (part, "in place of a result in parts, a struct, or the value itself without `ptr.Parts`, and functions that read it"),
    ] {
        if there.is_some() {
            d = d.note(instead);
        }
    }
    d
}

/// `name` with the name of the library in front, unless that is there. A function `pthread.mutex_lock` would otherwise take
/// the place of the one in the C library, for the whole process that loads it.
fn within(library: &str, name: &str) -> String {
    let name = name.replace('.', "_");
    if name.strip_prefix(library).is_some_and(|rest| rest.starts_with('_')) {
        name
    } else {
        format!("{library}_{name}")
    }
}

/// The functions and variables of the C library of GNU with a `_` in their names, as every name in a library has one. Those
/// of macOS that matter are the same.
const GLIBC: &str = include_str!("glibc.txt");

/// Who has the name `symbol` already. `used`: the functions of C that the library calls.
fn owner(symbol: &str, used: &[&str]) -> Option<&'static str> {
    if used.contains(&symbol) {
        Some("a function of C that this library calls")
    } else if GLIBC.split_whitespace().any(|n| n == symbol) {
        Some("the C library")
    } else if is_in_a_header(symbol) {
        Some("a header of C")
    } else if symbol.strip_prefix('_').is_some_and(|rest| rest.starts_with(|c: char| c == '_' || c.is_ascii_uppercase())) {
        Some("the compilers of C")
    } else {
        None
    }
}

fn of_export(f: &LibraryFunction) -> Option<(&CSig, bool)> {
    match f {
        LibraryFunction::Export { sig, tests } => Some((sig, *tests)),
        LibraryFunction::Part { .. } => None,
    }
}

/// Where the export `name` is.
fn span(checked: &Checked, name: &str) -> Span {
    checked.user_decls.iter().find(|d| **d.name() == *name).map_or(Span::NONE, |d| d.span())
}

/// The name in C of each export, with or without its tests.
fn symbols(checked: &Checked, library: &str, exports: &[(&CSig, bool)], used: &[&str]) -> Result<Vec<String>, Vec<Diag>> {
    let span = |name: &str| span(checked, name);
    let mut seen: Vec<(String, &str)> = Vec::new();
    let mut diags = Vec::new();
    for (sig, tests) in exports {
        let name = &sig.name[..];
        let mut symbol = within(library, name);
        if !tests {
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
        } else if let Some(who) = owner(&symbol, used) {
            diags.push(
                Diag::new(
                    codes::E_NAME_IN_C,
                    span(name),
                    format!("`export {name}` would be called `{symbol}` in C, and that name belongs to {who}"),
                )
                .note("the first part is the name of the library, which is that of its source file, whatever `-o` says; rename that file or the function"),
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

/// Words that C or C++ have for themselves, and that a parameter can be called in Vow. The last ones are numbers in the
/// mode in which the compilers are without an option.
const WORDS: &str = " alignas alignof and and_eq asm auto bitand bitor bool break case catch char class compl concept const consteval \
constexpr constinit const_cast continue co_await co_return co_yield decltype default delete do double dynamic_cast else enum explicit \
export extern false float for friend goto if inline int long mutable namespace new noexcept not not_eq nullptr operator or or_eq \
private protected public register reinterpret_cast requires restrict return short signed sizeof static static_assert static_cast \
struct switch template this thread_local throw true try typedef typeid typename typeof typeof_unqual union unsigned using virtual \
void volatile wchar_t while xor xor_eq NULL EOF char8_t char16_t char32_t contract_assert linux unix i386 ";

/// The macros with small letters that stand for something in the headers of C and POSIX, wherever they stand (`errno` is a call, `si_pid`
/// a way through a union), and are no words. From `cc -dM -E` for all of them.
const MACROS: &str = " alignas alignof basename complex imaginary d_fileno environ errno h_addr h_errno ifa_broadaddr ifa_dstaddr ifc_buf \
ifc_req ifr_addr ifr_bandwidth ifr_broadaddr ifr_data ifr_dstaddr ifr_flags ifr_hwaddr ifr_ifindex ifr_map ifr_metric ifr_mtu ifr_name \
ifr_netmask ifr_newname ifr_qlen ifr_slave math_errhandling msg_cbytes noreturn s6_addr s6_addr16 s6_addr32 sa_handler sa_sigaction \
sched_priority si_addr si_addr_lsb si_arch si_band si_call_addr si_fd si_int si_lower si_overrun si_pid si_pkey si_ptr si_status \
si_stime si_syscall si_timerid si_uid si_upper si_utime si_value sigev_notify_attributes sigev_notify_function signgam st_atime st_ctime \
st_mtime st_birthtime stderr stdin stdout ";

/// Those of `windows.h` and what goes with it, from `clang -dM -E` on Windows, without the constants of cryptography that start with `sz`, `dw` and `cPRIV`.
const WINDOWS_MACROS: &str =
    " abnormal_termination auxGetDevCaps cbNDRContext cdecl ctlFirst ctlLast exception_code far gai_strerror hmemcpy hyper \
in_addr6 interface isascii iscsym iscsymf joyGetDevCaps lstrcat lstrcmp lstrcmpi lstrcpy lstrcpyn lstrlen matherr \
mciGetDeviceID mciGetDeviceIDFromElementID mciGetErrorString mciSendCommand mciSendString midiInGetDevCaps \
midiInGetErrorText midiOutGetDevCaps midiOutGetErrorText midl_user_allocate midl_user_free mixerGetControlDetails \
mixerGetDevCaps mixerGetLineControls mixerGetLineInfo mmioInstallIOProc mmioOpen mmioRename mmioStringToFOURCC near \
onexit_t pascal pshHelp rpc_binding_handle_t rpc_binding_vector_t s6_bytes s6_words s_addr s_host s_imp s_impno s_lh \
s_net small sndPlaySound sys_errlist sys_nerr toascii ua_CharUpper ua_lstrcmp ua_lstrcmpi ua_lstrlen ua_tcscpy \
ua_tcscpy_s uuid_t uuid_vector_t waveInGetDevCaps waveInGetErrorText waveOutGetDevCaps waveOutGetErrorText wcswcs \
wglUseFontBitmaps wglUseFontOutlines wsprintf wvsprintf ";

/// `windows.h` gives these a number behind them: `rad1`, `edt16`, `stc32`.
const DIALOGS: [&str; 13] = ["chx", "cmb", "ctl", "edt", "frm", "grp", "ico", "lst", "psh", "rad", "rct", "scr", "stc"];

/// What the headers define that the one of a library includes.
const HEADERS: &str = " size_t ptrdiff_t max_align_t nullptr_t offsetof \
int8_t int16_t int32_t int64_t uint8_t uint16_t uint32_t uint64_t intptr_t uintptr_t intmax_t uintmax_t \
int_least8_t int_least16_t int_least32_t int_least64_t uint_least8_t uint_least16_t uint_least32_t uint_least64_t \
int_fast8_t int_fast16_t int_fast32_t int_fast64_t uint_fast8_t uint_fast16_t uint_fast32_t uint_fast64_t ";

/// Whether the headers define `name`: a type, or a limit such as `INT64_MAX` and `SIZE_WIDTH`, of which each C library has others.
fn is_in_a_header(name: &str) -> bool {
    let limit = ["_MIN", "_MAX", "_WIDTH", "_C"].iter().any(|end| name.ends_with(end));
    limit && !name.contains(|c: char| c.is_ascii_lowercase()) || HEADERS.split_whitespace().any(|n| n == name)
}

/// Whether some header of C may define `name` as a macro. A name without small letters is one by custom (`I`, `M_PI`, `EOF`, `BUFSIZ`),
/// and the host may have its own.
fn may_be_a_macro(name: &str) -> bool {
    let family = name.trim_end_matches(|c: char| c.is_ascii_digit());
    !name.contains(|c: char| c.is_ascii_lowercase())
        || [MACROS, WINDOWS_MACROS].iter().any(|all| all.contains(&format!(" {name} ")))
        || family != name && DIALOGS.contains(&family)
}

/// `name` for a parameter or a field in C that nothing else there has.
fn parameter(name: &str, taken: &mut BTreeSet<String>) -> String {
    let mut c: String = name.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
    // Names that start with `_` belong to the compilers, and Apple's defines two dozen numbers that start with `TARGET_`.
    if !c.starts_with(|c: char| c.is_ascii_alphabetic()) || c.starts_with("TARGET_") {
        c.insert(0, 'p');
    }
    while WORDS.contains(&format!(" {c} ")) || is_in_a_header(&c) || may_be_a_macro(&c) && !c.ends_with('_') || !taken.insert(c.clone()) {
        c.push('_');
    }
    c
}

/// The names in C of the types that a header declares.
struct TypeNames {
    /// Of the values that only Vow looks into.
    handles: Vec<String>,
    /// Of the structs, each behind those that are in it.
    structs: Vec<(Rc<CStruct>, String)>,
}

/// Every struct in `t`, the inner ones first.
fn structs(t: &CType, out: &mut Vec<Rc<CStruct>>) {
    if let CType::Struct(s) = t {
        s.fields.iter().for_each(|(_, t)| structs(t, out));
        if !out.contains(s) {
            out.push(s.clone());
        }
    }
}

fn structs_of(what: &CWhat, out: &mut Vec<Rc<CStruct>>) {
    match what {
        CWhat::Value(t) | CWhat::Pointer(t) | CWhat::Array { ty: t, .. } => structs(t, out),
        CWhat::Call { args, ret } => {
            args.iter().for_each(|(_, w)| structs_of(w, out));
            ret.iter().for_each(|t| structs(t, out));
        }
        CWhat::Text | CWhat::Handle(_) => {}
    }
}

impl TypeNames {
    fn of(library: &str, interface: &CInterface, symbols: &[String]) -> TypeNames {
        let mut taken: BTreeSet<String> = symbols.iter().cloned().collect();
        let mut name = |t: &str| {
            let words: Vec<&str> = t.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').filter(|w| !w.is_empty()).collect();
            let mut name = within(library, &words.join("_"));
            while owner(&name, &[]).is_some() || !taken.insert(name.clone()) {
                name.push('_');
            }
            name
        };
        let handles = interface.types.iter().map(|(t, _)| name(t)).collect();
        let mut all = Vec::new();
        for e in &interface.exports {
            e.params.iter().map(|p| &p.what).chain(e.result.iter().map(|p| &p.what)).for_each(|w| structs_of(w, &mut all));
        }
        interface.types.iter().filter_map(|(_, t)| t.as_ref()).for_each(|t| structs(t, &mut all));
        TypeNames { handles, structs: all.into_iter().map(|s| (s.clone(), name(&s.name))).collect() }
    }

    fn all(&self) -> BTreeSet<String> {
        self.handles.iter().chain(self.structs.iter().map(|(_, n)| n)).cloned().collect()
    }

    fn handle(&self, n: usize) -> &str {
        self.handles.get(n).map_or("void", |t| t)
    }

    /// The name of the function `part` for the values of a type.
    fn part(&self, ty: usize, part: Part, symbols: &[String]) -> String {
        let mut name = format!("{}_{}", self.handle(ty), part.name());
        while symbols.contains(&name) || self.handles.contains(&name) || self.structs.iter().any(|(_, s)| *s == name) {
            name.push('_');
        }
        name
    }

    /// `t name` as C declares it.
    fn declare(&self, t: &CType, name: &str) -> String {
        let t = match t {
            CType::Struct(s) => self.structs.iter().find(|(x, _)| x == s).map_or("void", |(_, n)| n).to_string(),
            t => t.to_string(),
        };
        let space = if t.ends_with('*') || name.is_empty() { "" } else { " " };
        format!("{t}{space}{name}")
    }
}

/// Text for a comment.
fn quoted(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ").replace("*/", "* /").replace("/*", "/ *")
}

fn header(library: &str, interface: &CInterface, functions: &[LibraryFunction], symbols: &[String], types: &TypeNames) -> String {
    let guard = format!("{}_H", library.to_ascii_uppercase());
    let guard = guard.trim_start_matches('_');
    let mut out =
        format!("{MARK}\n#ifndef VOW_{guard}\n#define VOW_{guard}\n\n#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n\n");
    out.push_str(
        "/* A text is a pointer and a number of bytes, which are UTF-8 only if the program says so. A function copies what it is given.\n   \
         A text that a function returns ends with a 0 that its size does not count; give it back with free().\n   \
         Only one thread at a time runs a function of the library; others wait. A failure (exit status 133) ends the process. */\n\n",
    );
    out.push_str("#ifdef __cplusplus\nextern \"C\" {\n#endif\n");
    declare_structs(guard.trim_end_matches("_H"), types, &mut out);
    if !types.handles.is_empty() {
        out.push_str(
            "\n/* Values of the library. C has only pointers to them, and one is valid until a function takes it. A function that is given\n   \
             another pointer, or one that is not valid any more, ends the process, unless the library has put a new value of the\n   \
             same type there. */\n",
        );
    }
    for (c, (vow, _)) in types.handles.iter().zip(&interface.types) {
        let _ = writeln!(out, "typedef struct {c} {c}; /* {} */", quoted(vow));
    }
    for (f, symbol) in functions.iter().zip(symbols) {
        out.push('\n');
        match f {
            LibraryFunction::Export { sig, tests } => out.push_str(&prototype(sig, *tests, symbol, types)),
            LibraryFunction::Part { ty, part } => {
                let elem = interface.types[*ty].1.as_ref().unwrap_or(&CType::Data);
                let what = quoted(&interface.types[*ty].0);
                let handle = types.handle(*ty);
                let _ = match part {
                    Part::Data => writeln!(
                        out,
                        "/* The first element of a `{what}`, until a function changes or takes it. Read no more than there are, and write nothing. */\n\
                         const {}{symbol}({handle} *of);",
                        types.declare(elem, "*"),
                    ),
                    Part::Size => writeln!(out, "/* How many elements a `{what}` has. */\nint64_t {symbol}({handle} *of);"),
                    Part::Free => writeln!(out, "/* Frees a `{what}`: it is not valid any more. */\nvoid {symbol}({handle} *of);"),
                };
            }
        }
    }
    let _ = write!(out, "\n#ifdef __cplusplus\n}}\n#endif\n\n#endif\n");
    out
}

/// The structs, with tests of what the library takes for granted about where their fields are.
fn declare_structs(guard: &str, types: &TypeNames, out: &mut String) {
    if types.structs.is_empty() {
        return;
    }
    let check = format!("VOW_{guard}_CHECK");
    let _ = write!(
        out,
        "\n#if defined(__cplusplus) && __cplusplus >= 201103L\n#define {check}(test) static_assert(test, #test)\n\
         #elif !defined(__cplusplus) && defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L\n\
         #define {check}(test) _Static_assert(test, #test)\n#else\n#define {check}(test) struct {check}\n#endif\n"
    );
    for (s, name) in &types.structs {
        let _ = write!(out, "\n/* {} */\ntypedef struct {name} {{\n", quoted(&s.name));
        // A field must not be a word of C or a macro, and in C++ not have the name of a type of another one.
        let mut taken = types.all();
        let fields: Vec<(String, u32)> =
            s.fields.iter().zip(s.offsets()).map(|((field, _), (at, _))| (parameter(field, &mut taken), at)).collect();
        for ((vow, t), (field, _)) in s.fields.iter().zip(&fields) {
            let other = if **vow == **field { String::new() } else { format!(" /* `{}` */", quoted(vow)) };
            let _ = writeln!(out, "    {};{other}", types.declare(t, field));
        }
        let size = CType::Struct(s.clone()).size_align().0;
        let _ = write!(out, "}} {name};\n{check}(sizeof({name}) == {size});\n");
        for (field, at) in fields {
            let _ = writeln!(out, "{check}(offsetof({name}, {field}) == {at});");
        }
    }
}

/// The parameters of C for one of the function, and what the caller has to know about it.
fn declare_parameter(p: &CParam, tests: bool, types: &TypeNames, taken: &mut BTreeSet<String>, notes: &mut Vec<String>) -> String {
    let c = parameter(&p.name, taken);
    if c != *p.name {
        notes.push(format!("{c} is `{}`", p.name));
    }
    let ty = quoted(&p.ty);
    let test = |what: String| match tests {
        true => format!("ends the process unless {what} a `{ty}`"),
        false => format!("YOU PROMISE, and nothing tests: {what} a `{ty}`"),
    };
    match &p.what {
        CWhat::Value(t) => {
            if p.tested {
                notes.push(test(format!("{c} is")));
            }
            types.declare(t, &c)
        }
        CWhat::Text => format!("const char *{c}, size_t {}", parameter(&format!("{c}_size"), taken)),
        CWhat::Handle(n) => {
            notes.push(match (p.lent, p.back) {
                (true, _) => format!("{c} stays valid"),
                (_, true) => format!("changes {c}, which stays valid"),
                _ => format!("takes {c}: it is not valid any more"),
            });
            format!("{} *{c}", types.handle(*n))
        }
        CWhat::Pointer(t) => {
            notes.push(if p.back { format!("changes *{c}") } else { format!("reads *{c}") });
            if p.tested {
                notes.push(test(format!("*{c} makes")));
            }
            format!("{}{}", if p.back { "" } else { "const " }, types.declare(t, &format!("*{c}")))
        }
        CWhat::Array { ty: t, len } => {
            notes.push(format!(
                "{c} has the length {}; ends the process if that is negative, or if {c} is null and it is not 0",
                quoted(len)
            ));
            notes.push(if p.back {
                format!("YOU PROMISE, and nothing can test: {c} has as many elements, which the function changes, and nobody else uses them meanwhile")
            } else {
                format!("YOU PROMISE, and nothing can test: {c} has as many elements, and nobody changes them meanwhile")
            });
            if p.tested {
                notes.push(test(format!("{c} makes")));
            }
            format!("{}{}", if p.back { "" } else { "const " }, types.declare(t, &format!("*{c}")))
        }
        CWhat::Call { args, ret } => {
            let data = parameter(&format!("{c}_data"), taken);
            notes.push(format!("calls {c}, which gets {data} as its first argument, and must return: no longjmp, no exception"));
            // A name hides the type with this name from those behind it.
            let mut inner = types.all();
            let mut all = vec![format!("void *{}", parameter("data", &mut inner))];
            for (name, what) in args {
                let name = parameter(name, &mut inner);
                all.push(match what {
                    CWhat::Value(t) => types.declare(t, &name),
                    _ => format!("const char *{name}, size_t {}", parameter(&format!("{name}_size"), &mut inner)),
                });
            }
            let ret = ret.as_ref().map_or("void ".into(), |t| types.declare(t, " ").trim_end().to_string() + " ");
            format!("{ret}(*{c})({}), void *{data}", all.join(", "))
        }
    }
}

/// The declaration of one function, below a comment with what the caller has to know.
fn prototype(sig: &CSig, tests: bool, symbol: &str, types: &TypeNames) -> String {
    // A parameter hides the type with its name from those behind it.
    let mut taken = types.all();
    let mut notes = vec![format!("`{}`", sig.name)];
    let mut params: Vec<String> = sig.params.iter().map(|p| declare_parameter(p, tests, types, &mut taken, &mut notes)).collect();
    let mut ret = "void ".to_string();
    for part in &sig.result {
        match (&part.what, part.how) {
            (_, How::Back(_)) => {}
            (CWhat::Text, How::Returned) => {
                let size = parameter("size", &mut taken);
                notes.push(format!("the number of bytes goes to *{size}, unless {size} is null; free() the result"));
                params.push(format!("size_t *{size}"));
                ret = "char *".into();
            }
            (CWhat::Handle(n), How::Returned) => ret = format!("{} *", types.handle(*n)),
            (CWhat::Value(t), How::Returned) => {
                let t = types.declare(t, "");
                ret = if t.ends_with('*') { t } else { t + " " };
            }
            (what, _) => {
                let c = parameter(&part.name, &mut taken);
                notes.push(format!("`{}` of the result goes to *{c}", part.name));
                match what {
                    CWhat::Text => {
                        params.push(format!("char **{c}"));
                        let size = parameter(&format!("{c}_size"), &mut taken);
                        notes.push(format!("the number of bytes goes to *{size}, unless {size} is null; free() *{c}"));
                        params.push(format!("size_t *{size}"));
                    }
                    CWhat::Handle(n) => params.push(format!("{} **{c}", types.handle(*n))),
                    CWhat::Value(t) | CWhat::Pointer(t) => params.push(types.declare(t, &format!("*{c}"))),
                    CWhat::Array { .. } | CWhat::Call { .. } => {}
                }
            }
        }
    }
    for c in &sig.conditions {
        let text = quoted(&c.text);
        notes.push(match (c.tested, tests) {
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
        assert_eq!(
            ["linux", "size_t", "INT8_MAX", "INT_FAST16_WIDTH", "max", "I", "M_PI", "errno", "X_"].map(|n| parameter(n, &mut taken)),
            ["linux_", "size_t_", "INT8_MAX_", "INT_FAST16_WIDTH_", "max", "I_", "M_PI_", "errno_", "X_"]
        );
    }

    /// `windows.h` has these as macros. In a header that is included before it, and in one behind it, a field would have two names.
    #[test]
    fn names_of_parameters_are_no_macros_of_windows() {
        let mut taken = BTreeSet::new();
        let names = ["near", "far", "small", "interface", "rad1", "stc32", "rad", "radius1", "nearest"].map(|n| parameter(n, &mut taken));
        assert_eq!(names, ["near_", "far_", "small_", "interface_", "rad1_", "stc32_", "rad", "radius1", "nearest"]);
    }

    #[test]
    fn a_library_has_a_name_in_c() {
        assert_eq!(["calc", "my-lib.v2", "2d", ""].map(name_of), ["calc", "my_lib_v2", "_2d", "_"]);
    }

    #[test]
    fn every_name_starts_with_that_of_the_library() {
        let names = ["series.mean", "mean", "a.b.c", "series_mean", "seriesmean", "pthread.mutex_lock"].map(|n| within("series", n));
        assert_eq!(names, ["series_mean", "series_mean", "series_a_b_c", "series_mean", "series_seriesmean", "series_pthread_mutex_lock"]);
    }

    #[test]
    fn a_name_that_c_has_belongs_to_it() {
        for name in ["pthread_mutex_lock", "sem_wait", "qsort_r", "int64_t", "INT64_MAX", "__libc", "_Exit", "sqlite3_open"] {
            assert!(owner(name, &["sqlite3_open"]).is_some(), "{name}");
        }
        assert_eq!(["timer_start", "series_mean", "_2d_x"].map(|n| owner(n, &["mean"])), [None; 3]);
    }

    #[test]
    fn a_comment_ends_where_it_should() {
        assert_eq!(quoted("a */ b\n  /* c"), "a * / b / * c");
    }
}
