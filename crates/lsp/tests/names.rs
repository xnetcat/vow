//! The scopes that the server reads from the tokens are those of the compiler.

mod support;

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use support::{at_once, repository};
use vow_cli::derives::Runner;
use vow_cli::{load, FIRST_USER_FILE, STD_FILES, STD_MODULES};
use vow_core::builtins::GlobalKind;
use vow_core::Decl;
use vow_lsp::names::{derived, Names, Role, SiteKind, UseKind};
use vow_syntax::{parse_file, parse_file_expanding, Globals, ParseOptions, DERIVE_WORDS};

/// All programs of the repository, those of the library included.
fn programs() -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut dirs = vec![repository().join("std"), repository().join("examples")];
    while let Some(dir) = dirs.pop() {
        for e in std::fs::read_dir(dir).expect("a directory") {
            let path = e.expect("an entry").path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|x| x == "vow") {
                out.push(path);
            }
        }
    }
    out.sort();
    out
}

/// The declarations of the last file, and all names that are declared.
fn front(path: &Path, text: &str) -> Result<(Vec<Decl>, Globals), String> {
    let mut globals = Globals::with_builtins();
    fn options(visible: Option<&HashSet<u32>>, allow_builtin: bool) -> ParseOptions<'_> {
        ParseOptions { allow_builtin, visible }
    }
    let name = path.file_name().and_then(|n| n.to_str()).unwrap_or_default();
    for (i, (p, t)) in STD_FILES.iter().enumerate() {
        let own = p.ends_with(&format!("/{name}")) && path.ends_with(format!("std/{name}"));
        let decls = parse_file(&mut globals, i as u32, if own { text } else { t }, &options(None, true)).map_err(|e| format!("{e:?}"))?;
        if own {
            return Ok((decls, globals));
        }
    }
    let module = path.strip_prefix(repository().join("std")).ok().and_then(|p| p.to_str()).map(|p| p.replace('\\', "/"));
    let loaded = match module.as_deref().filter(|m| STD_MODULES.iter().any(|(n, _)| n == m)) {
        Some(m) => load::load_module(m, text.into(), FIRST_USER_FILE),
        None => load::load_to_read(&path.to_string_lossy(), Some(text.into()), FIRST_USER_FILE, &|_| None).expect("the text is given"),
    };
    assert!(loaded.diags.is_empty(), "{:?}", loaded.diags);
    globals.run_derives_with(Runner::of(&loaded, || None));
    // For one of the modules that open windows, `loaded` does not know that it is the library's.
    let of_library = path.starts_with(repository().join("std"));
    let mut decls = Vec::new();
    for n in &loaded.order {
        let visible = (0..FIRST_USER_FILE).chain(loaded.transitive_imports(*n)).collect();
        let file = loaded.file(*n).expect("a file");
        decls =
            parse_file(&mut globals, *n, &file.text, &options(Some(&visible), file.library || of_library)).map_err(|e| format!("{e:?}"))?;
    }
    Ok((decls, globals))
}

fn hashes(decls: &[Decl]) -> HashMap<String, [u8; 32]> {
    decls.iter().map(|d| (d.name().to_string(), vow_kernel::decl_hash(d, &|n| Some(vow_kernel::sha256(n.as_bytes()))))).collect()
}

/// A parameter called `c` does not hide `c.int` in the types after it; in the condition it is the parameter.
#[test]
fn a_parameter_called_c() {
    let text = "extern \"C\" proc a.f(c: c.int, d: c.address) -> c.int where 0 <= c = \"m\" \"f\";\nfn g(c: i64) -> i64 { c }\n";
    let names = Names::of(text.into());
    let mut seen: Vec<(&str, bool, bool)> = Vec::new();
    for u in &names.uses {
        if u.path.split('.').next() == Some("c") {
            seen.push((&u.path, matches!(u.kind, UseKind::Path { variable: Some(_) }), names.c_word(u).is_some()));
        }
    }
    let word = |w| (w, false, true);
    assert_eq!(seen, [word("c.int"), word("c.address"), word("c.int"), ("c", true, false), ("c", true, false)]);
}

/// Every variable of `text` gets a name that nothing else has. The program must stay the same.
/// These are the names that the server found.
#[track_caller]
fn same_when_renamed(path: &Path, text: &str) -> Rc<Names> {
    let (before, globals) = front(path, text).expect("it parses");
    let names = Rc::new(Names::of(Rc::from(text)));
    let own = before.first().and_then(|d| globals.file_of(d.name()));
    // `x.f` is a constant only where `x` is no variable.
    let beats = |n: &str| globals.kind(n).is_some_and(|k| !(n.contains('.') && matches!(k, GlobalKind::Const)));
    let names = names.among(|n| beats(n) && globals.file_of(n) != own, |n| globals.kind(n).is_some());
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    for (i, b) in names.binders.iter().enumerate() {
        if !b.role.is_field() {
            edits.push((b.at.start, b.at.end, format!("zz{i}")));
        }
    }
    for u in &names.uses {
        if let UseKind::Argument { of } = &u.kind {
            let own = names.declared_index(of).and_then(|s| names.parameter(s, &u.path));
            if let Some(p) = own.filter(|p| !matches!(names.binders[*p].role, Role::Field(_))) {
                edits.push((u.at().start, u.at().end, format!("zz{p}")));
            }
            continue;
        }
        let UseKind::Path { variable: Some(v) } = u.kind else { continue };
        if u.path.contains('.') && beats(&u.path) {
            continue;
        }
        let new = match names.binders[v].role {
            // A field is in scope in the fields after it, and keeps its name here.
            Role::Field(_) | Role::Result(_) => continue,
            _ => format!("zz{v}"),
        };
        edits.push((u.parts[0].start, u.parts[0].end, new));
    }
    edits.sort();
    let mut new = text.to_string();
    for (start, end, by) in edits.iter().rev() {
        new.replace_range(*start..*end, by);
    }
    let (after, _) = front(path, &new).unwrap_or_else(|e| panic!("{}: {e}\n{new}", path.display()));
    let (before, after) = (hashes(&before), hashes(&after));
    for (name, hash) in &before {
        assert_eq!(after.get(name), Some(hash), "{}: {name}", path.display());
    }
    // What is no variable is a global.
    for u in names.uses.iter().filter(|u| matches!(u.kind, UseKind::Path { variable: None })) {
        let special = ["Eq", "refl", "Eq.elim", "print", "print_line", "self"].contains(&&*u.path);
        // In `provide S = m(a)`, `m` is what the names of several procs begin with. There is one for
        // each operation of `S`, or the program would not parse.
        let from = u.at().start;
        let service = names.services.iter().rfind(|s| s.end <= from).map(|s| text[s.end..from].trim());
        let begins = service.is_some_and(|between| between == "=" || between.starts_with('(') && between.ends_with(") ="));
        let special = special || names.c_word(u).is_some() || globals.is_interface(&u.path) || operation(&names, &u.path);
        // A file of the library does not import what a parameter leaves to an instance.
        let left = text[..from].trim_end().ends_with(" by");
        assert!(special || begins || left || globals.kind(&u.path).is_some(), "{}: `{}` is unknown", path.display(), u.path);
    }
    names
}

#[test]
fn variables_have_the_scopes_of_the_compiler() {
    let programs = programs();
    assert!(programs.len() > 60, "{}", programs.len());
    let parts: Vec<&[PathBuf]> = programs.chunks(programs.len().div_ceil(4)).collect();
    at_once(&parts, |_, part| {
        for path in *part {
            same_when_renamed(path, &std::fs::read_to_string(path).expect("a file"));
        }
    });
}

/// `x: c` behind `where` names the condition `c`, also when a parameter is called `x`. Only a type parameter is what it is about.
#[test]
fn a_condition_with_the_name_of_a_parameter() {
    let text = "interface I(T: Own) { fn n(ref x: T) -> i64; }
instance I(i64) { fn n(x) { x } }
fn f(x: i64, y: i64) -> Eq(i64, y, 2) where x: Eq(i64, y, 2) { x }
fn g(x: i64, y: i64) -> i64 where x: 0 <= x, x: x == x { y }
fn h(ghost T: Type, x: T, y: i64) -> i64 where T: I, x: Eq(i64, y, 2) { I.n(x) + y }
";
    let names = same_when_renamed(Path::new("small.vow"), text);
    let of = |name: &str| names.binders.iter().filter(|b| b.name == name).count();
    assert_eq!((of("T"), of("x")), (2, 2 + 2 + 3 + 2));
}

/// What stands behind `by` is the function, also when a parameter before it has its name.
#[test]
fn a_by_names_a_function() {
    let text = "type Evidence(T: Type) { e }
fn witness(ghost T: Type) -> Evidence(T) { Evidence.e() }
fn pick(witness: i64, ghost e: Evidence(i64) by witness) -> i64 { witness }
";
    let names = same_when_renamed(Path::new("small.vow"), text);
    let at = text.find("by witness").expect("there") + "by ".len();
    let named = names.uses.iter().find(|u| u.at().start == at).expect("a use");
    assert!(matches!(named.kind, UseKind::Path { variable: None }), "{:?}", named.kind);
}

/// Whether `path` is an operation of a service or an interface of this text. An operation without a standard is no global name of the
/// compiler, as nothing is declared for it: only a proc that `needs` the service can call it. An interface is no value either.
fn operation(names: &Names, path: &str) -> bool {
    names.declared_index(path).is_some_and(|i| matches!(names.sites[i].kind, SiteKind::Operation | SiteKind::Interface))
}

#[test]
fn an_operation_without_a_standard_is_known_where_its_service_is() {
    let text = "service s.S { take() -> i64, now() -> i64 = time.now }
proc s.f() -> i64 needs s.S { s.S.take() + s.S.now() + s.S.tak() }
";
    let names = Names::of(text.into());
    let calls: Vec<(&str, bool)> =
        names.uses.iter().filter(|u| u.path.starts_with("s.S.")).map(|u| (u.path.as_str(), operation(&names, &u.path))).collect();
    assert_eq!(calls, [("s.S.take", true), ("s.S.now", true), ("s.S.tak", false)]);
    let mut globals = Globals::with_builtins();
    let text = "service S { take() -> i64 }\nproc f() -> i64 needs S { S.take() }\n";
    parse_file(&mut globals, 0, text, &ParseOptions { allow_builtin: true, visible: None }).expect("it parses");
    assert!(globals.kind("S").is_some() && globals.kind("S.take").is_none());
    assert!(operation(&Names::of(text.into()), "S.take"));
}

/// In the last arm `p => ..`, `p` is the value if the arm uses it. `p.f` is no use of it where that is the name of a
/// function: one before it, itself, one of the same group or one of another file. A constant `p.f` does not count.
#[test]
fn a_last_arm_is_a_constructor_beside_functions_that_begin_with_its_name() {
    let own = "import \"std/vec.vow\";
type Kind { raw, zlib, vec }
type P { p(n: i64), q(n: i64) }
fn vec.number(n: i64) -> i64 { n + 1 }
fn p.f(n: i64) -> i64 { n }
fn p.g(p: P) -> i64 { match p { p(n) => n, q(n) => n } }
";
    let constructor = [
        "fn t(k: Kind, n: i64) -> i64 { match k { raw => 0, zlib => 1, vec => if vec.number(n) == 3 { 2 } else { 3 } } }",
        "fn t(k: Kind, ref v: vec.Vec(i64)) -> i64 { match k { raw => 0, zlib => 1, vec => vec.len(v) } }",
        "fn vec.t(k: Kind, n: i64) -> i64 decreases n { match k { raw => 0, zlib => 1, vec => if 0 < n { vec.t(k, n - 1) } else { 7 } } }",
        "rec {
  proc t(k: Kind, n: i64) -> i64 { match k { raw => 0, zlib => 1, vec => if 0 < n { vec.u(k, n - 1) } else { 7 } } }
  proc vec.u(k: Kind, n: i64) -> i64 { if 0 < n { t(k, n - 1) } else { 0 } }
}",
    ];
    let value = [
        "fn t(a: P) -> i64 { match a { p(1) => 1, p => p.g(p) } }",
        "fn t(a: P) -> i64 { match a { p(1) => 1, p => p.f(match p { p(n) => n, q(n) => n }) } }",
        "fn t(a: P) -> i64 { match a { p(1) => 1, vec => p.g(vec) + vec.number(2) } }",
        "type R { r(n: i64) } fn t(a: R) -> i64 { match a { r(1) => 1, s => s.n } }",
        "type R { r(n: i64) } const s.n: i64 = 9; fn t(a: R) -> i64 { match a { r(1) => 1, s => s.n } }",
    ];
    for (rest, wholes) in constructor.iter().map(|t| (t, 0)).chain(value.iter().map(|t| (t, 1))) {
        let text = format!("{own}{rest}\n");
        let names = same_when_renamed(Path::new("small.vow"), &text);
        let found = names.binders.iter().filter(|b| b.scope.start > own.len() && ["p", "vec", "s"].contains(&&*b.name));
        assert_eq!(found.count(), wholes, "{rest}");
    }
}

/// A parameter that comes back from C with something else is also a field of the type of the results. One that comes back
/// alone is not, nor one of another function.
#[test]
fn what_comes_back_from_c() {
    let text = "extern \"C\" proc c.one(q: c.out(c.int)) = \"c\" \"one\";
extern \"C\" proc c.none(n: c.int, q: c.out(c.int)) -> Unit = \"c\" \"none\";
extern \"C\" proc c.two(p: c.out(c.int), q: c.inout(c.int)) where q < 5 = \"c\" \"two\";
extern \"C\" proc c.read(size: c.inout(c.size), ref a: Str, b: c.inout(Bytes(size)))
  -> option.Owned(
  c.string) where 0 < size = \"c\" \"read\";
extern proc h.f(q: i64) -> i64 = \"env\" \"f\";
proc f(q: i64) -> i64 { q }
";
    let names = Names::of(text.into());
    let results = |name: &str| {
        let item = names.sites[names.declared_index(name).expect("it is there")].item;
        names.results(item).into_iter().map(|(name, ty)| format!("{name}: {ty}")).collect::<Vec<_>>()
    };
    assert_eq!(results("c.two"), ["p: c.out(c.int)", "q: c.inout(c.int)"]);
    assert_eq!(results("c.read"), ["result: option.Owned( c.string)", "size: c.inout(c.size)", "b: c.inout(Bytes(size))"]);
    for other in ["c.one", "c.none", "h.f", "f"] {
        assert_eq!(results(other), Vec::<String>::new(), "{other}");
    }
    // In later types and conditions it is the same variable.
    let uses: Vec<&str> = names
        .uses
        .iter()
        .filter(|u| matches!(u.kind, UseKind::Path { variable: Some(v) } if matches!(names.binders[v].role, Role::Result(_))))
        .map(|u| u.path.as_str())
        .collect();
    assert_eq!(uses, ["q", "size", "size"]);
}

/// Whatever the text is, there are names, and all places are in it.
#[test]
fn places_are_in_the_text_whatever_it_is() {
    let all = programs();
    at_once(&[0, 1, 2, 3], |_, part| {
        let mut r = support::Random::new(*part as u64 + 11);
        for path in all.iter().skip(*part).step_by(4) {
            let start = std::fs::read_to_string(path).expect("a file");
            let mut text = start.clone();
            for step in 0..12 {
                // A piece of it, with mistakes.
                if step % 4 == 0 {
                    let mut ends = [r.below(start.len() + 1), r.below(start.len() + 1)];
                    ends.sort();
                    let ends = ends.map(|e| (0..=e).rev().find(|e| start.is_char_boundary(*e)).unwrap_or(0));
                    text = start[ends[0]..ends[1]].to_string();
                }
                text = support::edit(&text, &mut r).apply(&text);
                let names = Names::of(text.as_str().into());
                let inside = |r: &std::ops::Range<usize>| assert!(text.get(r.clone()).is_some(), "{r:?} in {text}");
                for s in &names.sites {
                    inside(&s.at);
                    inside(&s.whole);
                    names.comment_above(names.items[s.item].span.start);
                    names.signature(s.item);
                }
                for b in &names.binders {
                    inside(&b.at);
                    inside(&b.scope);
                    assert_eq!(text[b.at.clone()], b.name);
                }
                for u in &names.uses {
                    inside(&u.at());
                    assert!(u.parts.windows(2).all(|w| w[0].end < w[1].start));
                }
                for m in &names.matches {
                    inside(&m.value);
                    inside(&m.arms);
                }
                let at = (0..=r.below(text.len() + 1)).rev().find(|e| text.is_char_boundary(*e)).unwrap_or(0);
                names.variables_at(at);
                inside(&(0..vow_lsp::complete::closed(&text, at, true).len().min(at)));
            }
        }
    });
}

/// The table of what each word of `derive` writes is that of the compiler, but for helpers.
#[test]
fn derived_functions_are_those_of_the_compiler() {
    let own = "import \"std/vec.vow\";\nimport \"std/hash.vow\";\nimport \"std/json.vow\";
import \"std/gen.vow\";
type Plain { a(n: i64, b: Bool), b } derive (free, clone, eq, cmp, hash, show, json, gen, schema)
type Owned : Own { end, more(s: Str, next: Owned) } derive (free, clone, eq, cmp, hash, show, json, gen)
type Nested : Own { node(kids: vec.Vec(Nested)) } derive (free, clone, eq, cmp, hash, show, json, gen)
type Pair(A: Own, B: Type) : Own { pair(a: A, b: B) } derive (free, clone, eq, cmp, hash, show, json, gen, schema)
";
    let loaded = load::load("own.vow", Some(own.into()), FIRST_USER_FILE).expect("the text is given");
    let mut globals = Globals::with_builtins();
    for (i, (_, t)) in STD_FILES.iter().enumerate() {
        parse_file(&mut globals, i as u32, t, &ParseOptions { allow_builtin: true, visible: None }).expect("it parses");
    }
    let mut last = Vec::new();
    for n in &loaded.order {
        let options = ParseOptions { allow_builtin: true, visible: None };
        last =
            parse_file_expanding(&mut globals, *n, &loaded.file(*n).expect("a file").text, &options).unwrap_or_else(|e| panic!("{e:?}")).1;
    }
    // `schema` is refused for a type that contains itself: `Owned` and `Nested`.
    assert_eq!(last.len(), 4 * DERIVE_WORDS.len() - 2);
    let names = Names::of(own.into());
    let mut unsure: HashSet<String> = HashSet::new();
    for d in &last {
        let written: HashSet<String> = Names::of(d.text.as_str().into()).items.iter().filter_map(|i| i.name.clone()).map(|n| n.0).collect();
        let sites = names.sites.iter().filter(|s| s.at.start == d.span.start as usize && s.at.end == d.span.end as usize);
        let sites: HashMap<&str, SiteKind> = sites.map(|s| (s.name.as_str(), s.kind)).collect();
        assert_eq!(sites.len(), derived(&d.word).len());
        for (name, kind) in &sites {
            let there = written.contains(*name);
            assert!(there || *kind == SiteKind::Derived { certain: false }, "{name}");
            if there && *kind == (SiteKind::Derived { certain: false }) {
                unsure.insert(name.rsplit('.').next().unwrap_or_default().to_string());
            }
        }
        for name in written.iter().filter(|n| !sites.contains_key(n.as_str())) {
            let helper =
                ["Spine", "which", "eq_same"].iter().any(|h| name.ends_with(h)) || name.contains("_onto") || name.contains("_back");
            assert!(helper, "`{name}`, which `{}` writes, is not known", d.word);
        }
    }
    // Every name of the table is written for one of these types.
    let all = DERIVE_WORDS.iter().flat_map(|w| derived(w)).filter(|f| !f.1).count();
    assert_eq!(unsure.len(), all, "{unsure:?}");
}

#[test]
fn options_are_no_names_and_their_arguments_are() {
    let text = "type T : Own { a(x: Str @default(first) @tag.short(\"x\"), y: i64 @hidden) @alias(second) } @version(third) derive (free)";
    let names = Names::of(text.into());
    let uses: Vec<&str> = names.uses.iter().map(|u| u.path.as_str()).collect();
    assert_eq!(uses, ["Str", "first", "i64", "second", "third"]);
}
