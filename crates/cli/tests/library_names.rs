//! No program declares a name of the library (docs/LANGUAGE.md 4.1), whether or not anything loads the module that has it.

mod common;

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::time::Duration;

use common::{run_cmd, Out, TempDir};
use vow_cli::library_names::{all, module_of};
use vow_cli::{check_loaded, load, new_checker, parse_loaded, FIRST_USER_FILE, STD_FILES, STD_MODULES, WINDOW_MODULES};

struct World(TempDir);

impl World {
    fn new(name: &str, files: &[(&str, &str)]) -> World {
        let world = World(TempDir::new(name));
        files.iter().for_each(|(name, text)| drop(world.put(name, text)));
        world
    }

    fn put(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.path(name);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        std::fs::write(&path, text).expect("a file");
        path
    }

    fn vow(&self, args: &[&str]) -> Out {
        let mut c = Command::new(common::vow_bin());
        run_cmd(c.args(args).current_dir(&self.0 .0).env("VOW_CACHE_DIR", self.0.path("cache")), Duration::from_secs(120))
    }

    fn ok(&self, args: &[&str]) -> String {
        let out = self.vow(args);
        assert_eq!(out.status, Some(0), "{args:?}: {}{}", out.stdout, out.stderr);
        out.stdout + &out.stderr
    }

    /// The names that `vow check` says to be the library's, and all that it says.
    fn taken(&self, file: &str) -> (Vec<String>, String) {
        let out = self.vow(&["check", file]);
        let said = out.stdout + &out.stderr;
        assert_eq!(out.status, Some(1), "{said}");
        let of = |l: &str| Some(l.split_once("error[E1003]: duplicate declaration: ")?.1.split('`').nth(1)?.to_string());
        (said.lines().filter_map(of).collect(), said)
    }
}

/// The codes and messages that the front end has for `text` at `path`.
fn front(path: &str, text: &str) -> Vec<(&'static str, String)> {
    let loaded = load::load_to_read(path, Some(text.to_string()), FIRST_USER_FILE, &|_| None).expect("loads");
    parse_loaded(&loaded).diags.into_iter().map(|d| (d.code, d.message)).collect()
}

fn modules() -> impl Iterator<Item = (&'static str, &'static str)> {
    let always = STD_FILES.iter().map(|(path, text)| (path.strip_prefix("<std>/").expect("of the library"), *text));
    always.chain(STD_MODULES.iter().chain(WINDOW_MODULES).copied())
}

/// Each kind of declaration, of a module that the program imports, one that is there for another one, and one that nobody loads.
#[test]
fn every_kind_of_declaration() {
    let w = World::new("names-kinds", &[]);
    for (text, name, file) in [
        ("fn heap.len(n: i64) -> i64 { n }", "heap.len", "heap.vow"),
        ("proc fs.read(n: i64) -> i64 { n }", "fs.read", "fs.vow"),
        ("export fn heap.len(n: i64) -> i64 { n }", "heap.len", "heap.vow"),
        ("rec {\n  fn one(n: i64) -> i64 decreases n { if 0 < n { heap.len(n - 1) } else { 0 } }\n  fn heap.len(n: i64) -> i64 decreases n { if 0 < n { one(n - 1) } else { 0 } }\n}", "heap.len", "heap.vow"),
        ("type vec.Vec(T: Type) { mk(x: T) }", "vec.Vec", "vec.vow"),
        ("type u64 { mk(n: i64) } derive (eq, show)", "u64", "u64.vow"),
        ("type i128 = i64 where 0 <= self", "i128", "i128.vow"),
        ("axiom path.is_absolute: Eq(i64, 1, 1);", "path.is_absolute", "path.vow"),
        ("const heap.len: i64 = 3;", "heap.len", "heap.vow"),
        ("const heap.len: vec.Table(i64, 1) = [3];", "heap.len", "heap.vow"),
        ("extern proc path.stem(n: i64) -> i64 = \"host\" \"stem\";", "path.stem", "path.vow"),
        ("extern \"C\" type heap.Heap;", "heap.Heap", "heap.vow"),
        ("extern \"C\" proc heap.len(n: c.int) = \"m\" \"len\";", "heap.len", "heap.vow"),
        ("service heap.len { put(n: i64) -> Unit = io.print_i64 }", "heap.len", "heap.vow"),
        ("interface heap.len(T: Type) { fn a(x: T) -> i64; }", "heap.len", "heap.vow"),
        // A constructor or a function of a type, under a name of the library that is no type there.
        ("type path { stem(n: i64), other }", "path.stem", "path.vow"),
        // What comes with a declaration: the lemma of a measure is a name like any other.
        ("fn sqlite.page_size(n: i64) -> i64 { n }", "sqlite.page_size", ""),
        // Some of them no program can import.
        ("fn mac.app(n: i64) -> i64 { n }", "mac.app", "ui/mac.vow"),
        ("fn dom.start(n: i64) -> i64 { n }", "dom.start", "ui/dom.vow"),
        // These are always there.
        ("fn Str.len(n: i64) -> i64 { n }", "Str.len", "builtins.vow"),
        ("proc io.print_str(n: i64) -> i64 { n }", "io.print_str", "builtins.vow"),
    ] {
        if file.is_empty() {
            assert_eq!(module_of(name), None, "a name for the control");
            w.put("a.vow", &format!("{text}\nproc main() -> i64 {{ 0 }}\n"));
            w.ok(&["check", "a.vow"]);
            continue;
        }
        for before in ["", "import \"std/deque.vow\";\n", "import \"std/heap.vow\";\nimport \"std/path.vow\";\nimport \"std/fs.vow\";\n"] {
            w.put("a.vow", &format!("{before}{text}\nproc main() -> i64 {{ 0 }}\n"));
            let (names, said) = w.taken("a.vow");
            assert_eq!(names.first().map(String::as_str), Some(name), "{before}{text}\n{said}");
            assert!(said.contains(&format!("which the library declares in std/{file}")), "{said}");
            // One error for one name.
            assert_eq!(said.matches(&format!("found `{name}`")).count(), 1, "{said}");
        }
    }
}

/// In `extern "C"` such a word is a type of C, also where a program has a type with that name: `c.int` would mean two things.
#[test]
fn the_words_of_c() {
    let w = World::new("names-c", &[("vow.pkg", "package c\nversion 0.1.0\nffi\n")]);
    let main = "extern \"C\" proc c.abs(n: c.int) -> c.int = \"c\" \"abs\";\nproc main() -> i64 { c.abs(0 - 3) }\n";
    w.put("a.vow", main);
    w.ok(&["check", "a.vow"]);
    for (word, _) in vow_syntax::C_WORDS {
        w.put("a.vow", &format!("type {word} = i64 where self == 5\n{main}"));
        let (names, said) = w.taken("a.vow");
        assert_eq!(names, [*word], "{said}");
        assert!(said.contains("a word of `extern \"C\"`") && said.contains(&format!("such as `my_{word}`")), "{said}");
    }
    w.put("a.vow", &format!("type c {{ int(n: i64), other }}\n{main}"));
    assert_eq!(w.taken("a.vow").0, ["c.int"]);
    // The name that is proposed is free.
    w.put("a.vow", "fn my_c.int(n: i64) -> i64 { n }\nfn c.int(n: i64) -> i64 { n }\nfn my_my_c.int(n: i64) -> i64 { n }\n");
    let (_, said) = w.taken("a.vow");
    assert!(said.contains("such as `my_my_my_c.int`"), "{said}");
}

/// What begins a window has a name that no program can take, so `window.start` is free. Windows has no `--window`.
#[test]
#[cfg(not(windows))]
fn a_window_begins_under_a_name_of_the_library() {
    let w = World::new("names-window", &[]);
    let page = include_str!("ui/window.vow");
    w.put("a.vow", &format!("{page}\nproc window.start() -> Bool {{ true }}\n"));
    w.ok(&["check", "--window", "a.vow"]);
    w.put("a.vow", &format!("{page}\nproc std.window.start() -> Bool {{ true }}\n"));
    let out = w.vow(&["check", "--window", "a.vow"]);
    assert!(out.status == Some(1) && (out.stdout + &out.stderr).contains("E1011"), "the name can be taken");
}

/// The error says both ways out, and the other name is free.
#[test]
fn what_the_error_says() {
    let w = World::new("names-says", &[]);
    let main = "fn heap.len(n: i64) -> i64 { n }\nfn heap.weight(n: i64) -> i64 { heap.len(n) }\nproc main() -> i64 { heap.weight(0) }\n";
    let says = |before: &str, main: &str| {
        w.put("a.vow", &format!("{before}{main}"));
        let (names, said) = w.taken("a.vow");
        // What uses it is no error, and neither is another name with the same first word.
        assert_eq!(names, ["heap.len"], "{said}");
        assert!(said.contains("1 error(s)"), "{said}");
        said
    };
    let import = "hint: `import \"std/heap.vow\";` and use what is there, or call yours another name, such as";
    let said = says("", main);
    assert!(said.contains(&format!("{import} `my_heap.len`\n")), "{said}");
    let said = says("import \"std/deque.vow\";\n", main);
    assert!(said.contains(&format!("{import} `my_heap.len`\n")), "{said}");
    let said = says("import \"std/heap.vow\";\n", main);
    assert!(said.contains("hint: use what is there, or call yours another name, such as `my_heap.len`\n"), "{said}");
    for other in [format!("fn my_heap.len(n: i64) -> i64 {{ n }}\n{main}"), format!("{main}fn my_heap.len(n: i64) -> i64 {{ n }}\n")] {
        let said = says("", &other);
        assert!(said.contains(&format!("{import} `my_my_heap.len`\n")), "{said}");
    }
    // The advice works.
    w.put("a.vow", &main.replace("heap.len", "my_heap.len"));
    w.ok(&["run", "a.vow"]);
    let out = w.vow(&["check", "--json", "a.vow"]);
    assert_eq!(out.status, Some(0));
    // What no program can import is no advice.
    w.put("a.vow", "fn mac.app(n: i64) -> i64 { n }\nproc main() -> i64 { 0 }\n");
    let (_, said) = w.taken("a.vow");
    assert!(said.contains("hint: call yours another name, such as `my_mac.app`\n"), "{said}");
    assert!(w.ok(&["guide", "E1003"]).contains("std/heap.vow"));
}

/// Whatever file of a program declares it, and in whatever order the files are checked and kept.
#[test]
fn in_every_file_of_a_program() {
    let own = "fn vec.table_one(ghost T: Type, x: i64) -> i64 { x }\n";
    let main = "import \"near.vow\";\nproc main() -> i64 { 0 }\n";
    let w = World::new(
        "names-files",
        &[("far.vow", "fn far.x(n: i64) -> i64 { n }\n"), ("near.vow", "import \"far.vow\";\n"), ("a.vow", main)],
    );
    w.ok(&["check", "a.vow"]);
    w.ok(&["check", "a.vow"]);
    w.put("far.vow", own);
    for _ in 0..2 {
        assert_eq!(w.taken("a.vow").0, ["vec.table_one"]);
    }
    w.put("far.vow", &own.replace("vec.", "far."));
    w.ok(&["check", "a.vow"]);
    // A package is a program, too, and what it declares for others begins with its own name.
    w.put("vow.pkg", "package shop\nversion 0.1.0\n");
    w.put("a.vow", &format!("{own}proc main() -> i64 {{ 0 }}\n"));
    assert_eq!(w.taken("a.vow").0, ["vec.table_one"]);
}

/// What a `derive` of the program writes is a text of the program.
#[test]
fn what_a_derive_of_the_program_writes() {
    let derive = "import \"std/derive.vow\";\nproc make.derive(ref d: derive.Data) -> derive.Made {\n  \
                  derive.Made.made(\"\", $\"fn heap.len(n: i64) -> i64 {{ n }}\\n\")\n}\n";
    let main = "import \"make.vow\";\ntype T { t(n: i64) } derive (make)\nproc main() -> i64 { 0 }\n";
    let w = World::new("names-derive", &[("make.vow", derive), ("a.vow", main)]);
    let out = w.vow(&["check", "a.vow"]);
    assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
    let right = derive.replace("heap.len", "{d.name}.len");
    w.put("make.vow", &right);
    w.ok(&["check", "a.vow"]);
    // One with a name of the library in its own file is not run: what it writes would be an error.
    let wrong = right.replace("{{ n }}", "{{ not_there }}");
    w.put("make.vow", &wrong);
    let out = w.vow(&["check", "a.vow"]);
    assert!(out.status == Some(1) && (out.stdout + &out.stderr).contains("not_there"), "it runs");
    w.put("make.vow", &format!("{wrong}fn heap.len(n: i64) -> i64 {{ n }}\n"));
    let (names, said) = w.taken("a.vow");
    assert_eq!(names, ["heap.len"], "{said}");
    assert!(!said.contains("E2") && !said.contains("not_there"), "{said}");
}

/// The library means its own `vec.Vec` and `vec.table_one` by a literal, so a program has none.
#[test]
fn a_literal_has_one_meaning() {
    let head = "type vec.Vec(T: Type) { mk(x: T) }\nfn vec.Table(T: Type, n: i64) -> Type { vec.Vec(T) }\n\
                fn vec.table_none(ghost T: Type) -> vec.Table(i64, 0) { vec.Vec.mk(i64, 9) }\n\
                fn vec.table_one(ghost T: Type, x: T) -> vec.Table(T, 1) { vec.Vec.mk(T, x) }\n";
    let w = World::new("names-literal", &[]);
    for literal in ["", "const LIMITS: vec.Table(i64, 1) = [7];\n", "const LIMITS: vec.Table(i64, 0) = [];\n"] {
        w.put("a.vow", &format!("{head}{literal}proc main() -> i64 {{ 0 }}\n"));
        assert_eq!(w.taken("a.vow").0, ["vec.Vec", "vec.Table", "vec.table_none", "vec.table_one"]);
    }
    let own = "fn vec.table_one(ghost T: Type, x: i64) -> vec.Table(i64, 1) { vec.push(vec.new(i64), 0 - x) }\n";
    let main = "const LIMITS: vec.Table(i64, 1) = [7];\nproc main() -> i64 { LIMITS[0] }\n";
    for before in ["import \"std/vec.vow\";\n", "import \"std/deque.vow\";\n"] {
        w.put("a.vow", &format!("{before}{own}{main}"));
        assert_eq!(w.taken("a.vow").0, ["vec.table_one"]);
    }
    w.put("a.vow", &format!("import \"std/vec.vow\";\n{main}"));
    assert_eq!(w.vow(&["run", "a.vow"]).status, Some(7));
}

/// Every name is found in the table, and nothing beside it.
#[test]
fn the_table_is_searched_right() {
    let names: BTreeMap<&str, &str> = all().collect();
    assert_eq!(names.len(), all().count());
    assert!(names.len() > 15_000, "{}", names.len());
    for (name, file) in &names {
        assert_eq!(module_of(name), Some(*file), "{name}");
        for other in [&name[..name.len() - 1], &format!("{name}a"), &format!("{name}."), &format!("{name} "), &format!("{name} {file}")] {
            assert_eq!(module_of(other), names.get(other).copied(), "{other}");
        }
    }
    for other in ["", "\n", " ", "!", "~", "\u{10ffff}", "é", "zzzz", "A"] {
        assert_eq!(module_of(other), None, "{other}");
    }
}

/// A file of the library can be checked as it is, wherever it is kept. One that was edited is told from that.
#[test]
fn a_file_of_the_library_as_the_root() {
    let w = World::new("names-root", &[]);
    let main = |text: &str| {
        check_loaded(
            new_checker(true, true),
            &load::load(&w.put("std/some.vow", text).to_string_lossy(), None, FIRST_USER_FILE).expect("loads"),
        )
    };
    for module in ["option.vow", "path.vow", "http.vow", "ui/dom.vow"] {
        let text = modules().find(|m| m.0 == module).expect("a module").1;
        let c = main(text);
        assert!(c.ok(), "{module}: {:?}", c.diags);
    }
    for (module, text) in modules() {
        let elsewhere = ["std.vow", "option.vow", "heap.vow", "fs.vow", "ui/dom.vow", "ui/window.vow"].contains(&module);
        for path in [Some(format!("std/{module}")), elsewhere.then(|| "x.vow".to_string())].into_iter().flatten() {
            let codes = front(&path, text);
            // `std/builtins.vow` is there already, which is another error of the same code.
            assert!(
                codes.iter().all(|(_, m)| !m.contains("which the library declares") && !m.contains("an edited copy")),
                "{path}: {codes:?}"
            );
        }
        let edited = format!("{text}\n// One more line.\n");
        // All that is said, and once.
        let codes = front(&format!("std/{module}"), &edited);
        let names = all().filter(|(_, m)| *m == module).count();
        let copy = format!("and this file is an edited copy of its std/{module}");
        // `ui/window.vow` has the names of `ui/dom.vow`.
        let [(_, said)] = &codes[..] else { panic!("{module}, {names} names: {codes:?}") };
        assert!(said.ends_with(&copy), "{said}");
        // Elsewhere it is a program that has these names. Those of `std.vow` are reserved.
        if elsewhere {
            let codes = front("x.vow", &edited);
            let refused = |(c, m): &(&str, String)| match module {
                "std.vow" => *c == "E1011",
                _ => *c == "E1003" && m.contains("which the library declares in std/"),
            };
            assert!(codes.iter().any(refused), "{module}: {codes:?}");
        }
    }
    // What is said of an edited copy, and a file of one's own at such a place.
    let text = modules().find(|m| m.0 == "option.vow").expect("a module").1;
    w.put("std/option.vow", &format!("{text}// One more line.\n"));
    w.put("std/heap.vow", "fn shop.x(n: i64) -> i64 { n }\nproc main() -> i64 { 0 }\n");
    let (_, said) = w.taken("std/option.vow");
    assert!(said.contains("1 error(s)") && said.contains("build it again to check this one"), "{said}");
    assert!(said.contains("a place that does not end in `std/option.vow`"), "{said}");
    w.ok(&["check", "std/heap.vow"]);
    // The parser has errors of its own there, which the constant would take away.
    let arms = (0..5).map(|i| format!("other.Kind.a{i} => {i}, ")).collect::<String>();
    let two = format!("const option.limit: i64 = 1;\nfn option.of(n: i64) -> i64 {{ match n {{ {arms}option.limit => 5, _ => 6 }} }}\n");
    let codes = front("std/option.vow", &format!("{text}{two}"));
    assert_eq!(codes.iter().filter(|(_, m)| m.contains("an edited copy")).count(), 1, "{codes:?}");
}

/// A name that stands there itself has its error, also below a type that has one. What the type brings with it has none.
#[test]
fn names_below_one_of_the_library() {
    let own = |text: &str| {
        let all = front("a.vow", text).into_iter().filter(|(c, _)| *c == "E1003");
        all.map(|(_, m)| m.split('`').nth(1).expect("a name").to_string()).collect::<Vec<_>>()
    };
    let (of, below) = all()
        .filter(|(n, _)| n.starts_with(|c: char| c.is_ascii_lowercase()) && !n.ends_with(".unfold"))
        .find_map(|(n, _)| {
            let of = n.rsplit_once('.')?.0;
            let is_type = of.rsplit('.').next()?.starts_with(|c: char| c.is_ascii_uppercase());
            (is_type && module_of(of).is_some() && n.rsplit('.').next()?.starts_with("eq")).then_some((of, n))
        })
        .expect("a function that is named after its type");
    assert_eq!(own(&format!("type {of} {{ one }}\nfn {below}(n: i64) -> i64 {{ n }}\n")), [of, below]);
    assert_eq!(own("type option.Option { none, some(value: i64) }\n"), ["option.Option"]);
    // Also where what stands there is as long as the name that it brings.
    assert_eq!(own("fn heap.up(abcdefghijklmn: i64) -> i64 decreases abcdefghijklmn { 0 }\n"), ["heap.up"]);
}

/// The hint to import a module stands only at a name that the module has: not at one that is only below a type of it.
#[test]
fn the_hint_to_import_names_only_what_is_there() {
    let dir = common::TempDir::new("import-hint");
    let file = dir.path("a.vow");
    for (name, there) in [("text.List.cons", true), ("text.drop_list", true), ("text.List.free", false), ("text.List.weight", false)] {
        std::fs::write(&file, format!("proc main() {{ let x = {name}; }}\n")).expect("a file");
        let out = common::vow(&["check", common::s(&file)]);
        let hint = format!("`{name}` is in the standard library; add `import \"std/text.vow\";`");
        assert!(out.status == Some(1) && out.stderr.contains("E1001"), "{}", out.stderr);
        assert_eq!(out.stderr.contains(&hint), there, "{name}:\n{}", out.stderr);
    }
}
