use super::*;

/// The code of `vproto` against `protoc`: whole messages, two behind each other, and damaged ones.
#[test]
fn vproto_writes_code_that_reads_and_writes_what_protoc_does() {
    let (top, files) = place("vproto");
    let copy = copy_program(&top, &files);
    compare("vproto", &files, false, 1, || Command::new(&copy));
    let module = top.path("copy.wasm");
    compile(&files.join("copy.vow"), &module, &["--target", "wasm"]);
    compare("vproto", &files, false, 4, || in_engine("node", &module));
}

/// The files and the program of the README, and what it says that it prints.
#[test]
fn the_example_of_vproto_runs() {
    let (top, files) = place("vproto_readme");
    let exe = top.path("vproto");
    build("vproto", &exe, &[]);
    let readme = std::fs::read_to_string(root().join("apps/vproto/README.md")).expect("the README");
    let block = |from: &str| {
        let start = readme.find(from).unwrap_or_else(|| panic!("{from}"));
        let text = &readme[start..];
        &text[..text.find("```").expect("an end")]
    };
    let proto = block("syntax = \"proto3\"");
    std::fs::write(files.join("shop.proto"), proto).expect("a file");
    let (out, err, status) = say(&mut Command::new(&exe), &["shop.proto"], b"", &files);
    assert_eq!((err.as_str(), status), ("", Some(0)));
    for part in block("type shop.State").split("\n\n") {
        assert!(out.contains(part.trim_end()), "{part}\n{out}");
    }
    assert!(!out.contains(" \n") && !out.contains('\t'), "{out}");
    std::fs::write(files.join("shop.vow"), &out).expect("a file");
    std::fs::write(files.join("main.vow"), block("import \"shop.vow\"")).expect("a file");
    let program = top.path("main");
    compile(&files.join("main.vow"), &program, &[]);
    let got = say(&mut Command::new(&program), &[], b"", &files);
    assert_eq!(got, (block("Ada, PAID").to_string(), String::new(), Some(0)));
}

/// Names that Vow has a meaning for, types that have each other in them, files that import each other, and `--derive`.
#[test]
fn vproto_writes_code_that_checks_for_odd_files() {
    let (top, files) = place("vproto_odd");
    let exe = top.path("vproto");
    build("vproto", &exe, &[]);
    let odd = "syntax = \"proto3\"; package if.b; import \"two.proto\"; import \"google/protobuf/struct.proto\";
        enum fn { ref = 0; Str = 1; }
        message match { fn let = 1; string i64 = 2; repeated Str Str = 3; oneof loop { i.Tree none = 4; bool proc = 5; } }
        message Str { match x = 1; map<string, match> vec = 2; google.protobuf.Struct any = 3; bool Bool = 4; double f64 = 5; }";
    std::fs::write(files.join("one.proto"), odd).expect("a file");
    let two = "syntax = \"proto2\"; package i; import \"one.proto\"; message Tree { repeated Leaf kids = 1; optional bytes b = 536870911; }
        message Leaf { required Tree up = 1; optional Leaf.In n = 2; message In { optional Leaf l = 1; } }";
    std::fs::write(files.join("two.proto"), two).expect("a file");
    let say = |args: &[&str]| say(&mut Command::new(&exe), args, b"", &files);
    let names: [&[&str]; 3] = [&[], &["--derive", "clone,eq"], &["--name", "a.b"]];
    for more in names {
        let (out, err, status) = say(&[&["one.proto"], more].concat());
        assert_eq!((err.as_str(), status), ("", Some(0)), "{more:?}");
        let source = files.join("odd.vow");
        std::fs::write(&source, out + "\nproc main() -> i64 { 0 }\n").expect("a file");
        let checked = run_cmd(Command::new(vow_bin()).args(["check", s(&source)]), Duration::from_secs(600));
        assert_eq!(checked.status, Some(0), "{more:?}\n{}", checked.stderr);
    }
}

#[test]
fn vproto_says_what_is_wrong() {
    let (top, files) = place("vproto_wrong");
    let exe = top.path("vproto");
    build("vproto", &exe, &[]);
    let say = |args: &[&str]| say(&mut Command::new(&exe), args, b"", &files);
    let fails = |args: &[&str], why: &str| {
        let (out, err, status) = say(args);
        assert_eq!((out.as_str(), err.as_str(), status), ("", format!("vproto: {why}\n").as_str(), Some(1)), "{args:?}");
    };
    let write = |name: &str, s: &str| std::fs::write(files.join(name), s).expect("a file");
    std::fs::create_dir(files.join("in")).expect("a directory");
    write("a.proto", "syntax = \"proto3\";\nimport \"b.proto\";\nmessage A { B b = 1; }\n");
    fails(&["a.proto"], "a.proto: the file b.proto, which it imports, is not there; -I DIR says where to look");
    fails(&["none.proto"], "none.proto: No such file or directory");
    write("in/b.proto", "syntax = \"proto3\";\nmessage B {\n  C c = 1;\n}\n");
    let (_, err, status) = say(&["a.proto", "-I", "in"]);
    assert!(status == Some(1) && err.contains('C'), "{err}");
    write("in/b.proto", "syntax = \"proto3\";\n\nmessage B { int32 = 1; }\n");
    let (_, err, status) = say(&["a.proto", "-I", "in"]);
    assert!(status == Some(1) && err.starts_with("vproto: in/b.proto:3: "), "{err}");
    write("in/b.proto", "syntax = \"proto3\";\nmessage B { int32 n = 1; }\n");
    assert_eq!(say(&["a.proto", "-I", "in"]).2, Some(0));
    // Nothing of a file with an error is written, and the old one stays.
    write("old.vow", "// old\n");
    write("bad.proto", "message {");
    assert_eq!(say(&["bad.proto", "-o", "old.vow"]).2, Some(1));
    assert_eq!(std::fs::read_to_string(files.join("old.vow")).expect("a file"), "// old\n");
    // Names and words for `derive` that would put something else into the program.
    for wrong in ["a) ; proc x(", "1a", "a..b", ".a", ""] {
        assert_eq!(say(&["a.proto", "-I", "in", "--name", wrong]).2, Some(1), "{wrong}");
        assert_eq!(say(&["a.proto", "-I", "in", "--derive", &format!("eq,{wrong}/")]).2, Some(1), "{wrong}");
    }
    assert_eq!(say(&[]).2, Some(2));
    // Names with a point, which only a package and the name of a type have.
    for wrong in [
        "message A.B {}",
        "message A { int32 a.b = 1; }",
        "enum E { a.b = 0; }",
        "message A { oneof a.b { int32 c = 1; } }",
        "package a..b;",
        "package a.1b;",
    ] {
        write("bad.proto", &format!("syntax = \"proto3\"; {wrong}"));
        assert_eq!(say(&["bad.proto"]).2, Some(1), "{wrong}");
    }
    // A byte order mark is no part of the file.
    write("mark.proto", "\u{feff}syntax = \"proto3\"; package shop; message B { int32 n = 1; }\n");
    assert!(say(&["mark.proto"]).0.contains("type shop.B : Own"));
    // Too much of something.
    let chain: String = (0..200_000).map(|n| format!("message M{n} {{ M{} a = 1; }}\n", n + 1)).collect();
    write("deep.proto", &format!("syntax = \"proto3\"; {chain} message M200000 {{}}"));
    fails(&["deep.proto"], "more than 1000 messages have each other in them, one in the next");
    let list = |n: i32, of: &str| (0..n).map(|i| format!("{of}{i} = {i}; ").replace("= 0;", "= 9999;")).collect::<String>();
    write("wide.proto", &format!("syntax = \"proto3\"; message M {{ {} }}", list(1001, "int32 f")));
    fails(&["wide.proto"], "M has 1001 fields, and 1000 are the most");
    write("wide.proto", &format!("syntax = \"proto3\"; message M {{ oneof k {{ {} }} }}", list(101, "int32 f")));
    fails(&["wide.proto", "--derive", "eq"], "M.k has 101 fields, and 100 are the most with this --derive");
    write("wide.proto", &format!("syntax = \"proto3\"; package a; enum E {{ Z = 0; {} }}", list(101, "V")));
    assert_eq!(say(&["wide.proto", "--derive", "eq,show"]).2, Some(0));
    fails(&["wide.proto", "--derive", "cmp"], "a.E has 102 values, and 100 are the most with this --derive");
    fails(&["mark.proto", "--derive", "sho"], "--derive: 'sho' is none of free, clone, eq, cmp, hash, show, json and gen");
}

/// The name of a file stands in the first line of the code: a line feed in it does not begin a line there, and no byte is one that is not UTF-8.
#[test]
#[cfg(target_os = "linux")]
fn the_name_of_a_file_stays_in_its_line() {
    use std::os::unix::ffi::OsStrExt;
    let (top, files) = place("vproto_line");
    let exe = top.path("vproto");
    build("vproto", &exe, &[]);
    let name = std::ffi::OsStr::from_bytes(b"a\nfn evil() -> i64 { 1 }\r\xff\\.proto");
    std::fs::write(files.join(name), "syntax = \"proto3\"; message B { int32 n = 1; }\n").expect("a file");
    let out = Command::new(&exe).arg(name).current_dir(&files).output().expect("start");
    let text = String::from_utf8(out.stdout).expect("UTF-8");
    assert_eq!(text.lines().next(), Some("// Written by vproto from a\\x0afn evil() -> i64 { 1 }\\x0d\\xff\\.proto. Do not edit."));
    let source = files.join("made.vow");
    std::fs::write(&source, &text).expect("a file");
    let checked = run_cmd(Command::new(vow_bin()).args(["check", s(&source)]), Duration::from_secs(300));
    assert_eq!(checked.status, Some(0), "{}", checked.stderr);

    // And in the line of a message, where nothing of it does anything to a terminal.
    std::fs::write(files.join(name), "syntax = \"proto3\"; message {").expect("a file");
    let shown = "a?fn evil() -> i64 { 1 }??\\.proto";
    for (args, why) in [
        (vec![name], format!("vproto: {shown}:1:")),
        (vec![name, "-I".as_ref(), name], "vproto: ".to_string()),
        (vec!["b\nc.proto".as_ref()], "vproto: b?c.proto".to_string()),
        (vec!["--b\x1b[2J".as_ref()], "vproto: ".to_string()),
        (vec!["ok.proto".as_ref(), "-o".as_ref(), "no\nsuch/x".as_ref()], "vproto: no?such/x: ".to_string()),
    ] {
        std::fs::write(files.join("ok.proto"), "syntax = \"proto3\";").expect("a file");
        let out = Command::new(&exe).args(&args).current_dir(&files).output().expect("start");
        let err = String::from_utf8(out.stderr).expect("UTF-8");
        assert!(err.starts_with(&why) && err.ends_with('\n') && out.status.code() != Some(0), "{args:?}: {err}");
        assert!(err.lines().count() <= 2 && !err.contains("\nfn") && !err.contains(['\r', '\x1b']), "{args:?}: {err}");
    }
}

// ----- Whatever vproto accepts gives Vow that checks -----

/// The files of the library that the code of `vproto` can import, with those that they import.
fn library() -> Vec<String> {
    let mut left: Vec<PathBuf> = ["std", "builtins", "json", "option", "protobuf", "text", "vec", "gen", "hash"]
        .map(|m| root().join(format!("std/{m}.vow")))
        .to_vec();
    let mut seen = std::collections::BTreeMap::new();
    while let Some(file) = left.pop() {
        if seen.contains_key(&file) {
            continue;
        }
        let text = std::fs::read_to_string(&file).expect("a file of the library");
        for line in text.lines().filter_map(|l| l.strip_prefix("import \"")) {
            let name = &line[..line.find('"').expect("a quote")];
            let base = if name.starts_with("std/") { root() } else { file.parent().expect("a directory").to_path_buf() };
            left.push(base.join(name));
        }
        seen.insert(file, text);
    }
    seen.into_values().collect()
}

/// What the names of the library begin with, and the names that Vow has without a file.
fn first_parts() -> Vec<String> {
    let mut names: std::collections::BTreeSet<String> = ["Bool", "Unit", "Eq", "refl"].map(String::from).into();
    for text in library() {
        for line in text.lines() {
            let mut words = line.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).filter(|w| !w.is_empty());
            let declares = |w: &&str| ["type", "fn", "proc", "axiom", "const", "service", "law"].contains(w);
            let before = |w: &&str| ["builtin", "export", "extern", "opaque", "rec"].contains(w);
            let at_start = !line.starts_with("    ") && !line.trim_start().starts_with("//");
            let mut word = words.next();
            while word.as_ref().is_some_and(before) {
                word = words.next();
            }
            if at_start && word.as_ref().is_some_and(declares) {
                names.extend(words.next().map(String::from));
            }
        }
    }
    names.into_iter().collect()
}

/// Names that mean something in Vow or in the code of `vproto`, now or once.
fn hostile_names() -> Vec<String> {
    let words = "type fn proc axiom ghost let match with as returns if else true false Type Own ref loop continue break auto import extern export \
        builtin decreases in for where rec derive service const needs bench test opaque law self print print_line \
        s x n v f i o t to from out depth why value next number wire part got bad old other a0 a1 has0 p0 k kind _ __ a_ s_ type_ x_ a0_ Order Order_ \
        message none some ok error empty push write read read_onto free clone eq eq_true cmp hash show to_json from_json gen of values \
        part0 part0_ take take_ take0 put put0_ whole_ join has fresh is_other has_ google option vec std json key Key message_ none_ free_ \
        optional repeated required syntax package oneof enum map extend rpc stream double string bool bytes int32";
    let mut all: Vec<String> = words.split_whitespace().map(String::from).collect();
    all.extend(first_parts());
    all.sort();
    all.dedup();
    all
}

/// A program that reads each message of the code from no bytes, puts it into a vector, writes it and frees it.
fn use_all(made: &str) -> String {
    let names = made.lines().filter_map(|line| line.strip_prefix("proc ")?.split_once(".read_onto(").map(|x| x.0));
    let (mut procs, mut calls) = (String::new(), String::new());
    for (n, name) in names.enumerate() {
        procs += &format!(
            "proc use{n}_() -> Unit {{
  match {name}.read(\"\") {{
    ok(x_) => {{
      let v_ = vec.push(vec.new({name}), x_);
      for y_ in v_ {{ let s_ = {name}.write(y_); Str.drop(s_) }};
      vec.drain(v_, {name}.free)
    }},
    error(why_) => Str.drop(why_),
  }}
}}\n"
        );
        calls += &format!("  use{n}_();\n");
    }
    format!("import \"made.vow\";\nimport \"std/vec.vow\";\n{procs}proc main() -> i64 {{\n{calls}  0\n}}\n")
}

/// Files with their names, the first of which is given to `vproto`, and options for it.
type Job = (Vec<(String, String)>, Vec<String>);

/// `vproto` and then `vow check` for each of the jobs, four at a time: the files of a job stand in a directory of its own. What does not check, or is
/// refused although `may_fail` is not set.
fn check_all(exe: &Path, files: &Path, jobs: &[Job], may_fail: bool) -> usize {
    let next = AtomicUsize::new(0);
    let refused = AtomicUsize::new(0);
    let work = || loop {
        let at = next.fetch_add(1, Ordering::Relaxed);
        let Some((texts, options)) = jobs.get(at) else { return };
        let dir = files.join(format!("job{at}"));
        std::fs::create_dir_all(&dir).expect("a directory");
        for (name, text) in texts {
            std::fs::write(dir.join(name), text).expect("a file");
        }
        let args: Vec<&str> = [texts[0].0.as_str(), "-o", "made.vow"].into_iter().chain(options.iter().map(String::as_str)).collect();
        let (out, err, status) = say(&mut Command::new(exe), &args, b"", &dir);
        assert_eq!(out, "", "{dir:?}");
        if status == Some(0) {
            let made = dir.join("made.vow");
            let checked = run_cmd(Command::new(vow_bin()).args(["check", s(&made)]), Duration::from_secs(300));
            let first: String = checked.stderr.lines().take(12).collect::<Vec<_>>().join("\n");
            assert_eq!(checked.status, Some(0), "{dir:?} {options:?}\n{first}\n{}", &texts[0].1[..texts[0].1.len().min(2000)]);
            // The compiler refuses some programs that check, because a value or a proc is too large. So a program with all of it is built, too.
            std::fs::write(dir.join("use.vow"), use_all(&std::fs::read_to_string(&made).expect("the code"))).expect("a file");
            let program = dir.join("use");
            let built =
                run_cmd(Command::new(vow_bin()).args(["build", s(&dir.join("use.vow")), "-o", s(&program)]), Duration::from_secs(300));
            let last = built.stderr.lines().rev().take(3).collect::<Vec<_>>().join("\n");
            assert_eq!(built.status, Some(0), "{dir:?} {options:?}\n{last}\n{}", &texts[0].1[..texts[0].1.len().min(2000)]);
            let ran = run_cmd(&mut Command::new(&program), Duration::from_secs(60));
            assert_eq!((ran.status, ran.stderr.as_str()), (Some(0), ""), "{dir:?} {options:?}");
        } else {
            refused.fetch_add(1, Ordering::Relaxed);
            assert!(!dir.join("made.vow").exists(), "{dir:?}");
            let good = status == Some(1) && err.starts_with("vproto: ") && err.lines().count() == 1;
            assert!(good && may_fail, "{dir:?} {options:?} {status:?} {err}\n{}", &texts[0].1[..texts[0].1.len().min(2000)]);
        }
        let _ = std::fs::remove_dir_all(&dir);
    };
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(work);
        }
    });
    refused.into_inner()
}

/// Each hostile name at each place where a `.proto` file can have one.
#[test]
fn vproto_takes_every_name() {
    let (top, files) = place("vproto_names");
    let exe = top.path("vproto");
    build("vproto", &exe, &[]);
    let names = hostile_names();
    assert!(names.len() > 150 && names.iter().any(|n| n == "intmap"), "{names:?}");
    let list = |make: &dyn Fn(usize, &str) -> String| names.iter().enumerate().map(|(i, n)| make(i, n)).collect::<Vec<_>>().join("\n");
    let head = "syntax = \"proto3\";\n";
    // A message or an enum without a package.
    let types = list(&|i, n| match i % 3 {
        0 => format!("enum {n} {{ {n}_0 = 0; }}"),
        1 => format!(
            "message {n} {{ string aa = 1; .{n} bb = 2; repeated .{n} cc = 3; int32 {n} = 4; oneof dd {{ .{n} ee = 5; bool ff = 6; }} }}"
        ),
        _ => format!("message {n} {{ map<string, .{n}> aa = 1; double bb = 2; message {n} {{ .{n} cc = 1; }} }}"),
    });
    let used = list(&|i, n| format!("  .{n} {n} = {};", i + 1));
    let all = format!("message All {{\n{used}\n}}");
    // The same names as fields, as cases, as values, and inside of a message.
    let fields = |of: &dyn Fn(usize) -> &'static str| list(&|i, n| format!("  {} {n} = {};", of(i), i + 1));
    let kinds =
        ["string", "int32", "E", "bytes", "repeated double", "optional E", "map<int32, In>", "In", "optional bool", "repeated string"];
    let places = [
        ("fields", format!("enum E {{ Z = 0; }} message In {{ E e = 1; }} message M {{\n{}\n}}", fields(&|i| kinds[i % kinds.len()]))),
        (
            "cases",
            format!(
                "enum E {{ Z = 0; }} message In {{}} message M {{ oneof k {{\n{}\n}} }}",
                fields(&|i| ["string", "E", "In", "M", "float"][i % 5])
            ),
        ),
        ("values", format!("enum E {{\n{}\n}} message M {{ E e = 1; }}", list(&|i, n| format!("  {n} = {i};")))),
        (
            "inside",
            format!(
                "message M {{\n{}\n}}",
                list(&|i, n| match i % 2 {
                    0 => format!("  message {n} {{ bool {n} = 1; }} M.{n} ff{i} = {};", i + 1),
                    _ => format!("  enum {n} {{ Z{i} = 0; }} M.{n} ff{i} = {};", i + 1),
                })
            ),
        ),
        (
            "choices",
            format!(
                "message M {{\n{}\n}}",
                list(&|i, n| format!("  oneof {n} {{ string f{i} = {}; M g{i} = {}; }}", 2 * i + 1, 2 * i + 2))
            ),
        ),
    ];
    let mut jobs = vec![(vec![("types.proto".to_string(), format!("{head}{types}\n{all}\n"))], Vec::new())];
    for (place, text) in places {
        for package in ["", "package s.type.read;\n", "package In;\n"] {
            jobs.push((vec![(format!("{place}.proto"), format!("{head}{package}{text}\n"))], Vec::new()));
        }
    }
    // A package with each name; the fields have the names of the packages.
    let good: Vec<&String> = names.iter().filter(|n| *n != "google").collect();
    let import: String = (0..good.len()).map(|i| format!("import \"p{i}.proto\";\n")).collect();
    let used: String = good.iter().enumerate().map(|(i, n)| format!("  .{n}.{n}.T {n} = {};\n", i + 1)).collect();
    let mut texts = vec![("main.proto".to_string(), format!("{head}package shop;\n{import}message All {{\n{used}}}\n"))];
    texts.extend(
        good.iter().enumerate().map(|(i, n)| (format!("p{i}.proto"), format!("{head}package {n}.{n};\nmessage T {{ string {n} = 1; }}\n"))),
    );
    jobs.push((texts, Vec::new()));
    // `derive` has names of its own; it takes 100 fields.
    let short = |words: &[String], of: &dyn Fn(usize, &str) -> String| words.iter().enumerate().map(|(i, n)| of(i, n)).collect::<String>();
    for words in names.chunks(90) {
        let kind = |i: usize| kinds[i % kinds.len()];
        let text = format!(
            "{head}package shop;\nenum E {{ {} }}\nmessage In {{ E e = 1; }}\nmessage M {{ {} }}\nmessage C {{ oneof show {{ {} }} }}\n",
            short(words, &|i, n| format!("{n} = {i}; ")),
            short(words, &|i, n| format!("{} {n} = {}; ", kind(i), i + 1)),
            short(words, &|i, n| format!("{} {n} = {}; ", ["string", "E", "In", "C", "float"][i % 5], i + 1)),
        );
        jobs.push((vec![("derive.proto".into(), text)], vec!["--derive".into(), "clone,eq,cmp,hash,show,json,gen".into()]));
    }
    assert_eq!(check_all(&exe, &files, &jobs, false), 0);
}

/// Numbers that look random, and are the same in every run.
struct Dice(u64);

impl Dice {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 >> 11).expect("64 bits") % n
    }

    fn of<'a>(&mut self, words: &[&'a str]) -> &'a str {
        words[self.below(words.len())]
    }
}

/// A `.proto` file with messages in each other, each with fields of all kinds. `large`: one of them has several hundred fields or values.
fn random_file(dice: &mut Dice, names: &[String], large: bool) -> String {
    let two = dice.below(3) == 0;
    let mut out = format!("syntax = \"proto{}\";\n", if two { 2 } else { 3 });
    let count = 1 + dice.below(6);
    let mut types: Vec<String> = Vec::new();
    while types.len() < count + 2 {
        let name = if dice.below(3) == 0 { names[dice.below(names.len())].clone() } else { format!("T{}", types.len()) };
        if !types.contains(&name) && name != "google" {
            types.push(name);
        }
    }
    let package = dice.of(&["", "shop", "a.b.c", "T0", "vec", "s.x"]);
    if !package.is_empty() {
        out += &format!("package {package};\n");
    }
    let dot = if package.is_empty() { String::new() } else { format!("{package}.") };
    let enums = 1 + dice.below(2);
    let wide = dice.below(types.len());
    for (t, name) in types.iter().enumerate() {
        let size = if large && t == wide { 200 + dice.below(500) } else { dice.below(12) };
        if t < enums {
            // Numbers with gaps, some below zero, some twice.
            out += &format!("enum {name} {{ option allow_alias = true; {name}_z = 0;\n");
            for i in 0..size {
                let n = i64::try_from(i).expect("small") * 3 - 17;
                out += &format!("  V{i} = {};\n", if dice.below(9) == 0 { 0 } else { n });
            }
            out += "}\n";
            continue;
        }
        out += &format!("message {name} {{\n");
        let mut open = 0;
        for i in 0..size {
            // The fields are not in the order of their numbers.
            let step = if size.is_multiple_of(7) { 1 } else { 7 };
            let number = 1 + ((i * step) % size.max(1)) * 7 + i % 7 + if i % 31 == 5 { 100_000 } else { 0 };
            let scalar = dice.of(&["string", "bytes", "int32", "sint64", "fixed32", "double", "float", "bool", "uint64"]).to_string();
            let other = format!(".{dot}{}", types[dice.below(types.len())]);
            let kind = if dice.below(2) == 0 { scalar } else { other };
            let field = if dice.below(4) == 0 { format!("{}{i}", names[dice.below(names.len())]) } else { format!("f{i}") };
            if open > 0 {
                out += &format!("    {kind} {field} = {number};\n");
                open -= 1;
                if open == 0 {
                    out += "  }\n";
                }
            } else {
                match dice.below(8) {
                    0 | 1 => {
                        open = if large && t == wide { 150 } else { 4 };
                        out += &format!("  oneof c{i} {{\n    {kind} {field} = {number};\n");
                    }
                    2 | 3 => out += &format!("  repeated {kind} {field} = {number};\n"),
                    4 => out += &format!("  map<{}, {kind}> {field} = {number};\n", dice.of(&["string", "int32", "bool"])),
                    5 if two => out += &format!("  required {kind} {field} = {number};\n"),
                    _ => out += &format!("  optional {kind} {field} = {number};\n"),
                }
            }
        }
        out += if open > 0 { "  }\n}\n" } else { "}\n" };
    }
    out
}

/// How often the two tests below roll their dice; more with `VOW_SEEDS`.
fn seeds(usual: usize) -> usize {
    std::env::var("VOW_SEEDS").ok().and_then(|n| n.parse().ok()).unwrap_or(usual)
}

/// The largest that is accepted of everything, and what grows with the messages inside of others: the compiler has its limits for one value and one proc.
#[test]
fn what_vproto_writes_for_large_files_builds() {
    let (top, files) = place("vproto_largest");
    let exe = top.path("vproto");
    build("vproto", &exe, &[]);
    let list = |of: &str, from: usize, count: usize| (from..from + count).map(|n| format!("{of} f{n} = {n}; ")).collect::<String>();
    let values: String = (0..10_000).map(|n| format!("V{n} = {n}; ")).collect();
    let big = format!("message Big {{ {} }}", list("optional string", 1, 199));
    let need = "message Need { required int32 a = 1; required string b = 2; }";
    // A message for each request, as services have them.
    let kinds: String = (0..60).map(|n| format!("message A{n} {{ {} }} ", list("optional string", 1, 25))).collect();
    let requests: String = (0..60).map(|n| format!("A{n} a{n} = {}; ", n + 1)).collect();
    let nested: String = (0..5).map(|n| format!("message L{n} {{ {} }} ", list(&format!("optional L{}", n + 1), 1, 10))).collect();
    let words = "clone,eq,cmp,hash,show,json,gen";
    let jobs: Vec<_> = [
        (
            format!(
                "enum E {{ {values} }} message M {{ {} repeated E all = 2000; oneof k {{ E one = 2001; }} }}",
                list("optional E", 1, 998)
            ),
            "",
        ),
        (format!("enum E {{ {values} }} message M {{ {} }}", list("required E", 1, 1000)), ""),
        (format!("message M {{ {} }}", list("required double", 1, 1000)), ""),
        (
            format!(
                "message M {{ {} optional M m = 2000; repeated M n = 2001; oneof k {{ M o = 2002; }} }}",
                list("optional bytes", 1, 997)
            ),
            "",
        ),
        (format!("message Z {{}} message M {{ {} }}", list("optional Z", 1, 1000)), ""),
        // Messages whose pieces are put together before anything is asked about them.
        (format!("{need} message M {{ {} }}", list("optional Need", 1, 1000)), ""),
        (format!("{need} message M {{ oneof k {{ {} }} }}", list("Need", 1, 1000)), ""),
        (format!("message One {{ optional int32 a = 1; }} message M {{ oneof k {{ {} }} }}", list("One", 1, 1000)), ""),
        (format!("{big} message N {{ required Big b = 1; }} message M {{ {} }}", list("optional N", 1, 200)), ""),
        (format!("{big} message N {{ required Big b = 1; }} message M {{ oneof k {{ {} }} required N n = 100; }}", list("N", 1, 20)), ""),
        (format!("message Z {{}} message M {{ oneof k {{ {} }} }}", list("Z", 1, 1000)), ""),
        (format!("{big} message M {{ {} }}", list("optional Big", 1, 200)), ""),
        (format!("{big} message M {{ oneof k {{ {} M m = 300; }} map<string, Big> n = 400; }}", list("Big", 1, 20)), ""),
        (format!("{kinds} message M {{ oneof k {{ {requests} }} }} message N {{ required M m = 1; }}"), ""),
        (format!("{nested} message L5 {{ {} }}", list("optional int32", 1, 10)), ""),
        (format!("message M {{ {} }}", list("optional string", 1, 100)), words),
        (format!("enum E {{ {} }}  message M {{ {} }}", &values[..values.find("V100 ").expect("it")], list("required E", 1, 100)), words),
    ]
    .into_iter()
    .map(|(text, words)| {
        let options = if words.is_empty() { Vec::new() } else { vec!["--derive".to_string(), words.to_string()] };
        (vec![("large.proto".to_string(), format!("syntax = \"proto2\"; {text}"))], options)
    })
    .collect();
    assert_eq!(check_all(&exe, &files, &jobs, false), 0);
}

#[test]
fn what_vproto_writes_for_random_files_checks() {
    let (top, files) = place("vproto_random");
    let exe = top.path("vproto");
    build("vproto", &exe, &[]);
    let names = hostile_names();
    let words = ["clone", "eq", "cmp", "hash", "show", "json", "gen"];
    let job = |seed: usize| {
        let mut dice = Dice(0x9e37_79b9_7f4a_7c15 ^ (seed as u64 + 1).wrapping_mul(0x2545_f491_4f6c_dd1d));
        let large = seed.is_multiple_of(4);
        let mut options = Vec::new();
        if dice.below(4) == 0 {
            options.extend(["--name".to_string(), dice.of(&["a", "x", "vec", "type", "a_", "shop.read"]).to_string()]);
        }
        if !large && dice.below(2) == 0 {
            let some: Vec<&str> = words.iter().copied().filter(|_| dice.below(2) == 0).collect();
            options.extend(["--derive".to_string(), format!("free,{}", if some.is_empty() { "show".into() } else { some.join(",") })]);
        }
        (vec![("random.proto".to_string(), random_file(&mut dice, &names, large))], options)
    };
    let jobs: Vec<_> = (0..seeds(40)).map(job).collect();
    assert_eq!(check_all(&exe, &files, &jobs, false), 0);
}

/// Files with a word less, a word more, or another one: refused in one line, or the code for them checks.
#[test]
fn what_vproto_writes_for_damaged_files_checks() {
    let (top, files) = place("vproto_damaged");
    let exe = top.path("vproto");
    build("vproto", &exe, &[]);
    let names = hostile_names();
    let signs = [
        "{",
        "}",
        ";",
        "=",
        "0",
        "1",
        "-1",
        "99999999999999999999",
        "536870912",
        "2147483648",
        "0x10",
        "1e5",
        ".",
        "a.b",
        ".a",
        "a.",
        "message",
        "enum",
        "oneof",
        "repeated",
        "required",
        "map",
        "<",
        ">",
        ",",
        "[",
        "]",
        "\"",
        "//",
        "/*",
        "é",
        "\u{feff}",
        "\0",
        "string",
        "T0",
        "T1",
        "{}",
        "option",
        "reserved",
        "import",
    ];
    let job = |seed: usize| {
        let mut dice = Dice(0xd1b5_4a32_d192_ed03 ^ (seed as u64 + 1).wrapping_mul(0x2545_f491_4f6c_dd1d));
        let text = random_file(&mut dice, &names, false);
        let mut words: Vec<&str> = text.split(' ').collect();
        for _ in 0..1 + dice.below(2) {
            let (at, to) = (dice.below(words.len()), dice.below(words.len()));
            match dice.below(5) {
                0 => drop(words.remove(at)),
                1 => words.insert(at, words[to]),
                2 => words.swap(at, to),
                _ => words[at] = dice.of(&signs),
            }
        }
        (vec![("damaged.proto".to_string(), words.join(" "))], Vec::new())
    };
    let jobs: Vec<_> = (0..seeds(120)).map(job).collect();
    let refused = check_all(&exe, &files, &jobs, true);
    assert!(refused > jobs.len() / 4 && refused < jobs.len(), "{refused}");
}

/// Messages with many fields, a `oneof` and an enum with many cases: the code runs, and writes what it has read.
#[test]
fn vproto_reads_and_writes_large_messages() {
    let (top, files) = place("vproto_large");
    let exe = top.path("vproto");
    build("vproto", &exe, &[]);
    let fields: String = (1..=1000)
        .map(|n| match n % 5 {
            0 => format!("optional string f{n} = {n}; "),
            1 => format!("required int32 f{n} = {n}; "),
            2 => format!("optional Wide f{n} = {n}; "),
            3 => format!("repeated string f{n} = {n}; "),
            _ => format!("optional Many f{n} = {n}; "),
        })
        .collect();
    let cases: String = (1..=1000).map(|n| format!("{} c{n} = {n}; ", ["string", "Small", "int32"][n % 3])).collect();
    let values: String = (0..5000).map(|n| format!("V{n} = {}; ", n * 3)).collect();
    // The cases of `between` and the other fields take turns.
    let mixed: String = (1..=150).map(|n| format!("optional int32 g{n} = {}; ", 2 * n)).collect();
    let between: String = (1..=150).map(|n| format!("string h{n} = {}; ", 2 * n + 1)).collect();
    let text = format!(
        "syntax = \"proto2\"; enum Many {{ {values} }} message Small {{ repeated int32 a = 1 [packed = true]; optional Expr e = 2; }}
         message Wide {{ {fields} }} message Choice {{ oneof k {{ {cases} }} }} message Mixed {{ {mixed} oneof k {{ {between} }} }}
         message Expr {{ oneof kind {{ int64 lit = 1; Expr neg = 2; }} }}
         message All {{ repeated Wide w = 1; repeated Choice c = 2; repeated Mixed m = 3; repeated Expr e = 4; }}"
    );
    std::fs::write(files.join("all.proto"), text).expect("a file");
    let (_, err, status) = say(&mut Command::new(&exe), &["all.proto", "-o", "all.vow"], b"", &files);
    assert_eq!((err.as_str(), status), ("", Some(0)));
    std::fs::write(files.join("copy.vow"), COPY.replace("shop.type_.Item", "All")).expect("a program");
    let copy = top.path("copy");
    compile(&files.join("copy.vow"), &copy, &[]);

    let (number, bytes) = (number_field, bytes_field);
    let wide = |inner: Option<&[u8]>, skip: u64| -> Vec<u8> {
        let field = |n: u64| match n % 5 {
            _ if n == skip => Vec::new(),
            0 => bytes(n, b"text"),
            1 => number(n, n),
            2 => inner.map_or(Vec::new(), |s| bytes(n, s)),
            3 => [bytes(n, b"a"), bytes(n, b"")].concat(),
            _ => number(n, n * 3),
        };
        (1..=1000).flat_map(field).collect()
    };
    let small = |n: u64| bytes(1, &varint(n));
    let choice = |n: u64| match n % 3 {
        0 => bytes(n, b"text"),
        1 => bytes(n, &small(n)),
        _ => number(n, n),
    };
    let copied = |input: &[u8]| {
        let ran = run(&mut Command::new(&copy), &[], input, &files);
        (ran.out, String::from_utf8_lossy(&ran.err).into_owned(), ran.status)
    };
    let flat = wide(None, 0);
    let mut input = bytes(1, &wide(Some(&flat), 0));
    for n in [1, 2, 3, 4, 49, 50, 500, 998, 999, 1000] {
        input.extend(bytes(2, &choice(n)));
    }
    let evens = |from: u64, to: u64| (from..=to).flat_map(|n| number(2 * n, n)).collect::<Vec<u8>>();
    for n in [1, 100, 150] {
        input.extend(bytes(3, &[evens(1, n), bytes(2 * n + 1, b"x"), evens(n + 1, 150)].concat()));
    }
    input.extend(bytes(4, &bytes(2, &bytes(2, &number(1, 7)))));
    let same = copied(&input);
    assert!(same.0 == input && same.1.is_empty() && same.2 == Some(0), "{} {}", same.1, same.0.len());
    // Two parts of the same message in a `oneof` come together; another case takes the place of the first.
    let parts = bytes(2, &[choice(4), bytes(3, b"gone"), choice(1000), bytes(1000, &small(5))].concat());
    let joined = bytes(2, &bytes(1000, &bytes(1, &[varint(1000), varint(5)].concat())));
    assert_eq!(copied(&parts), (joined, String::new(), Some(0)));
    for (input, why) in [
        (bytes(1, &wide(None, 996)), ".w.f996: this field has to be there\n"),
        (bytes(2, &bytes(1000, b"\x0a\x01\xff")), ".c.c1000.a: the numbers in a row are cut off\n"),
    ] {
        assert_eq!(copied(&input), (Vec::new(), why.to_string(), Some(1)));
    }
}

// ----- Messages in pieces -----

/// What a field holds: a number, or the message of this place in the list.
#[derive(Clone, Copy, PartialEq)]
enum Holds {
    Number,
    Message(usize),
}

#[derive(Clone, Copy, PartialEq)]
enum Rule {
    Optional,
    Required,
    Repeated,
    Map,
    Choice,
}

struct Kind {
    name: String,
    fields: Vec<(u64, Rule, Holds)>,
}

/// A message that was read, as `protoc` puts it together: the last number, the pieces of a message in one, and one member of a `oneof`.
#[derive(Clone, Default)]
struct Message(std::collections::BTreeMap<u64, Vec<Value>>);

#[derive(Clone)]
enum Value {
    Number(u64),
    Message(Message),
    Entry(u64, Box<Option<Value>>),
}

fn varint(mut n: u64) -> Vec<u8> {
    let mut out = Vec::new();
    while n > 127 {
        out.push((n & 127) as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
    out
}

fn number_field(field: u64, n: u64) -> Vec<u8> {
    [varint(field << 3), varint(n)].concat()
}

fn bytes_field(field: u64, s: &[u8]) -> Vec<u8> {
    [varint(field << 3 | 2), varint(s.len() as u64), s.to_vec()].concat()
}

/// The fields of a message that was made by `pieces_of`, as (number, wire, number or bytes).
fn split(mut s: &[u8]) -> Vec<(u64, u64, &[u8])> {
    fn one(s: &mut &[u8]) -> u64 {
        let (mut n, mut shift) = (0, 0);
        loop {
            let b = s[0];
            *s = &s[1..];
            n |= u64::from(b & 127) << shift;
            shift += 7;
            if b < 128 {
                return n;
            }
        }
    }
    let mut out = Vec::new();
    while !s.is_empty() {
        let tag = one(&mut s);
        let n = one(&mut s);
        let length = if tag & 7 == 2 { usize::try_from(n).expect("small") } else { 0 };
        out.push((tag >> 3, n, &s[..length]));
        s = &s[length..];
    }
    out
}

impl Message {
    fn read(&mut self, kinds: &[Kind], kind: usize, s: &[u8]) {
        for (number, n, bytes) in split(s) {
            let fields = &kinds[kind].fields;
            let (_, rule, holds) = *fields.iter().find(|f| f.0 == number).expect("a field");
            if rule == Rule::Choice {
                self.0.retain(|other, _| *other == number || fields.iter().any(|f| f.0 == *other && f.1 != Rule::Choice));
            }
            let held = self.0.entry(number).or_default();
            if rule == Rule::Map {
                let Holds::Message(of) = holds else { panic!("a map of messages") };
                let (mut key, mut value) = (0, Message::default());
                for (part, n, bytes) in split(bytes) {
                    if part == 1 {
                        key = n;
                    } else {
                        value.read(kinds, of, bytes);
                    }
                }
                held.push(Value::Entry(key, Box::new(Some(Value::Message(value)))));
                continue;
            }
            match holds {
                Holds::Number => *held = vec![Value::Number(n)],
                Holds::Message(of) => {
                    let mut whole = match held.pop() {
                        Some(Value::Message(m)) if rule != Rule::Repeated => m,
                        Some(other) => {
                            held.push(other);
                            Message::default()
                        }
                        None => Message::default(),
                    };
                    whole.read(kinds, of, bytes);
                    held.push(Value::Message(whole));
                }
            }
        }
    }

    fn is_whole(&self, kinds: &[Kind], kind: usize) -> bool {
        kinds[kind].fields.iter().all(|(number, rule, holds)| {
            let values = self.0.get(number);
            let whole = |v: &Value| match (v, holds) {
                (Value::Message(m), Holds::Message(of)) => m.is_whole(kinds, *of),
                (Value::Entry(_, v), Holds::Message(of)) => matches!(&**v, Some(Value::Message(m)) if m.is_whole(kinds, *of)),
                _ => true,
            };
            (*rule != Rule::Required || values.is_some()) && values.is_none_or(|v| v.iter().all(whole))
        })
    }

    fn write(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for (number, values) in &self.0 {
            for v in values {
                out.extend(match v {
                    Value::Number(n) => number_field(*number, *n),
                    Value::Message(m) => bytes_field(*number, &m.write()),
                    Value::Entry(key, v) => {
                        let Some(Value::Message(m)) = &**v else { panic!("a map of messages") };
                        bytes_field(*number, &[number_field(1, *key), bytes_field(2, &m.write())].concat())
                    }
                });
            }
        }
        out
    }
}

/// Fields of the message in any order, many of them more than once.
fn pieces_of(dice: &mut Dice, kinds: &[Kind], kind: usize, depth: usize, keys: &mut u64) -> Vec<u8> {
    let fields = &kinds[kind].fields;
    let mut out = Vec::new();
    // Of a message with many fields those at both ends, which are in different parts of it.
    let ends: Vec<_> = (0..fields.len()).filter(|k| *k < 5 || fields.len() < *k + 5).collect();
    for _ in 0..dice.below(2 * ends.len() + 1) {
        let (number, rule, holds) = fields[ends[dice.below(ends.len())]];
        match holds {
            Holds::Number => out.extend(number_field(number, dice.below(300) as u64)),
            Holds::Message(_) if depth == 0 => {}
            Holds::Message(of) if rule == Rule::Map => {
                *keys += 1;
                let mut entry = number_field(1, *keys);
                for _ in 0..dice.below(4) {
                    let value = pieces_of(dice, kinds, of, depth - 1, keys);
                    entry.extend(bytes_field(2, &value));
                }
                out.extend(bytes_field(number, &entry));
            }
            Holds::Message(of) => {
                let value = pieces_of(dice, kinds, of, depth - 1, keys);
                out.extend(bytes_field(number, &value));
            }
        }
    }
    out
}

/// Each piece of a message has to be whole fields: two that are cut off do not become a good one together. `protoc` refuses all of these, too.
#[test]
fn vproto_takes_no_pieces_that_are_cut_off() {
    let (top, files) = place("vproto_cut");
    let exe = top.path("vproto");
    build("vproto", &exe, &[]);
    // `Ring` and `Knot` are a circle, and `Expr` has itself in a `oneof`: those are kept as bytes.
    let text = "syntax = \"proto2\";
        message Need { required int32 a = 1; } message Free { optional int32 a = 1; optional Need n = 2; }
        message Ring { optional Knot k = 1; optional int32 a = 2; } message Knot { optional Ring r = 1; optional int32 a = 2; }
        message Expr { oneof kind { int64 lit = 1; Expr neg = 2; } }
        message M { optional Need n = 1; optional Free f = 2; oneof k { Need m = 3; Free g = 4; } optional Ring r = 5; optional Knot t = 6; optional Expr e = 7; }";
    std::fs::write(files.join("all.proto"), text).expect("a file");
    let (_, err, status) = say(&mut Command::new(&exe), &["all.proto", "-o", "all.vow"], b"", &files);
    assert_eq!((err.as_str(), status), ("", Some(0)));
    std::fs::write(files.join("copy.vow"), COPY.replace("shop.type_.Item", "M")).expect("a program");
    let copy = top.path("copy");
    compile(&files.join("copy.vow"), &copy, &[]);
    let protoc = Command::new("protoc").arg("--version").output().is_ok_and(|o| o.status.success());
    let whole = number_field(1, 1);
    let cut: [&[&[u8]]; 6] = [
        &[b"\x08", b"\x01"],
        &[&whole, b"\x08", b"\x01"],
        &[b"\x08", b"\x01", &whole],
        &[b"\x12\x02\x08", b"\x01"],
        &[b"\x13", b"\x14"],
        &[&whole, b"\x08"],
    ];
    // Where the pieces are: the numbers of the messages around them, from the outside.
    let places: [&[u64]; 8] = [&[1], &[2], &[2, 2], &[3], &[4], &[5, 1], &[6, 1], &[7, 2]];
    for (place, pieces) in places.iter().flat_map(|p| cut.iter().map(move |c| (*p, *c))) {
        let (last, around) = place.split_last().expect("a place");
        let mut input: Vec<u8> = pieces.iter().flat_map(|p| bytes_field(*last, p)).collect();
        for number in around.iter().rev() {
            input = bytes_field(*number, &input);
        }
        let ran = run(&mut Command::new(&copy), &[], &input, &files);
        let err = String::from_utf8_lossy(&ran.err).into_owned();
        assert!(
            ran.status == Some(1) && ran.out.is_empty() && err.ends_with("this is no field\n"),
            "{place:?} {input:02x?}: {:?} {err}",
            ran.status
        );
        if protoc {
            let ran = run(&mut Command::new("protoc"), &["--decode=M".into(), "all.proto".into()], &input, &files);
            assert_ne!(ran.status, Some(0), "{place:?} {input:02x?}");
        }
    }
}

/// The name in an `import` is a text as any other one, and a file that is named in two ways is read once.
#[test]
fn vproto_finds_what_an_import_means() {
    let (top, files) = place("vproto_import");
    let exe = top.path("vproto");
    build("vproto", &exe, &[]);
    std::fs::create_dir_all(files.join("d")).expect("a directory");
    std::fs::write(files.join("dep.proto"), "syntax = \"proto3\"; message B { int32 a = 1; }").expect("a file");
    #[cfg(unix)]
    std::os::unix::fs::symlink("../dep.proto", files.join("d/same.proto")).expect("a link");
    let here = files.to_str().expect("a path").to_string();
    let absolute = format!("{here}/dep.proto");
    let main = |import: &str| format!("syntax = \"proto3\"; import {import}; message A {{ B b = 1; }}");
    let mut jobs: Vec<(&str, Vec<&str>)> = vec![
        (r#""dep.proto""#, vec!["a.proto"]),
        (r#""dep\x2eproto""#, vec!["a.proto"]),
        (r#""dep" ".proto""#, vec!["a.proto"]),
        (r#"public 'dep' "\056" /* and */ 'proto'"#, vec!["a.proto"]),
        (r#""dep.proto""#, vec!["a.proto", "dep.proto", "-I", &here]),
        (r#""dep.proto""#, vec!["dep.proto", "a.proto", "-I", &here]),
        (r#""dep.proto""#, vec!["a.proto", "./dep.proto", &absolute, "d/../dep.proto"]),
    ];
    if cfg!(unix) {
        jobs.push((r#""d/same.proto""#, vec!["a.proto", "dep.proto"]));
    }
    for (import, args) in jobs {
        std::fs::write(files.join("a.proto"), main(import)).expect("a file");
        let (out, err, status) = say(&mut Command::new(&exe), &args, b"", &files);
        assert_eq!((err.as_str(), status), ("", Some(0)), "{import} {args:?}");
        assert_eq!((out.matches("\ntype B ").count(), out.matches("\ntype A ").count()), (1, 1), "{import} {args:?}\n{out}");
    }
    // A mistake has the path that was written, and two different files are two.
    std::fs::write(files.join("a.proto"), main(r#""dep.proto""#)).expect("a file");
    std::fs::write(files.join("d/dep.proto"), "syntax = \"proto3\"; message B {}").expect("a file");
    let (_, err, status) = say(&mut Command::new(&exe), &["a.proto", "dep.proto", "d/dep.proto"], b"", &files);
    assert!(status == Some(1) && err.starts_with("vproto: d/dep.proto:1:"), "{err}");
}

/// A message can come in several pieces, each with some of its fields. Whether those that have to be there are there is asked when all pieces are together.
#[test]
fn vproto_puts_the_pieces_of_a_message_together() {
    let (top, files) = place("vproto_pieces");
    let exe = top.path("vproto");
    build("vproto", &exe, &[]);
    // No message is kept as bytes here (a circle, a `oneof` with its own message): the reader of those asks for its fields.
    // LETTER NUMBER TYPE: `o`ptional, `r`equired, repeated (`l`ist), `m`ap, or `c`ase of the one `oneof`; `i` is a number.
    let shapes = [
        ("Leaf", "r1i r2i o3i"),
        ("Mid", "o1Leaf r2Leaf o3i"),
        ("Free", "o1i o2Free"),
        ("Pick", "c1Leaf c2i c3Mid c4Free o5Leaf"),
        ("Tree", "r1i o2Tree c3i c4Leaf"),
        ("Wide", ""),
        ("Huge", ""),
        ("Heavy", "c1Huge c2Leaf c3Huge o4i"),
        ("All", "o1Leaf o2Mid o3Pick o4Tree o6Wide l7Mid l8Pick m9Leaf m10Tree"),
        ("Top", "o1Huge o2Heavy l3Heavy c4All c5Mid"),
    ];
    let place_of = |name: &str| shapes.iter().position(|s| s.0 == name).expect("a type");
    let kinds: Vec<Kind> = shapes
        .iter()
        .map(|(name, list)| {
            let many = |count: usize| {
                let of = |n: usize| if n.is_multiple_of(3) { "Leaf" } else { "i" };
                (1..=count).map(|n| format!("{}{n}{} ", if n == 2 { 'r' } else { 'o' }, of(n))).collect::<String>()
            };
            let list = match *name {
                "Wide" => many(63),
                "Huge" => many(303),
                _ => list.to_string(),
            };
            let field = |s: &str| {
                let end = 1 + s[1..].find(|c: char| !c.is_ascii_digit()).expect("a type");
                let rule = match &s[..1] {
                    "o" => Rule::Optional,
                    "r" => Rule::Required,
                    "l" => Rule::Repeated,
                    "m" => Rule::Map,
                    _ => Rule::Choice,
                };
                (
                    s[1..end].parse().expect("a number"),
                    rule,
                    if &s[end..] == "i" { Holds::Number } else { Holds::Message(place_of(&s[end..])) },
                )
            };
            Kind { name: name.to_string(), fields: list.split_whitespace().map(field).collect() }
        })
        .collect();
    let mut text = "syntax = \"proto2\";\n".to_string();
    for kind in &kinds {
        text += &format!("message {} {{\n", kind.name);
        let mut cases = String::new();
        for (number, rule, holds) in &kind.fields {
            let of = if let Holds::Message(of) = holds { &kinds[*of].name } else { "uint64" };
            match rule {
                Rule::Optional => text += &format!("  optional {of} f{number} = {number};\n"),
                Rule::Required => text += &format!("  required {of} f{number} = {number};\n"),
                Rule::Repeated => text += &format!("  repeated {of} f{number} = {number};\n"),
                Rule::Map => text += &format!("  map<uint64, {of}> f{number} = {number};\n"),
                Rule::Choice => cases += &format!("    {of} f{number} = {number};\n"),
            }
        }
        text += &if cases.is_empty() { "}\n".to_string() } else { format!("  oneof k {{\n{cases}  }}\n}}\n") };
    }
    std::fs::write(files.join("all.proto"), text).expect("a file");
    let (_, err, status) = say(&mut Command::new(&exe), &["all.proto", "-o", "all.vow"], b"", &files);
    assert_eq!((err.as_str(), status), ("", Some(0)));
    std::fs::write(files.join("copy.vow"), COPY.replace("shop.type_.Item", "Top")).expect("a program");
    let copy = top.path("copy");
    compile(&files.join("copy.vow"), &copy, &[]);

    let top_kind = kinds.len() - 1;
    let in_all = |field: u64, s: &[u8]| bytes_field(4, &bytes_field(field, s));
    let (a, b) = (number_field(1, 1), number_field(2, 2));
    let mut inputs = vec![
        [in_all(1, &a), in_all(1, &b)].concat(),
        in_all(2, &[bytes_field(2, &a), bytes_field(1, &b), bytes_field(2, &b), bytes_field(1, &a)].concat()),
        // In a `oneof`, with nothing and with another member between the pieces.
        in_all(3, &[bytes_field(1, &a), bytes_field(1, &b)].concat()),
        in_all(3, &[bytes_field(1, &a), b.clone(), bytes_field(1, &b)].concat()),
        in_all(3, &[bytes_field(1, &a), b.clone(), bytes_field(1, &b), bytes_field(1, &a)].concat()),
        in_all(3, &[bytes_field(1, &a), b.clone()].concat()),
        in_all(9, &number_field(1, 5)),
        in_all(9, &[bytes_field(2, &a), number_field(1, 5), bytes_field(2, &b)].concat()),
    ];
    let fixed = inputs.len();
    let mut dice = Dice(0x2545_f491_4f6c_dd1d);
    let mut keys = 0;
    for n in 0..seeds(40) * 25 {
        // Every type stands at the place of the first field that can hold it, so that also the deep ones are seen often.
        let inner = pieces_of(&mut dice, &kinds, n % top_kind, 4, &mut keys);
        inputs.push(match kinds[n % top_kind].name.as_str() {
            "Leaf" => in_all(1, &inner),
            "Mid" => bytes_field(5, &inner),
            "Free" => in_all(3, &bytes_field(4, &inner)),
            "Pick" => in_all(3, &inner),
            "Tree" => in_all(4, &inner),
            "Wide" => in_all(6, &inner),
            "Huge" => bytes_field(1, &inner),
            "Heavy" => bytes_field(2, &inner),
            _ => bytes_field(4, &inner),
        });
    }
    let protoc = Command::new("protoc").arg("--version").output().is_ok_and(|o| o.status.success());
    let mut whole = 0;
    for (n, input) in inputs.iter().enumerate() {
        let mut message = Message::default();
        message.read(&kinds, top_kind, input);
        let good = message.is_whole(&kinds, top_kind);
        whole += usize::from(good);
        let ran = run(&mut Command::new(&copy), &[], input, &files);
        let expected = (if good { message.write() } else { Vec::new() }, Some(i32::from(!good)));
        assert_eq!((ran.out, ran.status), expected, "{n}: {input:02x?}\n{}", String::from_utf8_lossy(&ran.err));
        assert_eq!(good, ran.err.is_empty());
        // What is above says what `protoc` does; where it is installed, it is asked.
        if protoc && (n < fixed || n % 10 == 0) {
            let of = |option: &str, input: &[u8]| {
                run(&mut Command::new("protoc"), &[format!("--{option}=Top"), "all.proto".into()], input, &files)
            };
            let read = of("decode", input);
            // Without the value of an entry of a map only the second one says what is missing.
            let written = of("encode", &read.out);
            assert_eq!((read.status, written.status), (Some(0), Some(0)), "{n}: {input:02x?}");
            assert_eq!(read.err.is_empty() && written.err.is_empty(), good, "{n}: {input:02x?}\n{}", String::from_utf8_lossy(&read.err));
            if good {
                assert_eq!(written.out, message.write(), "{n}: {input:02x?}");
            }
        }
    }
    assert!(whole > inputs.len() / 8 && whole < inputs.len() * 7 / 8, "{whole} of {}", inputs.len());
}
