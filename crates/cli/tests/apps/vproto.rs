use super::*;

/// Reads the bytes of a message and writes them again.
const COPY: &str = r#"
import "all.vow";
import "std/env.vow";
import "std/json.vow";
import "std/text.vow";
proc main() -> i64 {
  let ok(s) = io.read_stdin() else { error(_) => 3 };
  let r = shop.type_.Item.read(s);
  Str.drop(s);
  match r {
    error(why) => {
      let line = $"{why}\n";
      io.eprint_str(line);
      Str.drop(line);
      Str.drop(why);
      1
    },
    ok(x) => {
      let out = shop.type_.Item.write(x);
      shop.type_.Item.free(x);
      io.print_str(out);
      Str.drop(out);
      0
    },
  }
}
"#;

fn compile(source: &Path, exe: &Path, options: &[&str]) {
    let mut command = Command::new(vow_bin());
    let out = run_cmd(command.args([&["build", s(source), "-o", s(exe)], options].concat()), Duration::from_secs(600));
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

/// The code of `vproto` against `protoc`: whole messages, two behind each other, and damaged ones.
#[test]
fn vproto_writes_code_that_reads_and_writes_what_protoc_does() {
    let (top, files) = place("vproto");
    let exe = top.path("vproto");
    build("vproto", &exe, &[]);
    let _ = cases("vproto", &files);
    let (out, err, status) = say(&mut Command::new(&exe), &["p/all.proto", "-I", ".", "-o", "all.vow"], b"", &files);
    assert_eq!((out.as_str(), err.as_str(), status), ("", "", Some(0)));
    std::fs::write(files.join("copy.vow"), COPY).expect("a program");
    let copy = top.path("copy");
    compile(&files.join("copy.vow"), &copy, &[]);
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
}
