//! `vow fmt`: over every `.vow` file of the repository, and over the same files with a
//! comment after every token, the result parses to the same trees, keeps the comments
//! (both checked by the formatter itself) and does not change when formatted again.

mod common;
use common::*;
#[cfg(unix)]
#[path = "fmt/rights.rs"]
mod rights;

use std::ops::Range;
use std::path::{Path, PathBuf};

use vow_cli::fmt::{format, FormatError};
use vow_syntax::Tok;

fn repository_files() -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut todo = vec![root()];
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d).expect("dir").flatten() {
            let name = e.file_name().to_string_lossy().into_owned();
            if e.file_type().is_ok_and(|t| t.is_dir()) {
                if !name.starts_with('.') && name != "target" {
                    todo.push(e.path());
                }
            } else if name.ends_with(".vow") {
                out.push(e.path());
            }
        }
    }
    out.sort();
    out
}

/// Formats `src` and formats the result again; `None` when `src` does not parse.
fn stable(what: &str, src: &str) -> Option<String> {
    let once = match format(src) {
        Ok(o) => o,
        Err(FormatError::Syntax(_)) => return None,
        Err(e) => panic!("{what}: {e:?}\n{src}"),
    };
    let twice = format(&once).unwrap_or_else(|e| panic!("{what}, again: {e:?}\n{once}"));
    assert!(once == twice, "{what}: not stable\n--- once\n{once}\n--- twice\n{twice}");
    assert!(once.lines().all(|l| l.trim_end() == l && !l.contains('\t')), "{what}: trailing space\n{once}");
    Some(once)
}

fn read(p: &Path) -> String {
    std::fs::read_to_string(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

#[test]
fn every_file_of_the_repository_keeps_its_tree_and_is_stable() {
    let files = repository_files();
    assert!(files.len() > 80, "{}", files.len());
    let mut formatted = 0;
    let mut other = Vec::new();
    for p in &files {
        let what = p.display().to_string();
        let src = read(p);
        if let Some(out) = stable(&what, &src) {
            formatted += 1;
            if laid_out(p) && out != src {
                other.push(what.clone());
            }
            // Only what cannot be broken is longer than 100 columns: a long comment, or a
            // line with a long literal or name.
            let long: Vec<&str> = out.lines().filter(|l| l.chars().count() > 100 && !l.contains("//") && !l.contains('"')).collect();
            assert!(long.len() <= 2, "{what}: {long:#?}");
        }
    }
    assert!(formatted > 70, "{formatted} of {}", files.len());
    assert!(other.is_empty(), "`vow fmt` lays these out in another way: {other:#?}");
}

/// Whether the file is one that `vow fmt` has laid out (CONTRIBUTING.md).
fn laid_out(p: &Path) -> bool {
    let of = |d: &str| p.starts_with(root().join(d));
    let own = ["std/builtins.vow", "std/std.vow", "examples/rejected", "bench/agents"];
    ["std", "apps", "examples", "bench", "site"].into_iter().any(of) && !own.into_iter().any(of)
}

/// The places of the tokens of `src`. A text with values is one: it is on one line, with no comment.
/// So is a value and the `?` that passes its failure on: nothing stands between them.
fn pieces(src: &str) -> Vec<Range<usize>> {
    let mut out: Vec<Range<usize>> = Vec::new();
    let mut open = 0;
    let tokens = vow_syntax::tokens(src);
    for (i, t) in tokens.iter().enumerate() {
        let (start, end) = (t.span.start as usize, t.span.end as usize);
        match out.last_mut() {
            Some(piece) if open > 0 || vow_syntax::passes_on(&tokens, i) => piece.end = end,
            _ => out.push(start..end),
        }
        match t.tok {
            Tok::TextOpen(_) => open += 1,
            Tok::TextClose(_) => open -= 1,
            _ => {}
        }
    }
    out
}

/// Where a comment may stand: everywhere a line may end, which is not before a `?` that passes a
/// failure on. One file at a time gets a comment after each token in turn, and one gets comments
/// between all of them.
#[test]
fn comments_anywhere_are_kept() {
    // Each thread takes the next file.
    let (files, next) = (repository_files(), std::sync::atomic::AtomicUsize::new(0));
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get().min(4));
    let work = || {
        while let Some(p) = files.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            comments_are_kept_in(p);
        }
    };
    std::thread::scope(|s| (0..threads).for_each(|_| _ = s.spawn(work)));
}

fn comments_are_kept_in(p: &Path) {
    let src = read(p);
    if format(&src).is_err() {
        return;
    }
    let ends: Vec<usize> = pieces(&src).iter().map(|p| p.end).collect();
    let what = p.display().to_string();
    let inject = |which: &dyn Fn(usize) -> Option<&'static str>| {
        let mut out = String::new();
        let mut last = 0;
        for (n, &end) in ends.iter().enumerate() {
            if let Some(c) = which(n) {
                out.push_str(&src[last..end]);
                out.push_str(c);
                last = end;
            }
        }
        out.push_str(&src[last..]);
        out
    };
    // After every token on its line, on a line of its own, and with blank lines.
    for (name, comment) in [("trailing", " // c\n"), ("own line", "\n// c\n"), ("blank", "\n\n// c\n\n")] {
        let commented = inject(&|_| Some(comment));
        assert!(stable(&format!("{what} ({name} everywhere)"), &commented).is_some(), "{what}: does not parse");
    }
    // Sparse comments, so that lines stay joined around them.
    for offset in 0..3 {
        let commented = inject(&|n| (n % 7 == offset).then_some(" // c\n"));
        stable(&format!("{what} (every 7th, {offset})"), &commented);
    }
}

/// One canonical layout: how the input was spaced and broken does not matter. Only a `?` that passes a
/// failure on stays directly behind its value.
#[test]
fn the_input_s_spacing_does_not_matter() {
    for p in repository_files() {
        let src = read(&p);
        if format(&src).is_err() {
            continue;
        }
        let words: Vec<&str> = pieces(&src).into_iter().map(|p| &src[p]).filter(|w| !w.is_empty()).collect();
        let what = p.display().to_string();
        let spaced = stable(&what, &words.join(" ")).expect("parses");
        assert_eq!(stable(&what, &words.join("\n")).expect("parses"), spaced, "{what}");
    }
}

#[test]
fn the_layout() {
    let cases = [
        ("proc   main()->i64{0}", "proc main() -> i64 { 0 }\n"),
        ("fn f(a:i64,)->i64{a- -1}", "fn f(a: i64) -> i64 { a - -1 }\n"),
        ("fn f(a:i64)->i64{ - a}", "fn f(a: i64) -> i64 { -a }\n"),
        ("fn f(a:i64)->i64{-(a+a)-(- 5)}", "fn f(a: i64) -> i64 { -(a + a) - (-5) }\n"),
        ("type L:Own{nil,cons(head:i64,tail:L),}", "type L : Own { nil, cons(head: i64, tail: L) }\n"),
        ("type R(n:i64,T:Type):Own{mk(x:T)}", "type R(n: i64, T: Type) : Own { mk(x: T) }\n"),
        ("fn f(b:Bool)->i64{match b{true=>1,false=>0}}", "fn f(b: Bool) -> i64 {\n  match b {\n    true => 1,\n    false => 0,\n  }\n}\n"),
        ("proc f()->i64{let x=1;x}", "proc f() -> i64 {\n  let x = 1;\n  x\n}\n"),
        ("axiom a:(ghost n:i64)->Eq(i64,n,n);", "axiom a: (ghost n: i64) -> Eq(i64, n, n);\n"),
        ("import \"a.vow\" ;\n\n\n\nimport \"b.vow\";", "import \"a.vow\";\n\nimport \"b.vow\";\n"),
        ("fn f()->i64->i64{fn(x:i64)=>x}", "fn f() -> i64 -> i64 { fn(x: i64) => x }\n"),
        ("fn f(x:i64)->i64{ if x<0 {0} else if x<1 {1} else {2} }", "fn f(x: i64) -> i64 { if x < 0 { 0 } else if x < 1 { 1 } else { 2 } }\n"),
        ("fn f(x:f64)->f64{g(- 1.5,x +. - 2.0e-3)-. 1.0}", "fn f(x: f64) -> f64 { g(-1.5, x +. -2.0e-3) -. 1.0 }\n"),
        ("fn f(a:Bool,c:i64)->Bool{! a&&(c!=- 1||c*2+1<=3)||!g(a)}", "fn f(a: Bool, c: i64) -> Bool { !a && (c != -1 || c * 2 + 1 <= 3) || !g(a) }\n"),
        ("fn f(n:i64)->i64{match n{- 1=>1,0=>2,_=>3}}", "fn f(n: i64) -> i64 {\n  match n {\n    -1 => 1,\n    0 => 2,\n    _ => 3,\n  }\n}\n"),
        ("fn f(ref s:Str)->i64{match s{\"a\"=>1,_=>3}}", "fn f(ref s: Str) -> i64 {\n  match s {\n    \"a\" => 1,\n    _ => 3,\n  }\n}\n"),
        ("fn f(p:P)->i64{let mk(x,_)=p;x}", "fn f(p: P) -> i64 {\n  let mk(x, _) = p;\n  x\n}\n"),
        ("fn f(p:P)->i64{let mk(x,y,)=p;match p{mk(x,)=>x}}", "fn f(p: P) -> i64 {\n  let mk(x, y) = p;\n  match p { mk(x) => x }\n}\n"),
        ("fn f(p:P)->i64{let some(mk(x // c\n))=p;x}", "fn f(p: P) -> i64 {\n  let some(\n    mk(\n      x, // c\n    ),\n  ) = p;\n  x\n}\n"),
        ("fn f(o:O)->i64{let some(mk(x))=o else{none=>0};x}", "fn f(o: O) -> i64 {\n  let some(mk(x)) = o else { none => 0 };\n  x\n}\n"),
        (
            "fn f(o:O)->i64{let a(x)=o else{b=>0,c(nil())=>1};x}",
            "fn f(o: O) -> i64 {\n  let a(x) = o else {\n    b => 0,\n    c(nil()) => 1,\n  };\n  x\n}\n",
        ),
        ("proc f()->i64{par  let a=f(),b:i64=f();a+b}", "proc f() -> i64 {\n  par let a = f(), b: i64 = f();\n  a + b\n}\n"),
        ("proc f()->i64{spawn   g(1 , 2);0}", "proc f() -> i64 {\n  spawn g(1, 2);\n  0\n}\n"),
        (
            "rec{proc a()->i64{b()} export proc b()->i64{a()}}proc c()->i64{0}",
            "rec {\n  proc a() -> i64 { b() }\n  export proc b() -> i64 { a() }\n}\nproc c() -> i64 { 0 }\n",
        ),
        (
            "rec {\n// one\n\nproc a() -> i64 { 1 } // two\n\n\n\n// three\nproc b() -> i64 { let x = a(); x }\n// four\n} // five",
            "rec {\n  // one\n\n  proc a() -> i64 { 1 } // two\n\n  // three\n  proc b() -> i64 {\n    let x = a();\n    x\n  }\n  // four\n} // five\n",
        ),
        (
            "rec{fn a(n:i64)->i64 decreases   n{b(n)}export fn b(n:i64)->i64 decreases 2*n{a(n)}}",
            "rec {\n  fn a(n: i64) -> i64 decreases n { b(n) }\n  export fn b(n: i64) -> i64 decreases 2 * n { a(n) }\n}\n",
        ),
        ("proc f(rec:i64)->i64{match rec{0=>1,_=>rec}}", "proc f(rec: i64) -> i64 {\n  match rec {\n    0 => 1,\n    _ => rec,\n  }\n}\n"),
        (
            "type T{a}bench   \"x  y\"{f(1)}  bench \"z\" { // one\nlet bench=1;bench }proc f(bench:i64)->i64{bench}",
            "type T { a }\nbench \"x  y\" { f(1) }\nbench \"z\" { // one\n  let bench = 1;\n  bench\n}\nproc f(bench: i64) -> i64 { bench }\n",
        ),
        ("service A{now()->i64=time.now,}service B(T:Own){a()->T}", "service A { now() -> i64 = time.now }\nservice B(T: Own) { a() -> T }\n"),
        (
            "service a.Store(T:Own){get(ref s:Str)->T, // one\n// two\nput(own_:T)->i64}",
            "service a.Store(T: Own) {\n  get(ref s: Str) -> T, // one\n  // two\n  put(own_: T) -> i64,\n}\n",
        ),
        (
            "proc f()->N{let x=g(1)?;g(x)? .y;a? (1);-g(x)?+g(x)?*2}",
            "proc f() -> N {\n  let x = g(1)?;\n  g(x)?.y;\n  a?(1);\n  -g(x)? + g(x)? * 2\n}\n",
        ),
        ("fn f()->N{g(?,1)}", "fn f() -> N { g(?, 1) }\n"),
        // These words are names elsewhere.
        (
            "proc f(needs:i64)->i64 needs a.Store(Str) , B{let service=needs;provide(service)-needs}",
            "proc f(needs: i64) -> i64 needs a.Store(Str), B {\n  let service = needs;\n  provide(service) - needs\n}\n",
        ),
        (
            "proc f()->i64{provide A{now()=>1} {g()} provide A=m(1),B{a(x)=>{g(x);x},b()=>2} {g();} 1}",
            "proc f() -> i64 {\n  provide A { now() => 1 } { g() }\n  provide A = m(1), B {\n    a(x) => {\n      g(x);\n      x\n    },\n    \
             b() => 2,\n  } {\n    g();\n  }\n  1\n}\n",
        ),
        (
            "proc f(o:O)->i64{match o{a=>provide A=m(1),B=n{4} b=>provide A=m,B=n{4}+1,c=>provide}}",
            "proc f(o: O) -> i64 {\n  match o {\n    a => provide A = m(1), B = n { 4 },\n    b => provide A = m, B = n { 4 } + 1,\n    c => provide,\n  }\n}\n",
        ),
        // A comment before a separator goes behind it, and a second one to the line below.
        ("fn f()->i64{g(x\n// c\n,1)}", "fn f() -> i64 {\n  g(\n    x,\n    // c\n    1,\n  )\n}\n"),
        ("fn f()->i64{g(x // c\n // d\n, // e\n1)}", "fn f() -> i64 {\n  g(\n    x, // c\n    // d\n    // e\n    1,\n  )\n}\n"),
        (
            "proc f(a:i64)->i64 where 0<a // c\n,a<3 // d\n,{g(a) // e\n;\n\n a}",
            "proc f(a: i64) -> i64\n  where 0 < a, // c\n    a < 3 // d\n{\n  g(a); // e\n\n  a\n}\n",
        ),
        ("fn f\n// c\n()->i64{1}", "fn f\n// c\n() -> i64 {\n  1\n}\n"),
        ("fn f()->i64{if x // c\n{1} else // d\n{2}}", "fn f() -> i64 {\n  if x // c\n  {\n    1\n  } else // d\n  {\n    2\n  }\n}\n"),
        ("// only a comment", "// only a comment\n"),
        ("", ""),
        ("fn f()->Str{\"a // not a comment\"} // one", "fn f() -> Str { \"a // not a comment\" } // one\n"),
    ];
    for (input, want) in cases {
        let got = stable(input, input).unwrap_or_else(|| panic!("{input} does not parse"));
        assert_eq!(got, want, "{input}");
    }
    // How long a comment is does not matter to what is below it.
    let below = format!("// {}\nfn f(a: i64) -> i64 {{ a + 1 }}\n", "c".repeat(120));
    assert_eq!(stable("below", &below).expect("parses"), below);
    let long = format!("proc f() -> i64 {{ g({}) }}", ["argument_number"; 12].join(", "));
    let got = stable("long", &long).expect("parses");
    assert!(got.lines().all(|l| l.len() <= 100) && got.contains("argument_number\n  )\n}"), "{got}");
    // A `par let` that does not fit has each branch on a line of its own.
    let branch = format!("a = g({}) // c\n", ["argument"; 7].join(","));
    let got = stable("par", &format!("proc f() -> i64 {{ par let {branch}, {branch}; a }}")).expect("parses");
    let line = format!("a = g({})", ["argument"; 7].join(", "));
    assert_eq!(got, format!("proc f() -> i64 {{\n  par let {line}, // c\n    {line}; // c\n  a\n}}\n"));
    // A comment before it does not change where it begins.
    let commented = "proc f() -> i64 {\n  // c\n  par let a = f(), // d\n    // e\n    b = f();\n  a\n}\n";
    assert_eq!(stable("par after a comment", commented).expect("parses"), commented);
}

/// Where a line that is too long is broken.
#[test]
fn long_lines() {
    let a = "a_long_name";
    let four = [a; 4].join(", ");
    for (what, text) in [
        // A lambda at the end of a call stays on the line, and its block is indented once.
        ("a block", format!("  g({four}, proc(x, ref y) => {{\n    f(x);\n    y\n  }});\n")),
        ("in a `let`", format!("  let v = g({four}, fn(x) => match x {{\n    1 => 2,\n    _ => {a},\n  }});\n")),
        ("in another", format!("  g({a}, proc(x) => {{\n    f(x);\n    h({a}, proc(z) => {{\n      f({a});\n      1\n    }})\n  }});\n")),
        // Unless what is before the block needs more than the line has,
        ("long", format!("  {a}(\n    {four}, {a}, {a}, proc(x) => {{\n      f(x);\n      1\n    }},\n  );\n")),
        // the lambda is not the last one, or a comment is between them.
        ("first", format!("  g(\n    proc(x) => {{\n      f(x);\n      1\n    }},\n    {a}\n  );\n")),
        ("a comment", format!("  g(\n    {a}, // c\n    proc(x) => {{\n      f(x);\n      1\n    }},\n  );\n")),
        ("a comment behind it", format!("  g(\n    {a}, proc(x) => {{\n      f(x);\n      1\n    }}, // c\n  );\n")),
        // The operators that bind least are the first to be broken at.
        (
            "conditions",
            format!("  let b = {a} < {a} && {a} + 1 <= {a}\n    && {a} < {a} * 2 - {a} && 0 <= {a} && {a} < {a}\n    && 0 <= {a};\n"),
        ),
        (
            "or",
            format!("  if {a} < {a} && {a} + 1 <= {a} && {a} < {a} * 2\n    || {a} == {a} && {a} == 1 || {a} != {a} {{\n    f(1)\n  }}\n"),
        ),
        // One that does not fit on a line of its own is broken inside.
        ("a long one", format!("  let b = {a} < {a}\n    && {a} + {a} + {a} * {a} + {a}\n      < {a} * {a} + {a} + {a};\n")),
    ] {
        let text = format!("proc main() {{\n{text}}}\n");
        assert_eq!(stable(what, &text).unwrap_or_else(|| panic!("{what} does not parse:\n{text}")), text, "{what}");
        let flat = if what.contains("comment") { text.clone() } else { text.split_whitespace().collect::<Vec<_>>().join(" ") };
        assert_eq!(stable(what, &flat).unwrap_or_else(|| panic!("{what} does not parse:\n{text}")), text, "{what}");
    }
    // The type of a law, and what stands after the parameters.
    let args = [format!("ghost {a}: i64").as_str(); 5].join(", ");
    let what = "law";
    for text in [
        format!("fn f(\n  {}\n) -> {a} < g({a});\n", args.replacen(", ", ",\n  ", 0)),
        format!("axiom f: (ghost {a}: i64) -> (ghost b: {a} < 3) -> (ghost c: {a} < 3)\n  -> {a} < g({a});\n"),
    ] {
        let text = if text.starts_with("fn") { text.replace(";\n", " { auto }\n") } else { text };
        let got = stable("law", &text).unwrap_or_else(|| panic!("{what} does not parse:\n{text}"));
        assert!(got.lines().all(|l| l.len() <= 100 && !l.trim_start().starts_with('<')), "{got}");
    }
}

/// The short forms of LANGUAGE.md 3.7 stay what they are.
#[test]
fn the_layout_of_short_forms() {
    let conditions = "0 <= argument_number , argument_number < another_argument , 0 <= another_argument";
    for (input, want) in [
        ("const A:i64=1;const b.C:vec.Table(i64,_)=[ 1,2 , ];", "const A: i64 = 1;\nconst b.C: vec.Table(i64, _) = [1, 2];\n".to_string()),
        (
            "const A:vec.Table(i64,_)=[1000000000,1000000000,1000000000,1000000000,1000000000,1000000000,1000000000];",
            format!("const A: vec.Table(i64, _) = [\n  {}1000000000\n];\n", "1000000000, ".repeat(6)),
        ),
        ("fn f(n:i64,ghost h:0<=n)->n<9{h}", "fn f(n: i64, ghost h: 0 <= n) -> n < 9 { h }\n".to_string()),
        ("fn f(n:i64)->i64 where 0<=n,hi:n<9,{n}", "fn f(n: i64) -> i64 where 0 <= n, hi: n < 9 { n }\n".to_string()),
        ("fn f(n:i64)->i64 where 0<=n, // c\n{n}", "fn f(n: i64) -> i64\n  where 0 <= n // c\n{\n  n\n}\n".to_string()),
        ("fn f(n:i64)->i64 where 0<=n decreases n{n}", "fn f(n: i64) -> i64 where 0 <= n decreases n { n }\n".to_string()),
        // The services come after the conditions, below them when both do not fit on a line.
        ("proc f(n:i64)where 0<=n,n<9 needs A,b.C(Str){}", "proc f(n: i64) where 0 <= n, n < 9 needs A, b.C(Str) {}\n".to_string()),
        (
            "proc a_proc_with_long_names(first_number:i64,second_number:i64,ref a:Array(i64,h*k))->i64 where 0<=first_number needs Clock,Files{x}",
            "proc a_proc_with_long_names(first_number: i64, second_number: i64, ref a: Array(i64, h * k)) -> i64\n  where 0 <= first_number needs Clock, Files {\n  x\n}\n".to_string(),
        ),
        (
            "proc a_proc_with_long_names(first_number:i64,second_number:i64)->i64 where 0<=first_number&&first_number<=1000000,0<=second_number needs a.long.name.of.a.Clock{x}",
            "proc a_proc_with_long_names(first_number: i64, second_number: i64) -> i64\n  where 0 <= first_number && first_number <= 1000000, 0 <= second_number\n  needs a.long.name.of.a.Clock {\n  x\n}\n".to_string(),
        ),
        (
            "service S{a(i:i64)->i64 where 0<=i=f,b(s:Str)where ok:Str.len(s)<9,c()}",
            "service S {\n  a(i: i64) -> i64 where 0 <= i = f,\n  b(s: Str) where ok: Str.len(s) < 9,\n  c(),\n}\n".to_string(),
        ),
        // A `?` stands behind its value; what is in a text is not changed.
        ("fn f(ref a:Array(R,3))->R{g(a [1]?+1,$\"{ h(1)? }\")}", "fn f(ref a: Array(R, 3)) -> R { g(a[1]? + 1, $\"{ h(1)? }\") }\n".to_string()),
        ("type T{a(n:i64)where 0<=n,b where ok:1<2,c}", "type T { a(n: i64) where 0 <= n, b where ok: 1 < 2, c }\n".to_string()),
        ("proc p(f:proc(i:i64)where 0<=i){f(1,auto)}", "proc p(f: proc(i: i64) where 0 <= i) { f(1, auto) }\n".to_string()),
        ("proc main(){}", "proc main() {}\n".to_string()),
        ("fn f(ref a:Str,ref b:Str)->ref(a,b)Str{a}", "fn f(ref a: Str, ref b: Str) -> ref(a, b) Str { a }\n".to_string()),
        ("fn f(ref a:Str)->ref Str where 0<1{match ref(a){b=>b}}", "fn f(ref a: Str) -> ref Str where 0 < 1 { match ref (a) { b => b } }\n".to_string()),
        // `for`, `in`, `with { .. }` and refinements.
        ("proc f(){for i in 0 .. n{print(i)}for x in v{g(x)}print(1)}", "proc f() {\n  for i in 0..n { print(i) }\n  for x in v { g(x) }\n  print(1)\n}\n".to_string()),
        ("proc f()->i64{for i in a+1..=b with s:i64=0 where 0<=s,s<9{s}}", "proc f() -> i64 { for i in a + 1..=b with s: i64 = 0 where 0 <= s, s < 9 { s } }\n".to_string()),
        ("fn f(p:P)->P{p with{x=1,y=p.x,}with{y=2}}", "fn f(p: P) -> P { p with { x = 1, y = p.x } with { y = 2 } }\n".to_string()),
        ("fn f(p:P)->i64{match p with{x=1}{p(x)=>x}}", "fn f(p: P) -> i64 { match p with { x = 1 } { p(x) => x } }\n".to_string()),
        (
            "fn f(p:P)->P{p with{the_first_field=some_function(p.the_first_field),the_second_field=another_function(p.the_first_field)}}",
            "fn f(p: P) -> P {\n  p with {\n    the_first_field = some_function(p.the_first_field),\n    the_second_field = another_function(p.the_first_field),\n  }\n}\n".to_string(),
        ),
        (
            "proc f(){for some_index in some_function(1,2)..another_function(3,4)with the_value:vec.Vec(i64)=vec.new()where 0<=some_index{vec.push(the_value,1)}}",
            "proc f() {\n  for some_index in some_function(1, 2)..another_function(3, 4)\n    with the_value: vec.Vec(i64) = vec.new()\n    where 0 <= some_index {\n    vec.push(the_value, 1)\n  }\n}\n".to_string(),
        ),
        ("type M=i64 where self in 1..=12 derive(eq)type N(n:i64):Own=T where self<n;fn f(ref m:M)->i64{m}", "type M = i64 where self in 1..=12 derive (eq)\ntype N(n: i64) : Own = T where self < n;\nfn f(ref m: M) -> i64 { m }\n".to_string()),
        ("fn f(b:i64)->Bool{b in\"ab\"&&match ref b{other=>other}}", "fn f(b: i64) -> Bool { b in \"ab\" && match ref b { other => other } }\n".to_string()),
        // A condition that ends in a `)` is no body, and a word before a `(` makes no call.
        ("type U=i64 where p(self)derive(show)", "type U = i64 where p(self) derive (show)\n".to_string()),
        ("type U=i64 where(0<self)derive(show)fn f(n:i64)->Bool{n in(1)..2}", "type U = i64 where (0 < self) derive (show)\nfn f(n: i64) -> Bool { n in (1)..2 }\n".to_string()),
        // The lines of a string in a value of a text belong to the program.
        (
            "proc f(){if true{print_line($\"a {g(\"\"\"\n    x\n      y\n    \"\"\")} b\")}else{}}",
            "proc f() {\n  if true {\n    print_line(\n      $\"a {g(\"\"\"\n    x\n      y\n    \"\"\")} b\",\n    )\n  } else {}\n}\n".to_string(),
        ),
        ("proc main(){print(1);}", "proc main() {\n  print(1);\n}\n".to_string()),
        ("fn f(a:A)->i64{a [ 0 ] [i+1].x[a[0]]}", "fn f(a: A) -> i64 { a[0][i + 1].x[a[0]] }\n".to_string()),
        ("fn f()->i64{g(fn(a,ref x)=>a+0xFF)}", "fn f() -> i64 { g(fn(a, ref x) => a + 0xFF) }\n".to_string()),
        // The text between values is a string, the values are not touched either.
        ("fn f(n:i64)->Str{$\"a  {n+1}{{ {$\"{ n }\"}\"}", "fn f(n: i64) -> Str { $\"a  {n+1}{{ {$\"{ n }\"}\" }\n".to_string()),
        (
            "proc f()->i64{loop(i:i64=0)->i64 where 0<=i{break(i)}}",
            "proc f() -> i64 { loop (i: i64 = 0) -> i64 where 0 <= i { break(i) } }\n".to_string(),
        ),
        (
            &format!("fn some_function(argument_number:i64,another_argument:i64)->i64 where {conditions}{{1}}"),
            format!("fn some_function(argument_number: i64, another_argument: i64) -> i64\n  where {} {{\n  1\n}}\n", conditions.replace(" ,", ",")),
        ),
        // Before the brackets of the result type those of the parameters are broken.
        (
            "proc some_product(h:i64,k:i64,w:i64,ref a:Array(i64,h*k),ref b:Array(i64,k*w))->Array(i64,h*w) where 0<=h{x}",
            "proc some_product(\n  h: i64, k: i64, w: i64, ref a: Array(i64, h * k), ref b: Array(i64, k * w)\n) -> Array(i64, h * w)\n  where 0 <= h {\n  x\n}\n".to_string(),
        ),
    ] {
        let got = stable(input, input).unwrap_or_else(|| panic!("{input} does not parse"));
        assert_eq!(got, want, "{input}");
    }
}

/// An `auto` that a call can leave out is dropped, one that it cannot stays; the names decide,
/// those of imported files too.
#[test]
fn final_autos_are_dropped() {
    let dir = TempDir::new("fmt-auto");
    let (lib, main) = (dir.path("lib.vow"), dir.path("main.vow"));
    std::fs::write(&lib, "proc some(n: i64, ghost p: Eq(Bool, 0 <= n, true), ghost q: Eq(i64, n, n)) -> i64 { n }\n").expect("write");
    let text = |a: &str, b: &str, c: &str, d: &str| {
        format!(
            "import \"lib.vow\";\n\n\
             fn fact(ghost p: Eq(Bool, 1 <= 2, true)) -> i64 {{ 1 }}\n\n\
             fn other(n: i64, ghost p: Eq(Unit, Unit.unit, Unit.unit)) -> i64 {{ n }}\n\n\
             fn local(f: (n: i64, ghost p: Eq(Bool, 0 <= 1, true)) -> i64) -> i64 {{ f(1, auto) }}\n\n\
             proc main() -> i64 {{\n\
             \x20 let x = some(3{a});\n\
             \x20 let y = some(\n\
             \x20   3, // why\n\
             \x20   auto{b}\n\
             \x20 );\n\
             \x20 let z = i64.div(x + fact({c}), 2{d});\n\
             \x20 let w = some(3, refl(Bool, true){b});\n\
             \x20 x + y + z + w + other(1, refl(Unit, Unit.unit))\n\
             }}\n"
        )
    };
    let long = text(", auto, auto", ", auto", "auto", ", auto");
    std::fs::write(&main, &long).expect("write");
    assert_eq!(vow(&["fmt", s(&main)]).status, Some(0));
    // One of them has a comment before it.
    assert_eq!(read(&main), text("", ", auto", "", "").replace("refl(Bool, true), auto", "refl(Bool, true)"));
    let out = vow(&["run", s(&main)]);
    assert_eq!(out.status, Some(12), "{}", out.stderr);
    assert_eq!(vow(&["fmt", "--check", s(&main)]).status, Some(0));
    // A name that is not known: nothing is dropped.
    std::fs::write(&main, "proc main() -> i64 { some(3, auto, auto) }\n").expect("write");
    assert_eq!(vow(&["fmt", "--check", s(&main)]).status, Some(0));
}

/// A block that ends with `;` keeps it, and a final `Unit.unit` of a block is dropped.
#[test]
fn blocks_without_a_final_expression() {
    let dir = TempDir::new("fmt-unit");
    let main = dir.path("main.vow");
    std::fs::write(
        &main,
        "fn a() -> Unit { Unit.unit }\nfn b(n: i64) -> Unit { if n < 0 { a(); Unit.unit } else { Unit.unit // kept\n } }\n\
         proc main() -> i64 { match 1 { 1 => { b(2); }, _ => {} }; { let u = Unit.unit; }; let v = {Unit.unit}; a(); 0 }\n",
    )
    .expect("write");
    let out = vow(&["fmt", s(&main)]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let text = "fn a() -> Unit {}\nfn b(n: i64) -> Unit {\n  if n < 0 {\n    a();\n  } else { // kept\n  }\n}\nproc main() -> i64 {\n  \
        match 1 {\n    1 => {\n      b(2);\n    },\n    _ => {},\n  }\n  {\n    let u = Unit.unit;\n  }\n  let v = {};\n  a();\n  0\n}\n";
    assert_eq!(read(&main), text);
    assert_eq!(vow(&["fmt", "--check", s(&main)]).status, Some(0));
    assert_eq!(vow(&["run", s(&main)]).status, Some(0));
}

/// A statement that is an `if`, `match`, `loop` or block has no `;` unless what follows
/// would be read as a part of it, and an `else` that does nothing is dropped.
#[test]
fn statements_that_are_blocks() {
    let dir = TempDir::new("fmt-block");
    let main = dir.path("main.vow");
    let head = "fn f(n: i64) -> Unit {}\nproc main() -> i64 {\n  let n = 3;\n";
    for (from, to) in [
        ("if n < 1 { f(n); } else { Unit.unit }; f(n);", "if n < 1 {\n    f(n);\n  }\n  f(n);"),
        ("if n < 1 { f(1) } else if n < 2 { f(2) } else {} f(n);", "if n < 1 { f(1) } else if n < 2 { f(2) }\n  f(n);"),
        ("if n < 1 { 1 } else { 2 }; -n;", "if n < 1 { 1 } else { 2 };\n  -n;"),
        ("if n < 1 { 1 } else { 2 }; (n);", "if n < 1 { 1 } else { 2 };\n  (n);"),
        ("if n < 1 { 1 } else { 2 } + if n < 1 { 1 } else { 2 }; f(n);", "if n < 1 { 1 } else { 2 } + if n < 1 { 1 } else { 2 };\n  f(n);"),
        ("{ f(n) }; { f(n) } { f(n) }", "{ f(n) }\n  { f(n) }\n  { f(n) }"),
        ("match n { 1 => f(1), _ => {} }; if match n < 1 { true => false, false => true } { f(n) } if { n < 1 } && { true } { f(n) }; let x = { n };",
         "match n {\n    1 => f(1),\n    _ => {},\n  }\n  if match n < 1 {\n    true => false,\n    false => true,\n  } {\n    f(n)\n  }\n  if { n < 1 } && { true } { f(n) }\n  let x = { n };"),
        ("match n { 1 => { f(1); } 2 => match n { _ => {} } _ => { n } + n };",
         "match n {\n    1 => {\n      f(1);\n    },\n    2 => match n { _ => {} },\n    _ => { n } + n,\n  }"),
        ("loop (i: i64 = 0) -> Unit { if i < n { continue(i + 1) } else { break({}) } }; // why\n f(n);",
         "loop (i: i64 = 0) -> Unit { if i < n { continue(i + 1) } else { break({}) } } // why\n  f(n);"),
        ("loop (i: i64 = 0, ghost a: Eq(Bool, i < (i + 1), true) = auto, ghost b: Eq(i64, n, n) = auto) -> Unit { break({}) } let p: Eq(i64, n, n) = auto;",
         "loop (i: i64 = 0, ghost a: Eq(Bool, i < (i + 1), true), ghost b: Eq(i64, n, n)) -> Unit {\n    break({})\n  }\n  let p: Eq(i64, n, n) = auto;"),
        ("f('a' - '\\n');", "f('a' - '\\n');"),
        ("match n { _ => f } (1);", "match n { _ => f } (1);"),
        // Directly behind a block it passes on what the block gives.
        ("if n < 1 { f(n) } else { f(1) }?; match n { _ => f(n) }?; loop (i: i64 = 0) -> Unit { break(f(i)) }?; { f(n) }?;",
         "if n < 1 { f(n) } else { f(1) }?;\n  match n { _ => f(n) }?;\n  loop (i: i64 = 0) -> Unit { break(f(i)) }?;\n  { f(n) }?;"),
        ("if n < 1 { f(n); } else {} f(?);", "if n < 1 {\n    f(n);\n  }\n  f(?);"),
    ] {
        std::fs::write(&main, format!("{head}  {from} 0\n}}\n")).expect("write");
        let out = vow(&["fmt", s(&main)]);
        assert_eq!(out.status, Some(0), "{from}\n{}", out.stderr);
        assert_eq!(read(&main), format!("{head}  {to}\n  0\n}}\n"), "{from}");
        assert_eq!(vow(&["fmt", "--check", s(&main)]).status, Some(0));
    }
}

/// A block in a header is a value, not the body of the form, also where the form is an arm: `vow fmt` refused the
/// program and `vow expand` printed nothing for the whole file.
#[test]
fn blocks_in_headers() {
    let dir = TempDir::new("fmt-header");
    let file = dir.path("p.vow");
    let head = "type P { p(x: i64, y: i64) }\nproc other(n: i64) { print(n); }\n";
    let mut wrong = String::new();
    for form in [
        "for a in 0..n with s: i64 = { 8 } { s + a }",
        "for a in 0..{ let k = 8; k } with s: i64 = 0 { s + a }",
        "for a in { 0 }..=9 with s: i64 = 0 { s + a }",
        "for a in 0..if n < 9 { 3 } else { 4 } with s: i64 = match n { 0 => 3, _ => 4 } { s + a }",
        "for a in 0..n + { 1 } with s: i64 = loop (i: i64 = 0) -> i64 { break(3) } { s + a }",
        "loop (i: i64 = { 3 }) -> i64 { break(i) }",
        "match { n } { 3 => 1, _ => 2 }",
        "if { n < 9 } { 1 } else { 2 }",
        "if !{ n < 1 } && { true } { 1 } else if n in { 0 }..{ 9 } { 3 } else { 2 }",
        "(p with { x = { 3 } }).x",
    ] {
        for body in [
            form.to_string(),
            format!("match n {{ 0 => {form}, 1 => {{ {form} }} _ => {form} }}"),
            format!("let z = {form}; match z {{ 0 => {form}, _ => 1 }}"),
        ] {
            let src = format!("{head}proc f(p: P, n: i64) -> i64 {{ {body} }}\n");
            std::fs::write(&file, &src).expect("write");
            assert_eq!(vow(&["check", s(&file)]).status, Some(0), "{src}");
            let expanded = vow(&["expand", s(&file)]);
            // What stands beside it is always there.
            let bad =
                expanded.status != Some(0) || !expanded.stdout.contains("// `other` in full") || expanded.stdout.contains("not laid out");
            if bad || stable(&body, &src).is_none() {
                wrong.push_str(&format!("{body}\n{}{}\n", expanded.stdout, expanded.stderr));
            }
            assert_eq!(vow(&["fmt", s(&file)]).status, Some(0), "{src}");
            assert_eq!(vow(&["check", s(&file)]).status, Some(0), "{src}\n{}", read(&file));
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

#[test]
fn the_command() {
    let dir = TempDir::new("fmt");
    let (a, b) = (dir.path("a.vow"), dir.path("b.vow"));
    std::fs::write(&a, "proc main()->i64{0}\n").expect("write");
    std::fs::write(&b, "proc main() -> i64 { 0 }\n").expect("write");
    let out = vow(&["fmt", s(&a), s(&b), "--check"]);
    assert_eq!((out.status, out.stdout.trim()), (Some(1), s(&a)), "{}", out.stderr);
    assert_eq!(read(&a), "proc main()->i64{0}\n", "--check writes nothing");
    assert_eq!(vow(&["fmt", s(&a), s(&b)]).status, Some(0));
    assert_eq!(read(&a), read(&b));
    assert_eq!(vow(&["fmt", s(&a), s(&b), "--check"]).status, Some(0));
    // A file that does not parse is left alone, and the others are still done.
    std::fs::write(&a, "proc main( -> i64 { 0 }\n").expect("write");
    std::fs::write(&b, "proc main()->i64{0}\n").expect("write");
    let out = vow(&["fmt", s(&a), s(&b)]);
    assert_eq!(out.status, Some(1));
    assert!(out.stderr.contains("error[E01") && out.stderr.contains("a.vow:1:"), "{}", out.stderr);
    assert_eq!(read(&a), "proc main( -> i64 { 0 }\n");
    assert_eq!(read(&b), "proc main() -> i64 { 0 }\n");
    assert_eq!(vow(&["fmt"]).status, Some(2));
    assert_eq!(vow(&["fmt", "/nonexistent.vow"]).status, Some(2));
}

/// What an editor shows in another way than it is read is refused by every command alike, and the file stays as it is.
#[test]
fn a_file_with_hidden_characters() {
    let dir = TempDir::new("hidden");
    let file = dir.path("a.vow");
    for (text, place, what) in [
        ("\u{feff}proc main() {}\n", "1:1", "byte order mark"),
        ("proc main() { // the end\r }\n", "1:25", "`\\r`"),
        ("// one\r\nproc main() {}\n// a \u{202e}b\n", "3:6", "`\\u{202e}`"),
        // The end of a line for some editors, and what a terminal obeys: this one goes up and writes over the line before.
        ("proc main() {} // a\u{c}b\n", "1:20", "`\\u{c}`"),
        ("proc main() {} // a\u{85}b\n", "1:20", "`\\u{85}`"),
        ("proc main() {}\n// a\u{1b}[1Ab\n", "2:5", "`\\u{1b}`"),
        ("proc main() { print(\"\u{9b}2J\"); }\n", "1:22", "`\\u{9b}`"),
    ] {
        std::fs::write(&file, text).expect("write");
        for args in [&["fmt"][..], &["fmt", "--check"], &["check"], &["expand"]] {
            let o = vow(&[args, &[s(&file)]].concat());
            let said = o.stdout + &o.stderr;
            assert!(o.status == Some(1), "{args:?}: {:?} {said}", o.status);
            assert!(said.contains(&format!("a.vow:{place}: error[E0001]")) && said.contains(what), "{args:?}: {said}");
            assert!(!said.contains(['\u{202e}', '\u{feff}', '\u{c}', '\u{85}', '\u{1b}', '\u{9b}']), "{args:?}: {said}");
            assert_eq!(std::fs::read_to_string(&file).expect("reads"), text);
        }
    }
    // A program can have the characters, as escapes, and what `derive.quote` writes has them so too.
    let text = "import \"std/derive.vow\";\nproc main() { print_line(derive.quote(\"a\\u{202e}b\\u{2069}\\r\\u{e9}\\u{2027}\")); }\n";
    std::fs::write(&file, text).expect("write");
    let o = vow(&["run", s(&file)]);
    assert_eq!(o.stdout, "\"a\\xe2\\x80\\xaeb\\xe2\\x81\\xa9\\x0d\u{e9}\u{2027}\"\n", "{}", o.stderr);
}
