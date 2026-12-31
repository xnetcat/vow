//! What `vow` remembers of earlier runs changes how long a run takes and nothing else: the messages, the exit status and
//! the files that are built are those of `--no-cache`, whatever was edited in between, and whatever happened to the cache.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;
#[cfg(unix)]
use std::time::SystemTime;

#[cfg(unix)]
use common::run_fed;
use common::{native, root, run_cmd, vow_bin, Out, TempDir};

/// The files of `tests/again`: laws that `auto` finds by their names, constants, a service, `derive`, also with a
/// function of the program, `?`, a measure.
const FILES: [&str; 6] = ["main.vow", "shapes.vow", "lib/num.vow", "lib/box.vow", "lib/nat.vow", "lib/word.vow"];

type Texts = BTreeMap<String, String>;

fn program() -> Texts {
    let read = |f: &&str| (f.to_string(), std::fs::read_to_string(root().join("crates/cli/tests/again").join(f)).expect("a file"));
    FILES.iter().map(read).collect()
}

/// An edit: in every file whose name ends with the first, all of the second becomes the third. The next time it goes the
/// other way.
const EDITS: &[(&str, &str, &str)] = &[
    // Numbers, comments, blank lines.
    ("num.vow", "= 10;", "= 5;"),
    ("num.vow", "sum + num.twice(i)", "sum + num.twice(i) + 1"),
    ("num.vow", "{ x + x }", "{ 2 * x }"),
    ("main.vow", "num.sum(5)", "num.sum(6)"),
    ("shapes.vow", "3 * r * r", "4 * r * r"),
    ("num.vow", "// Numbers.", "// Numbers, and what is known of them.\n// More.\n"),
    ("shapes.vow", "type Shape {", "// A shape.\n\ntype Shape\n  // Here.\n{"),
    ("nat.vow", "    zero => m,", "\n    // Nothing to add.\n    zero => m,"),
    // Names: of a variable, of a function everywhere and in one file only.
    ("num.vow", "(x: i64) -> i64 { if x < 0 { 0 } else { x } }", "(n: i64) -> i64 { if n < 0 { 0 } else { n } }"),
    (".vow", "num.twice", "num.double"),
    ("num.vow", "num.sum", "num.total"),
    ("nat.vow", "plus_zero", "plus_nothing"),
    ("main.vow", "area(Shape", "aera(Shape"),
    // Proofs and laws.
    ("num.vow", "fn num.up_nonneg(x: i64) -> 0 <= num.up(x) { auto }", ""),
    ("num.vow", "num.up_nonneg", "num.up_never_negative"),
    ("num.vow", "0 <= num.up(x) { auto }", "0 < num.up(x) { auto }"),
    ("num.vow", "0 <= num.up(x) { auto }", "0 <= num.up(x) { if x < 0 { auto } else { auto } }"),
    ("nat.vow", "Nat.zero), n) { auto }", "Nat.zero), n) {\n  match n {\n    zero => auto,\n    succ(k) => {\n      ghost let _ = plus_zero(k);\n      auto\n    },\n  }\n}"),
    ("main.vow", "{ plus_zero(n) }", "{ auto }"),
    ("main.vow", "fn proof", "axiom bold: (n: i64) -> n == 0;\n\nfn proof"),
    ("shapes.vow", "  let n = num.up(i);", "  let n = i;"),
    // Types and what is written for them.
    ("shapes.vow", "derive (eq, show)", "derive (show, eq, json)"),
    ("shapes.vow", "derive (eq, show)", ""),
    ("shapes.vow", "round(r: i64)", "round(radius: i64)"),
    ("box.vow", "type Found : Own { ok(b: Box), none } derive (free, word)", "type Found : Own { ok(b: Box), none } derive (word)\n\nproc Found.free(f: Found) {\n  match f {\n    ok(b) => Box.free(b),\n    none => {},\n  }\n}"),
    // What a function of the program makes of a type. (`num.twice`, above, is a part of that, too.)
    ("word.vow", " has {", " had {"),
    ("word.vow", "// What", "// Here is what"),
    ("word.vow", ".word() -> Str {{ {q} }}", ".word() -> i64 {{ 5 }}"),
    ("word.vow", ".word() -> Str", ".words() -> Str"),
    ("word.vow", "{{ {q} }}\\n", "{{ {q} \\n"),
    ("word.vow", "derive.Made.made(\"\", code)", "Str.drop(code);\n  derive.Made.wrong(d.at, \"no\")"),
    ("box.vow", "derive (free, word)", "derive (free)"),
    ("box.vow", "none } derive", "none, more } derive"),
    // Who needs what.
    ("main.vow", "service Out { put(n: i64) -> Unit = num.print }", "service Out { put(n: i64) -> Unit = io.print_i64 }"),
    ("main.vow", "say(count(3));", "provide Out { put(n) => num.print(n + 1) } { say(count(3)) };"),
    // A service with the name that functions of a file start with which does not import it.
    ("shapes.vow", "proc at(", "service nat { tell(n: i64) -> Unit = num.print }\n\nproc at("),
    ("shapes.vow", "proc area(", "service nat { before(ghost T: Type, x: i64) -> i64 }\n\nproc area("),
    // Imports.
    ("shapes.vow", "import \"lib/num.vow\";", ""),
    ("main.vow", "import \"std/vec.vow\";", "import \"std/vec.vow\";\nimport \"std/sort.vow\";"),
    ("main.vow", "import \"shapes.vow\";\nimport \"lib/num.vow\";", "import \"lib/num.vow\";\nimport \"./shapes.vow\";"),
    ("num.vow", "// Numbers.", "import \"nat.vow\";\n// Numbers."),
    // The same name twice, a name that hides, a function more, and one that cannot be parsed.
    ("box.vow", "proc both", "proc area(n: i64) -> i64 { n }\n\nproc both"),
    ("nat.vow", "fn count", "fn num.up_count(n: i64) -> i64 { n }\n\nfn count"),
    ("box.vow", "proc both", "export proc four() -> i64 { 4 }\n\nproc both"),
    ("num.vow", "proc num.print(n: i64) {", "proc num.print(n: i64) {{"),
    ("main.vow", "proc main() -> i64", "proc main() -> Bool"),
];

/// Moves `from` to `to` and corrects what names it.
fn moved(texts: &Texts, from: &str, to: &str, names: &[(&str, &str)]) -> Texts {
    let mut out = texts.clone();
    if let Some(mut text) = out.remove(from) {
        for (a, b) in names {
            text = text.replace(a, b);
        }
        out.insert(to.into(), text);
    }
    for text in out.values_mut() {
        *text = text.replace(&format!("\"{from}\""), &format!("\"{to}\""));
    }
    out
}

fn put(dir: &Path, texts: &Texts) {
    for entry in ["lib", "deep", "main.vow", "shapes.vow", "forms.vow"] {
        let p = dir.join(entry);
        let _ = if p.is_dir() { std::fs::remove_dir_all(&p) } else { std::fs::remove_file(&p) };
    }
    for (name, text) in texts {
        let p = dir.join(name);
        std::fs::create_dir_all(p.parent().expect("a directory")).expect("mkdir");
        std::fs::write(p, text).expect("write");
    }
}

fn vow(dir: &Path, cache: &Path, args: &[&str]) -> Out {
    run_cmd(Command::new(vow_bin()).args(args).current_dir(dir).env(vow_cli::CACHE_DIR_VAR, cache), Duration::from_secs(300))
}

/// `text` without the two numbers that say how much was taken from the cache.
fn plain(text: &str) -> String {
    let mut out = String::new();
    for line in text.lines() {
        let words: Vec<&str> = line.split(' ').collect();
        let counts = |i: usize| words.get(i + 1).is_some_and(|w| *w == "reused" || *w == "re-checked");
        let shown: Vec<&str> = words.iter().enumerate().map(|(i, w)| if counts(i) { "N" } else { w }).collect();
        out.push_str(&shown.join(" "));
        out.push('\n');
    }
    for field in ["\"reused\":", "\"rechecked\":"] {
        if let Some(at) = out.find(field).map(|i| i + field.len()) {
            let end = out[at..].find([',', '}']).map_or(out.len(), |n| at + n);
            out.replace_range(at..end, "N");
        }
    }
    out
}

/// All that a run shows, and what it built.
type Seen = (Option<i32>, String, String, Option<Vec<u8>>);

fn seen(dir: &Path, cache: &Path, args: &[&str]) -> Seen {
    let out = vow(dir, cache, args);
    assert!(!out.timed_out && out.status.is_some(), "{args:?}: {}", out.stderr);
    (out.status, plain(&out.stdout), plain(&out.stderr), std::fs::read(dir.join("built")).ok())
}

/// The command as it is and with `--no-cache`, each with no earlier output in the way.
fn same_without_cache(dir: &Path, cache: &Path, args: &[&str], what: &str) -> Seen {
    let built = dir.join("built");
    let warm = seen(dir, cache, args);
    let _ = std::fs::remove_file(&built);
    let all = seen(dir, cache, &[args, &["--no-cache"]].concat());
    assert_eq!(warm.0, all.0, "status of {args:?} {what}\n{}{}\nwithout a cache:\n{}{}", warm.1, warm.2, all.1, all.2);
    assert_eq!((&warm.1, &warm.2), (&all.1, &all.2), "messages of {args:?} {what}");
    assert!(warm.3 == all.3 || all.0 != Some(0), "the file that {args:?} built {what}");
    let _ = std::fs::remove_file(&built);
    all
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

/// `VOW_AGAIN_STEPS` makes it longer.
#[test]
fn random_edits_give_what_a_run_without_a_cache_gives() {
    let steps = std::env::var("VOW_AGAIN_STEPS").ok().and_then(|n| n.parse().ok()).unwrap_or(45);
    let commands: [&[&str]; 8] = [
        &["check", "main.vow"],
        &["check", "main.vow", "--json"],
        &["check", "main.vow", "--no-recheck"],
        &["check", "./main.vow"],
        &["build", "main.vow", "-o", "built", "--target", native()],
        &["build", "main.vow", "-o", "built", "--target", "wasm"],
        &["build", "main.vow", "-o", "built", "--no-opt", "--target", native()],
        &["run", "main.vow"],
    ];
    let seeds = [0x9e37_79b9_7f4a_7c15u64, 0x1234_5678_9abc_def1];
    let good: usize = std::thread::scope(|scope| {
        let all = seeds.map(|seed| {
            scope.spawn(move || {
                let mut rng = Rng(seed);
                let dir = TempDir::new(&format!("again-{seed:x}"));
                let cache = dir.path("cache");
                let mut texts = program();
                let mut earlier = vec![texts.clone()];
                let mut story: Vec<String> = Vec::new();
                let mut good = 0;
                for step in 0..steps {
                    match rng.below(12) {
                        0 => {
                            texts = earlier[rng.below(earlier.len())].clone();
                            story.push("back".into());
                        }
                        1 => {
                            texts = program();
                            story.push("the first".into());
                        }
                        2 => {
                            let there = texts.contains_key("shapes.vow");
                            texts = if there {
                                moved(&texts, "shapes.vow", "forms.vow", &[])
                            } else {
                                moved(&texts, "forms.vow", "shapes.vow", &[])
                            };
                            story.push("shapes moved".into());
                        }
                        3 => {
                            let there = texts.contains_key("lib/nat.vow");
                            let (up, down) = ("\"num.vow\"", "\"../lib/num.vow\"");
                            texts = match there {
                                true => moved(&texts, "lib/nat.vow", "deep/nat.vow", &[(up, down)]),
                                false => moved(&texts, "deep/nat.vow", "lib/nat.vow", &[(down, up)]),
                            };
                            story.push("nat moved".into());
                        }
                        4 => story.push("nothing".into()),
                        _ => {
                            let (file, a, b) = EDITS[rng.below(EDITS.len())];
                            for (_, text) in texts.iter_mut().filter(|(name, _)| name.ends_with(file)) {
                                let forth = text.contains(a) && (b.is_empty() || !text.contains(b) || a.contains(b));
                                *text = if forth {
                                    text.replace(a, b)
                                } else if b.is_empty() {
                                    text.clone()
                                } else {
                                    text.replace(b, a)
                                };
                            }
                            story.push(format!("{file}: {a} <> {b}"));
                        }
                    }
                    earlier.push(texts.clone());
                    put(dir.0.as_path(), &texts);
                    let command = commands[rng.below(commands.len())];
                    let last = story[story.len().saturating_sub(6)..].join("\n  ");
                    let what = format!("in step {step} of {seed:x}, after\n  {last}");
                    let all = same_without_cache(&dir.0, &cache, command, &what);
                    good += usize::from(all.0 == Some(0));
                    // From time to time the run is repeated, as it is or with an earlier output in the way.
                    if rng.below(4) == 0 {
                        same_without_cache(&dir.0, &cache, command, &format!("again {what}"));
                    }
                }
                good
            })
        });
        all.map(|t| t.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).iter().sum()
    });
    assert!(good * 4 > steps * seeds.len(), "only {good} runs of programs without a mistake");
}

/// Every single edit of the program, and back.
#[test]
fn each_edit_and_the_way_back() {
    let parts: Vec<Vec<usize>> = (0..3).map(|k| (0..EDITS.len()).filter(|i| i % 3 == k).collect()).collect();
    std::thread::scope(|scope| {
        for part in &parts {
            scope.spawn(move || {
                let dir = TempDir::new(&format!("each-{}", part[0]));
                let cache = dir.path("cache");
                let first = program();
                put(&dir.0, &first);
                let check: &[&str] = &["check", "main.vow"];
                let good = same_without_cache(&dir.0, &cache, check, "at first");
                assert_eq!(good.0, Some(0), "{}", good.2);
                for &i in part {
                    let (file, a, b) = EDITS[i];
                    let mut texts = first.clone();
                    let mut changed = false;
                    for (_, text) in texts.iter_mut().filter(|(name, _)| name.ends_with(file)) {
                        changed |= text.contains(a);
                        *text = text.replace(a, b);
                    }
                    assert!(changed, "`{a}` is not in {file}");
                    put(&dir.0, &texts);
                    same_without_cache(&dir.0, &cache, check, &format!("after {file}: {a} -> {b}"));
                    put(&dir.0, &first);
                    let back = vow(&dir.0, &cache, check);
                    assert_eq!(plain(&back.stdout), good.1, "after the way back from {a}");
                }
            });
        }
    });
}

/// Every file below `dir`.
fn files(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        if e.path().is_dir() {
            out.extend(files(&e.path()));
        } else {
            out.push(e.path());
        }
    }
    out.sort();
    out
}

fn start(tag: &str) -> (TempDir, PathBuf) {
    let dir = TempDir::new(tag);
    put(&dir.0, &program());
    let cache = dir.path("cache");
    (dir, cache)
}

fn build() -> [&'static str; 6] {
    ["build", "main.vow", "-o", "built", "--target", native()]
}

#[cfg(unix)]
#[test]
fn what_was_built_is_there_again_whatever_happened_to_it() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let (dir, cache) = start("built");
    let built = dir.path("built");
    let first = vow(&dir.0, &cache, &build());
    assert_eq!(first.status, Some(0), "{}", first.stderr);
    let bytes = std::fs::read(&built).expect("built");
    let again = || {
        let out = vow(&dir.0, &cache, &build());
        assert_eq!((out.status, plain(&out.stdout)), (Some(0), plain(&first.stdout)));
        let m = built.symlink_metadata().expect("there");
        assert!(m.is_file() && m.permissions().mode() & 0o777 == 0o755, "{m:?}");
        assert!(std::fs::read(&built).expect("read") == bytes, "it is what it was");
    };
    // It stays the same file, but is as new as if it had been written. `make` looks at that.
    let old = SystemTime::now() - Duration::from_secs(5000);
    std::fs::File::open(&built).and_then(|f| f.set_modified(old)).expect("its time");
    let inode = built.metadata().expect("there").ino();
    again();
    let m = built.metadata().expect("there");
    assert!(m.modified().expect("a time") > old + Duration::from_secs(4000) && m.ino() == inode);
    std::fs::write(&built, b"another").expect("write");
    again();
    let mut same_size = bytes.clone();
    same_size[bytes.len() / 2] ^= 1;
    std::fs::write(&built, same_size).expect("write");
    again();
    std::fs::set_permissions(&built, std::fs::Permissions::from_mode(0o644)).expect("chmod");
    again();
    std::fs::rename(&built, dir.path("elsewhere")).expect("mv");
    std::os::unix::fs::symlink("elsewhere", &built).expect("link");
    again();
    std::fs::remove_file(&built).expect("rm");
    again();
    // The program itself is never written over.
    let out = vow(&dir.0, &cache, &["build", "main.vow", "-o", "lib/num.vow", "--target", native()]);
    assert_eq!(out.status, Some(2), "{}", out.stderr);
    assert!(out.stderr.contains("is the input file"), "{}", out.stderr);
}

/// The code of a program is made again only when something of it is left to make that is not the same.
#[test]
fn code_is_made_again_only_for_another_program() {
    let (dir, cache) = start("code");
    let code = || files(&cache.join("code-2"));
    let built = |what: &str, args: &[&str]| -> Vec<u8> {
        let (status, _, err, built) = same_without_cache(&dir.0, &cache, args, what);
        assert_eq!(status, Some(0), "{what}: {err}");
        built.expect("built")
    };
    let first = built("at first", &build());
    let mut entries = code();
    assert_eq!(entries.len(), 1);
    let num = program()["lib/num.vow"].clone();
    // The text, whether the code is the same, and the options.
    let plain = build();
    let no_opt = [&plain[..], &["--no-opt"]].concat();
    let wasm = ["build", "main.vow", "-o", "built", "--target", "wasm"];
    let cases: [(&str, String, bool, &[&str]); 6] = [
        ("a comment", format!("{num}// Numbers.\n"), true, &plain),
        ("a proof", num.replace("0 <= num.up(x) { auto }", "0 <= num.up(x) { if x < 0 { auto } else { auto } }"), true, &plain),
        ("something nobody uses", format!("{num}\nfn num.more(x: i64) -> i64 {{ x * 3 }}\n"), true, &plain),
        ("a function", num.replace("{ x + x }", "{ x + x + x }"), false, &plain),
        ("an option", num.clone(), false, &no_opt),
        ("a target", num.clone(), false, &wasm),
    ];
    for (what, text, same, args) in cases {
        assert!(!same || text != num, "{what} changes the text");
        std::fs::write(dir.path("lib/num.vow"), text).expect("write");
        let bytes = built(what, args);
        assert_eq!((bytes == first, code().len() - entries.len()), (same, usize::from(!same)), "{what}");
        entries = code();
    }
}

/// A program says in which line a sum does not fit, and that is no reason to make its code again: for every target, what comes
/// from the entry of another line is what the compiler makes, byte for byte (`same_without_cache`), also in a signed file for macOS.
#[test]
fn code_is_not_made_again_for_another_line() {
    let programs =
        ["linux-x86_64", "linux-arm64", "macos-arm64", "macos-x86_64", "windows-x86_64", "windows-arm64", "freebsd-x86_64", "wasm"]
            .map(|t| (t, vec![]));
    let libraries = ["linux-x86_64", "macos-arm64", "windows-x86_64", "windows-arm64"]
        .iter()
        .flat_map(|t| ["obj", "lib", "shared"].map(|kind| (*t, vec!["--emit", kind])));
    let all: Vec<_> = programs.into_iter().chain(libraries).collect();
    let run = |part: usize| {
        for (k, (target, more)) in all.iter().enumerate().filter(|(k, _)| k % 3 == part) {
            another_line(&format!("lines-{k}"), target, more);
        }
    };
    std::thread::scope(|scope| (0..3).for_each(|part| drop(scope.spawn(move || run(part)))));
}

fn another_line(tag: &str, target: &str, more: &[&str]) {
    let (dir, cache) = start(tag);
    let num = program()["lib/num.vow"].clone();
    let main = program()["main.vow"].clone();
    if !more.is_empty() {
        // A library has what it exports.
        std::fs::write(dir.path("main.vow"), format!("{main}\nexport proc sum(n: i64) -> i64 {{ num.sum(n) }}\n")).expect("write");
    }
    let args = [&["build", "main.vow", "-o", "built", "--target", target], more].concat();
    let (mut files_made, mut entries) = (Vec::new(), 0);
    // From one digit to three.
    for (k, lines) in [0, 1, 30, 200].into_iter().enumerate() {
        std::fs::write(dir.path("lib/num.vow"), format!("{}{num}", "// Numbers.\n".repeat(lines))).expect("write");
        let (status, _, err, built) = same_without_cache(&dir.0, &cache, &args, &format!("{lines} lines for {target} {more:?}"));
        assert_eq!(status, Some(0), "{err}");
        files_made.push(built.expect("built"));
        let now = files(&cache.join("code-2")).len();
        assert!(k == 0 || now == entries, "{lines} lines more made the code for {target} {more:?} again");
        entries = now;
    }
    files_made.dedup();
    assert_eq!(files_made.len(), 4, "the lines are in the program for {target} {more:?}");
}

#[test]
fn damaged_entries_are_ignored() {
    let (dir, cache) = start("damaged");
    let check: &[&str] = &["check", "main.vow"];
    let want = vow(&dir.0, &cache, check);
    assert_eq!(want.status, Some(0), "{}", want.stderr);
    vow(&dir.0, &cache, &build());
    std::fs::remove_file(dir.path("built")).expect("built");
    let whole: Vec<(PathBuf, Vec<u8>)> = files(&cache).into_iter().map(|p| (p.clone(), std::fs::read(p).expect("an entry"))).collect();
    assert!(whole.len() > 100);
    let restore = || whole.iter().for_each(|(p, b)| std::fs::write(p, b).expect("write"));
    type Harm = fn(usize, &[(PathBuf, Vec<u8>)]) -> Vec<u8>;
    let harms: [(&str, Harm); 5] = [
        ("emptied", |_, _| Vec::new()),
        ("cut", |i, all| all[i].1[..all[i].1.len() / 2].to_vec()),
        ("one bit", |i, all| {
            let mut b = all[i].1.clone();
            let at = (i * 7919) % b.len();
            b[at] ^= 1 << (i % 8);
            b
        }),
        ("swapped", |i, all| all[(i + 1) % all.len()].1.clone()),
        ("longer", |i, all| [&all[i].1[..], b"more"].concat()),
    ];
    for (what, harm) in harms {
        for changed in [false, true] {
            for (i, (p, _)) in whole.iter().enumerate() {
                std::fs::write(p, harm(i, &whole)).expect("write");
            }
            let mut texts = program();
            if changed {
                // Then what is kept of each file is looked at, too, and not only of the whole.
                let num = texts.get_mut("lib/num.vow").expect("the file");
                *num = num.replace("{ x + x }", "{ 2 * x }");
            }
            put(&dir.0, &texts);
            same_without_cache(&dir.0, &cache, check, what);
            same_without_cache(&dir.0, &cache, &build(), what);
            restore();
        }
    }
    // A mistake is found in a cache that is damaged, too.
    let mut texts = program();
    let num = texts.get_mut("lib/num.vow").expect("the file");
    *num = num.replace("0 <= num.up(x)", "0 < num.up(x)");
    put(&dir.0, &texts);
    for (i, (p, _)) in whole.iter().enumerate() {
        std::fs::write(p, harms[3].1(i, &whole)).expect("write");
    }
    assert_eq!(same_without_cache(&dir.0, &cache, check, "with a mistake").0, Some(1));
}

/// Entries of the same program with one number changed, put in the place of its own, are not believed.
#[test]
fn entries_of_another_program_are_not_believed() {
    let (dir, cache) = start("other");
    let mut wrong = program();
    let num = wrong.get_mut("lib/num.vow").expect("the file");
    *num = num.replace("0 <= num.up(x)", "0 < num.up(x)");
    let check: &[&str] = &["check", "main.vow"];
    assert_eq!(vow(&dir.0, &cache, check).status, Some(0));
    let good: BTreeMap<PathBuf, Vec<u8>> = files(&cache).into_iter().map(|p| (p.clone(), std::fs::read(p).expect("an entry"))).collect();
    put(&dir.0, &wrong);
    assert_eq!(vow(&dir.0, &cache, check).status, Some(1));
    // The run that found the mistake is replaced by that which did not.
    for (p, b) in &good {
        std::fs::write(p, b).expect("write");
    }
    let out = vow(&dir.0, &cache, check);
    assert_eq!(out.status, Some(1), "{}", out.stdout);
}

#[cfg(unix)]
#[test]
fn a_cache_that_others_can_write_to_is_not_believed() {
    use std::os::unix::fs::PermissionsExt;
    let (dir, cache) = start("others");
    let check: &[&str] = &["check", "main.vow"];
    let first = vow(&dir.0, &cache, &["check", "main.vow", "--no-cache"]);
    vow(&dir.0, &cache, check);
    let again = vow(&dir.0, &cache, check);
    assert!(again.stdout.contains(" 0 re-checked"), "{}", again.stdout);
    let mode = |m| {
        for d in std::fs::read_dir(&cache).expect("the cache").flatten().filter(|d| d.path().is_dir()) {
            std::fs::set_permissions(d.path(), std::fs::Permissions::from_mode(m)).expect("chmod");
        }
    };
    for m in [0o777, 0o770, 0o722] {
        mode(m);
        let out = vow(&dir.0, &cache, check);
        assert_eq!(out.stdout, first.stdout, "everything is checked again");
        assert!(out.stderr.contains("others can write to"), "{}", out.stderr);
    }
    mode(0o700);
    assert_eq!(vow(&dir.0, &cache, check).stdout, again.stdout);
    // Who can write to the cache itself can exchange its directories, though nobody else can write to those.
    for m in [0o777, 0o775, 0o1777] {
        std::fs::set_permissions(&cache, std::fs::Permissions::from_mode(m)).expect("chmod");
        for args in [check, &["build", "main.vow", "-o", "built"], &["run", "main.vow"]] {
            let out = vow(&dir.0, &cache, args);
            assert!(out.stderr.contains("others can write to") && !out.stdout.contains(" 0 re-checked"), "{}{}", out.stdout, out.stderr);
        }
        assert_eq!(vow(&dir.0, &cache, check).stdout, first.stdout, "everything is checked again");
    }
    std::fs::set_permissions(&cache, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    assert_eq!(vow(&dir.0, &cache, check).stdout, again.stdout);
    // Everything that was made there is for the user alone, and has a name by which old entries are found.
    for d in std::fs::read_dir(&cache).expect("the cache").flatten().filter(|d| d.path().is_dir()) {
        assert_eq!(d.metadata().expect("it is there").permissions().mode() & 0o777, 0o700, "{}", d.path().display());
        assert!(vow_cache::testing::is_ours(&d.file_name().to_string_lossy()), "{}", d.path().display());
    }
}

/// Vow 0.1.0 made the cache with the rights of all new directories, on many systems the group's too.
#[cfg(unix)]
#[test]
fn a_cache_of_an_earlier_version_is_closed_to_others_and_used() {
    use std::os::unix::fs::PermissionsExt;
    let (dir, cache) = start("earlier");
    let check: &[&str] = &["check", "main.vow"];
    let first = vow(&dir.0, &cache, check);
    let again = vow(&dir.0, &cache, check);
    assert!(again.stdout.contains(" 0 re-checked"), "{}", again.stdout);
    let usual = dir.path(vow_cli::DEFAULT_CACHE_DIR);
    std::fs::create_dir_all(usual.join("v3")).expect("mkdir");
    for d in [&usual, &usual.join("v3")] {
        std::fs::set_permissions(d, std::fs::Permissions::from_mode(0o775)).expect("chmod");
    }
    for out in [&first, &again] {
        let now = vow(&dir.0, &usual, check);
        assert_eq!((now.status, &now.stdout, &*now.stderr), (Some(0), &out.stdout, ""));
    }
    assert_eq!(usual.metadata().expect("there").permissions().mode() & 0o777, 0o755);
}

/// If one of the directories cannot be used, each run says so once and does its part again.
#[cfg(unix)]
#[test]
fn a_directory_of_the_cache_that_cannot_be_used_is_named() {
    use std::os::unix::fs::PermissionsExt;
    let (dir, cache) = start("named");
    std::fs::write(dir.path("t.vow"), "proc test.one() -> Bool { true }\n").expect("write");
    let commands: [&[&str]; 3] = [&["check", "main.vow"], &build(), &["test", "t.vow"]];
    let cold = commands.map(|c| seen(&dir.0, &cache, c));
    let mut kinds: Vec<PathBuf> =
        std::fs::read_dir(&cache).expect("the cache").flatten().map(|d| d.path()).filter(|d| d.is_dir()).collect();
    kinds.sort();
    assert_eq!(kinds.len(), 7, "{kinds:?}");
    let away = dir.path("away");
    for kind in &kinds {
        let mut named = 0;
        for linked in [false, true] {
            if linked {
                std::fs::set_permissions(kind, std::fs::Permissions::from_mode(0o700)).expect("chmod");
                std::fs::rename(kind, &away).expect("mv");
                std::os::unix::fs::symlink(&away, kind).expect("link");
            } else {
                std::fs::set_permissions(kind, std::fs::Permissions::from_mode(0o777)).expect("chmod");
            }
            for (command, cold) in commands.iter().zip(&cold) {
                // A run that is there again needs nothing else.
                files(&cache).iter().filter(|f| f.to_string_lossy().contains("runs-")).for_each(|f| std::fs::remove_file(f).expect("rm"));
                let out = vow(&dir.0, &cache, command);
                // The result of a test that is remembered is said in another way.
                let same = command[0] == "test" || plain(&out.stdout) == cold.1;
                assert!(out.status == cold.0 && same, "{command:?} without {}\n{}", kind.display(), out.stdout);
                let said: Vec<&str> = out.stderr.lines().filter(|l| l.contains("the cache")).collect();
                assert!(said.len() <= 1 && said.iter().all(|l| l.contains(&*kind.to_string_lossy())), "{command:?}: {}", out.stderr);
                named += said.len();
            }
        }
        // Not every command needs each of them, and `vow test` alone the results of tests.
        assert!(named >= 2, "nothing is said of {}", kind.display());
        std::fs::remove_file(kind).expect("rm");
        std::fs::rename(&away, kind).expect("mv");
    }
}

/// `vow build` says that it wrote a file only where it could have.
#[cfg(unix)]
#[test]
fn a_file_that_cannot_be_written_is_an_error_though_it_is_there() {
    use std::os::unix::fs::PermissionsExt;
    let (dir, cache) = start("closed");
    let out = dir.path("out");
    std::fs::create_dir(&out).expect("mkdir");
    let build: &[&str] = &["build", "main.vow", "-o", "out/built", "--target", native()];
    let first = vow(&dir.0, &cache, build);
    assert_eq!(first.status, Some(0), "{}", first.stderr);
    let bytes = std::fs::read(out.join("built")).expect("built");
    std::fs::set_permissions(&out, std::fs::Permissions::from_mode(0o500)).expect("chmod");
    // For root nothing is closed.
    let closed = std::fs::File::create(out.join("try")).is_err();
    let seen = same_without_cache(&dir.0, &cache, build, "in a directory that is closed");
    assert_eq!(seen.0 == Some(2) && seen.2.contains("cannot write"), closed, "{}", seen.2);
    assert_eq!(std::fs::read(out.join("built")).expect("it stays"), bytes);
    std::fs::set_permissions(&out, std::fs::Permissions::from_mode(0o700)).expect("chmod");
    let again = vow(&dir.0, &cache, build);
    assert!(again.status == Some(0) && again.stdout.contains("wrote out/built"), "{}", again.stderr);
    assert_eq!(
        std::fs::read_dir(&out).expect("there").flatten().filter(|e| e.file_name() != "try").count(),
        1,
        "nothing is left beside it"
    );
}

#[cfg(unix)]
#[test]
fn a_cache_that_cannot_be_written_costs_only_time() {
    let (dir, cache) = start("full");
    let check: &[&str] = &["check", "main.vow"];
    let want = vow(&dir.0, &cache, &["check", "main.vow", "--no-cache"]);
    assert_eq!(want.status, Some(0), "{}", want.stderr);
    // No file may get larger than one block: every write fails in the middle, as on a disk that is full.
    let line = "trap '' XFSZ; ulimit -f 1; exec \"$0\" check main.vow";
    for _ in 0..2 {
        let mut c = Command::new("sh");
        c.args(["-c", line, vow_bin()]).current_dir(&dir.0).env(vow_cli::CACHE_DIR_VAR, &cache);
        let out = run_cmd(&mut c, Duration::from_secs(120));
        assert_eq!((out.status, plain(&out.stdout)), (Some(0), plain(&want.stdout)), "{}", out.stderr);
    }
    let left: Vec<PathBuf> = files(&cache).into_iter().filter(|p| p.to_string_lossy().contains(".tmp-")).collect();
    assert!(left.is_empty(), "{left:?}");
    same_without_cache(&dir.0, &cache, check, "after the disk was full");
    let nowhere = vow(&dir.0, Path::new("/dev/null/none"), check);
    assert_eq!((nowhere.status, nowhere.stdout), (Some(0), want.stdout));
}

/// While processes check, a file is replaced again and again by one of two texts. Each answer has to be that for one of
/// the two, and in the end the last one counts.
#[test]
fn several_processes_and_a_file_that_changes_meanwhile() {
    let (dir, cache) = start("race");
    let mut wrong = program();
    let main = wrong.get_mut("main.vow").expect("the file");
    *main = main.replace("num.sum(5)", "num.sum(true)");
    let texts = [program(), wrong];
    let check: &[&str] = &["check", "main.vow"];
    let answers: Vec<Seen> = texts
        .iter()
        .map(|t| {
            put(&dir.0, t);
            seen(&dir.0, &cache, &["check", "main.vow", "--no-cache"])
        })
        .collect();
    assert_eq!((answers[0].0, answers[1].0), (Some(0), Some(1)));
    let done = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| {
                for _ in 0..12 {
                    let got = seen(&dir.0, &cache, check);
                    assert!(answers.contains(&got), "{got:?}");
                }
                done.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            });
        }
        scope.spawn(|| {
            for i in 0.. {
                if done.load(std::sync::atomic::Ordering::SeqCst) == 3 || i > 20_000 {
                    break;
                }
                std::fs::write(dir.path("new"), &texts[i % 2]["main.vow"]).expect("write");
                std::fs::rename(dir.path("new"), dir.path("main.vow")).expect("mv");
                std::thread::sleep(Duration::from_millis(7));
            }
        });
    });
    for (t, want) in texts.iter().zip(&answers) {
        put(&dir.0, t);
        assert_eq!(seen(&dir.0, &cache, check), *want);
        assert_eq!(seen(&dir.0, &cache, check), *want);
    }
}

/// A file means the same whatever there is beside it that it does not import: a service in another file does not change what
/// calls in it may leave out.
#[test]
fn what_a_file_does_not_import_changes_nothing_in_it() {
    let service = "service Log { put(n: i64) -> Unit = io.print_i64 }\n";
    let twice = "fn Log.twice(x: i64) -> i64 where 0 <= x { x + x }\n";
    let six = "import \"a.vow\";\nfn b.six() -> i64 { Log.twice(x = 3) }\n";
    let main = "proc main() -> i64 { io.print_i64(b.six()); 0 }\n";
    let good = |files: &[(&str, String)], edits: &[(&str, String)], what: &str| {
        let dir = TempDir::new("beside");
        let cache = dir.path("cache");
        let write = |(name, text): &(&str, String)| std::fs::write(dir.path(name), text).expect("write");
        files.iter().for_each(write);
        let check: &[&str] = &["check", "main.vow"];
        let seen = same_without_cache(&dir.0, &cache, check, what);
        assert_eq!(seen.0, Some(0), "{what}: {}", seen.2);
        for (i, e) in edits.iter().enumerate() {
            write(e);
            let seen = same_without_cache(&dir.0, &cache, check, &format!("{what}, edit {i}"));
            assert_eq!(seen.0, Some(0), "{what}, edit {i}: {}", seen.2);
        }
    };
    let others = [("a.vow", twice.to_string()), ("b.vow", six.to_string())];
    // One with an operation of the same name, whose parameters have other names.
    for (k, service) in [service, "service Log { twice(ghost T: Type, n: i64) -> i64 }\n"].into_iter().enumerate() {
        for order in [["log", "b"], ["b", "log"]] {
            let imports = order.map(|f| format!("import \"{f}.vow\";\n")).concat();
            let files = [&others[..], &[("log.vow", service.to_string()), ("main.vow", imports.clone() + main)]].concat();
            good(&files, &[("main.vow", imports + "// More.\n" + main)], &format!("service {k}, {order:?}"));
        }
    }
    let itself = format!("import \"b.vow\";\n{service}{main}");
    let files = [&others[..], &[("main.vow", itself.clone())]].concat();
    good(&files, &[("a.vow", twice.replace("x + x }", "x + x + 1 }")), ("main.vow", itself + "// More.\n")], "in the file itself");
}

#[cfg(unix)]
#[test]
fn what_comes_out_of_a_pipe_is_checked_each_time() {
    let (dir, cache) = start("pipe");
    let run = |feed: fn(std::process::ChildStdin)| {
        let mut c = Command::new(vow_bin());
        c.args(["check", "/dev/stdin"]).current_dir(&dir.0).env(vow_cli::CACHE_DIR_VAR, &cache);
        run_fed(&mut c, Duration::from_secs(60), feed).status
    };
    use std::io::Write;
    for _ in 0..2 {
        assert_eq!(run(|mut p| p.write_all(b"fn f(x: i64) -> i64 { x }\n").expect("write")), Some(0));
        assert_eq!(run(|mut p| p.write_all(b"fn f(x: i64) -> Bool { x }\n").expect("write")), Some(1));
    }
}

/// What a program says of C is in several files: the types in one, the functions in another, and in the manifest who may call C and where the
/// libraries are. A change to each of them counts.
#[test]
#[cfg_attr(windows, ignore = "programs for Windows cannot call C yet")]
fn a_program_that_calls_c() {
    let dir = TempDir::new("again-c");
    let cache = dir.path("cache");
    let pair = "extern \"C\" type app.P { p(x: c.double, y: c.double) }\n\nextern \"C\" type app.H;\n";
    let calls = "import \"pair.vow\";\n\nextern \"C\" proc app.size(p: c.in(app.P)) -> c.double = \"m\" \"hypot\";\n\n\
                 extern \"C\" proc app.both(x: c.double, n: c.out(c.int)) -> c.double = \"m\" \"frexp\";\n";
    let main = "import \"pair.vow\";\nimport \"calls.vow\";\n\nproc main() -> i64 {\n  let d = app.size(app.P.p(3.0, 4.0));\n  \
                match app.both(d) {\n    got(r, n) => if r <. 1.0 { n } else { 0 },\n  }\n}\n";
    let manifest = "package app\nversion 0.1.0\nffi\n";
    let same = |text: &str| text.to_string();
    // The file, its text, and whether the program is built then.
    let steps: Vec<(&str, String, bool)> = vec![
        ("vow.pkg", same(manifest), true),
        // In Vow the fields are the same numbers.
        ("pair.vow", pair.replace("c.double", "c.float"), true),
        ("pair.vow", pair.replace("c.double, y", "c.float, y"), true),
        ("pair.vow", same(pair), true),
        ("pair.vow", pair.replace("extern \"C\" type app.P { p(x: c.double, y: c.double) }", "type app.P { p(x: f64, y: f64) }"), false),
        ("pair.vow", same(pair), true),
        ("calls.vow", calls.replace("n: c.out(c.int)", "n: c.out(c.long)"), true),
        ("calls.vow", calls.replace("\"hypot\"", "\"cabs\""), true),
        ("vow.pkg", manifest.replace("ffi\n", ""), false),
        ("vow.pkg", format!("{manifest}link m linux \"libother.so.1\" macos \"/usr/lib/libother.dylib\"\n"), true),
        ("calls.vow", calls.replace("\"m\" \"hypot\"", "\"q\" \"hypot\""), cfg!(target_os = "macos")),
        ("vow.pkg", format!("{manifest}link q linux \"libq.so.1\" macos \"/usr/lib/libq.dylib\"\n"), true),
        ("main.vow", main.replace("3.0", "5.0"), true),
        ("calls.vow", same(calls), true),
    ];
    for (name, text) in [("pair.vow", pair), ("calls.vow", calls), ("main.vow", main)] {
        std::fs::write(dir.path(name), text).expect("write");
    }
    let mut built: Vec<Vec<u8>> = Vec::new();
    for (i, (name, text, fine)) in steps.iter().enumerate() {
        std::fs::write(dir.path(name), text).expect("write");
        let what = format!("after step {i}, {name}");
        // The second checker compares with the text what C is told, and would hide that something else is out of date.
        let alone = [&build()[..], &["--no-recheck"]].concat();
        for args in [&["check", "main.vow"][..], &["check", "main.vow", "--json"], &alone, &build(), &build()] {
            let (status, out, err, made) = same_without_cache(&dir.0, &cache, args, &what);
            // Where a library is matters only for the code.
            let needed = args[0] == "build" || *name != "calls.vow";
            assert!(!needed || (status == Some(0)) == *fine, "{what}: {args:?}\n{out}{err}");
            built.extend(made.filter(|_| status == Some(0)));
        }
    }
    built.dedup();
    assert!(built.len() >= 10, "{}: nearly every step makes another program", built.len());
}

/// What the library assumes of C for a window is listed after a change, too, when its files are not read again.
#[test]
#[cfg_attr(windows, ignore = "there are no windows of std/ui on Windows")]
fn what_a_window_assumes_of_c_is_listed_each_time() {
    let page = std::fs::read_to_string(root().join("crates/cli/tests/ui/odd.vow")).expect("the page");
    let dir = TempDir::new("again-window-c");
    let cache = dir.path("cache");
    let commands: [(&[&str], &str); 3] = [
        (&["check", "page.vow", "--window"], "assumed of C by the standard library"),
        (&["check", "page.vow", "--window", "--json"], "\"prototype\":"),
        (&["build", "page.vow", "--window", "-o", "built"], "assumed of C by the standard library"),
    ];
    for (i, (args, told)) in commands.iter().enumerate() {
        std::fs::write(dir.path("page.vow"), format!("{page}\nproc number() -> i64 {{ {i} }}\n")).expect("write");
        // The first of them fills the cache. A build says how many, which the check has compared.
        let all = if i == 1 { same_without_cache(&dir.0, &cache, args, "after a change") } else { seen(&dir.0, &cache, args) };
        assert_eq!(all.0, Some(0), "{args:?}: {}{}", all.1, all.2);
        assert!(all.1.contains(told), "{args:?}: {}", all.1);
    }
}

/// Puts `files` into `dir`, makes one change after the other, and compares all of `commands` after each. A step is a file, what
/// becomes what in it, and whether the program is good then.
fn step_by_step(tag: &str, files: &[(&str, &str)], steps: &[(&str, &str, &str, bool)], commands: &[&[&str]]) {
    let dir = TempDir::new(tag);
    let cache = dir.path("cache");
    let mut texts: BTreeMap<&str, String> = files.iter().map(|(n, t)| (*n, t.to_string())).collect();
    for (name, text) in &texts {
        std::fs::write(dir.path(name), text).expect("write");
    }
    let mut before: Option<Vec<Seen>> = None;
    for (i, (name, a, b, good)) in [("", "", "", true)].iter().chain(steps).enumerate() {
        if let Some(text) = texts.get_mut(name) {
            assert_eq!(text.matches(a).count(), 1, "step {i}: `{a}` in {name}");
            *text = text.replace(a, b);
            std::fs::write(dir.path(name), &*text).expect("write");
        }
        let what = format!("in step {i} of {tag}, {name}: {a} -> {b}");
        let mut all = Vec::new();
        for args in commands {
            let without = same_without_cache(&dir.0, &cache, args, &what);
            assert_eq!((without.0 == Some(0)), *good, "{args:?} {what}\n{}{}", without.1, without.2);
            let again = seen(&dir.0, &cache, args);
            let _ = std::fs::remove_file(dir.path("built"));
            assert!((&again.0, &again.1, &again.2) == (&without.0, &without.1, &without.2), "{args:?} again {what}: {again:?}");
            assert!(again.3 == without.3 || !good, "the file that {args:?} built again {what}");
            all.push(without);
        }
        // A step that changes nothing would show nothing.
        assert!(before.as_ref() != Some(&all) || b.contains("//"), "nothing changed {what}");
        before = Some(all);
    }
}

/// What a `derive` of the program makes of a type depends on the file with its function and on what that imports, though not a
/// letter changes in the file with the type.
#[test]
fn what_a_function_of_the_program_derives_is_up_to_date() {
    let words = "import \"std/derive.vow\";\nimport \"part.vow\";\n\nproc w.derive(ref d: derive.Data) -> derive.Made {\n  \
                 derive.Made.made(\"\", $\"fn {d.name}.size() -> i64 {{ {part.n()} }}\\n\")\n}\n";
    let files = [
        ("part.vow", "fn part.n() -> i64 { 3 }\n"),
        ("words.vow", words),
        ("types.vow", "import \"words.vow\";\n\ntype T { a(x: i64), b } derive (w)\n"),
        ("more.vow", "import \"types.vow\";\n\nfn twice() -> i64 { T.size() + T.size() }\n"),
        ("main.vow", "import \"more.vow\";\n\nproc main() { print_line(twice()); }\n"),
    ];
    let steps = [
        ("part.vow", "3", "4", true),
        ("part.vow", "fn", "// A number.\nfn", true),
        ("words.vow", "{part.n()} }}", "{part.n()} + 1 }}", true),
        // With another type or name, or one that is there twice.
        ("words.vow", "-> i64 {{", "-> Bool {{ 0 <", false),
        ("words.vow", "-> Bool {{ 0 <", "-> i64 {{", true),
        ("words.vow", ".size()", ".length()", false),
        ("words.vow", ".length()", ".size()", true),
        ("types.vow", "derive (w)\n", "derive (w)\n\nfn T.size() -> i64 { 1 }\n", false),
        ("types.vow", "\nfn T.size() -> i64 { 1 }\n", "", true),
        // An axiom of it is one of the program.
        ("words.vow", "}}\\n\"", "}}\\naxiom {d.name}.no: Eq(i64, 0, 1);\\n\"", false),
        ("words.vow", "\\naxiom {d.name}.no: Eq(i64, 0, 1);", "", true),
        ("words.vow", "import \"part.vow\";", "import \"part.vow\";\nimport \"std/fs.vow\";", true),
        ("words.vow", "proc w.derive", "proc w.other", false),
    ];
    step_by_step("again-derive", &files, &steps, &[&["check", "main.vow", "--json"], &["run", "main.vow"]]);
}

/// The same for the ones of the library: `cli`, `soa`, `row` and `api` read the types of other files.
#[test]
fn what_the_library_derives_is_up_to_date() {
    let files = [
        ("kind.vow", "import \"std/cli.vow\";\n\ntype Kind { low, high } derive (cli, show)\n"),
        ("args.vow", "import \"std/cli.vow\";\nimport \"kind.vow\";\n\n// Sorts.\ntype Args : Own { args(kind: Kind @default(Kind.low), n: i64 @default(3)) } derive (cli, free)\n"),
        ("main.vow", "import \"args.vow\";\n\nproc main() { std.print(Args.help()); }\n"),
    ];
    let steps = [
        ("kind.vow", "low, high", "low, middle, high", true),
        ("args.vow", "// Sorts.", "// Sorts all.", true),
        ("args.vow", "n: i64 @default(3)", "n: i64 @default(4)", true),
        ("kind.vow", "derive (cli, show)", "derive (show)", false),
    ];
    step_by_step("again-cli", &files, &steps, &[&["run", "main.vow"]]);
    let files = [
        ("point.vow", "import \"std/soa.vow\";\n\ntype P { p(x: i64, y: i64) } derive (soa)\n"),
        (
            "main.vow",
            "import \"point.vow\";\n\nproc main() {\n  let v = P.Soa.push(P.Soa.new(), P.p(5, 6));\n  let s = for n in v.x with s: i64 = 0 { s + n };\n  \
             P.Soa.free(v);\n  print(s);\n}\n",
        ),
    ];
    let steps = [("point.vow", "x: i64, y: i64", "y: i64, x: i64", true), ("point.vow", "y: i64, x: i64", "y: Bool, x: i64", false)];
    step_by_step("again-soa", &files, &steps, &[&["run", "main.vow"]]);
    // The type of a column comes from the functions that the type of the field has.
    let mark = "import \"std/sql.vow\";\n\ntype Mark { mark(n: i64) }\n\nfn Mark.column_integer() -> Str { \"\" }\n\n\
                fn Mark.to_value(x: Mark) -> sql.Value { sql.of_int(x.n) }\n\n\
                proc Mark.of_value(ref v: sql.Value) -> sql.As(Mark) { let n = sql.read_int(v)?; sql.As.ok(Mark.mark(n)) }\n";
    let files = [
        ("mark.vow", mark),
        ("user.vow", "import \"std/row.vow\";\nimport \"mark.vow\";\n\ntype User { user(id: i64, mark: Mark) } derive (row)\n"),
        ("main.vow", "import \"user.vow\";\n\nproc main() { std.print_line(User.columns()) }\n"),
    ];
    let steps = [
        ("mark.vow", "Mark.column_integer", "Mark.column_text", true),
        ("mark.vow", "Mark.column_text", "Mark.column_real", true),
        ("user.vow", "mark: Mark", "mark: Mark @rename(\"points\")", true),
        ("mark.vow", "Mark.column_real", "Mark.other", false),
    ];
    step_by_step("again-row", &files, &steps, &[&["run", "main.vow"]]);
    let files = [
        ("book.vow", "import \"std/json.vow\";\n\ntype Book : Own { book(id: i64, title: Str) } derive (json, free)\n"),
        (
            "shop.vow",
            "import \"std/api.vow\";\nimport \"book.vow\";\n\ntype Shop {\n  one(id: i64) @get(\"/books/{id}\", Book),\n} derive (api)\n",
        ),
        ("main.vow", "import \"shop.vow\";\n\nproc main() { let v = Shop.openapi(\"Shop\", \"1\"); std.print_line(json.to_str(v)); }\n"),
    ];
    let steps = [
        ("shop.vow", "/books/{id}", "/book/{id}", true),
        ("shop.vow", "one(id: i64) @get(\"/book/{id}\"", "one(id: i64, n: i64) @get(\"/book/{id}\"", true),
        ("book.vow", "derive (json, free)", "derive (free)", false),
    ];
    step_by_step("again-api", &files, &steps, &[&["run", "main.vow"]]);
    // A schema has the comments of the type in it.
    let files = [
        ("book.vow", "import \"std/json.vow\";\n\n// A book.\ntype Book : Own {\n  book(\n    id: i64, // Its number.\n  ),\n} derive (json, schema, free)\n"),
        ("main.vow", "import \"book.vow\";\n\nproc main() { std.print_line(json.to_str(Book.schema())); }\n"),
    ];
    let steps = [
        ("book.vow", "// A book.", "// A book of ours.", true),
        ("book.vow", "// Its number.", "// Its number here.", true),
        ("book.vow", "json, schema, free", "json, free", false),
    ];
    step_by_step("again-schema", &files, &steps, &[&["run", "main.vow"]]);
}

/// How deep a function can call itself comes from its `where` and `decreases`, also when these were checked in an earlier run. It decides how much
/// stack a program needs, and whether the program looks at the stack while it runs.
#[test]
fn the_depth_of_a_recursion_is_up_to_date() {
    let fib = "import \"std/io.vow\";\n\nfn fib(n: i64) -> i64 where n <= 25 decreases n {\n  if n < 2 { n } else { fib(n - 1) + i64.xor(fib(n - 2), n) }\n}\n";
    let main = "import \"fib.vow\";\n\nproc main() -> i64 { io.print_i64(fib(9)); 0 }\n";
    let steps = [
        ("fib.vow", "n <= 25", "n <= 24", true),
        ("main.vow", "fib(9)", "fib(8)", true),
        ("fib.vow", "n <= 24", "n <= 2400", true),
        ("fib.vow", "n <= 2400", "n <= 7", false),
        ("fib.vow", "n <= 7", "n <= 8", true),
    ];
    let commands: [&[&str]; 3] =
        [&["check", "main.vow", "--stack"], &["build", "main.vow", "-o", "built"], &["check", "main.vow", "--stack", "--most", "200000"]];
    step_by_step("again-depth", &[("fib.vow", fib), ("main.vow", main)], &steps, &commands[..2]);
    // Another program in the same cache first, then a bound that is too much for the stack that is asked for.
    let dir = TempDir::new("again-most");
    let cache = dir.path("cache");
    std::fs::write(dir.path("main.vow"), main).expect("write");
    for (bound, status) in [("25", 0), ("240000", 1), ("25", 0), ("240000", 1)] {
        std::fs::write(dir.path("fib.vow"), fib.replace("25", bound)).expect("write");
        let all = same_without_cache(&dir.0, &cache, commands[2], bound);
        assert_eq!(all.0, Some(status), "{bound}: {}{}", all.1, all.2);
    }
}

/// A call lends what the arrow of the function says, also when the function comes from an earlier run: another arrow is noticed in the files that did
/// not change, and another body of a `proc` behind the same arrow changes nothing for them.
#[test]
fn what_a_call_lends_is_up_to_date() {
    let part = "type Two : Own { two(x: Str, y: Str) }\n\n\
                fn pick(ref a: Str, ref b: Str) -> ref(a) Str { a }\n\n\
                proc hold(ref c: Str, ref d: Str) -> ref(c) Str { c }\n\n\
                fn both(ref e: Str, ref g: Str) -> ref Two { Two.two(e, g) }\n";
    let uses = "import \"part.vow\";\n\n\
                fn by_pick(p: Str, q: Str) -> i64 {\n  let x = pick(p, q);\n  Str.drop(q);\n  let n = Str.len(x);\n  Str.drop(p);\n  n\n}\n\n\
                proc by_hold(p: Str, q: Str) -> i64 {\n  let x = hold(p, q);\n  Str.drop(q);\n  let n = Str.len(x);\n  Str.drop(p);\n  n\n}\n\n\
                fn of_both(ref p: Str) -> ref Str { let t = both(p, \"none\"); t.x }\n";
    let main = "import \"uses.vow\";\n\nproc main() {\n  let s = Str.clone(\"twelve\");\n  print_line(Str.len(of_both(s)));\n  \
                print_line(by_pick(s, Str.clone(\"b\")) + by_hold(Str.clone(\"six\"), Str.clone(\"c\")));\n}\n";
    let steps = [
        // Another body, and more comes back than before.
        ("part.vow", "ref(c) Str { c }", "ref(c) Str { if Str.len(d) < 1 { c } else { \"longer\" } }", true),
        ("part.vow", "ref(a) Str { a }", "ref Str { a }", false),
        ("part.vow", "ref Str { a }", "ref(a) Str { a }", true),
        ("part.vow", "ref(a) Str { a }", "ref(b) Str { b }", false),
        ("part.vow", "ref(b) Str { b }", "ref(a) Str { \"a\" }", true),
        ("part.vow", "ref(c) Str", "ref(c, d) Str", false),
        ("part.vow", "ref(c, d) Str", "ref(c) Str", true),
        // A new value in the place of a view: nobody frees it.
        ("part.vow", "ref(a) Str { \"a\" }", "Str { Str.clone(a) }", false),
        ("part.vow", "Str { Str.clone(a) }", "ref(a) Str { a }", true),
        ("part.vow", "two(x: Str, y: Str)", "two(y: Str, x: Str)", true),
        ("part.vow", "ref Two { Two.two(e, g) }", "ref(e) Two { Two.two(e, e) }", true),
        // A part of `"none"` now, which belongs to the program.
        ("uses.vow", "both(p, \"none\")", "both(\"none\", p)", true),
    ];
    let files = [("part.vow", part), ("uses.vow", uses), ("main.vow", main)];
    step_by_step("again-lends", &files, &steps, &[&["check", "main.vow", "--json"], &["run", "main.vow"]]);
}

/// Whether a proc ends is found in its body, which those that call it do not depend on otherwise. `main.vow` never changes, or not for the
/// reason that is looked at, and what is said of it is up to date.
#[test]
fn what_ends_is_up_to_date() {
    let steps_file = "import \"std/io.vow\";

proc wait(n: i64) -> i64 { io.print_i64(n); n + 1 }

rec {
  proc even(n: i64) -> i64 ends by n { if n <= 0 { 1 } else { odd(n - 1) } }
  proc odd(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { even(n - 1) } }
  proc top(n: i64) -> i64 { wait(even(n)) }
}

rec {
  proc a(n: i64) -> i64 { b(n) }
  proc b(n: i64) -> i64 { if n == 7 { 7 } else { c(n) } }
  proc c(n: i64) -> i64 { a(n + 1) }
}
";
    let main = "import \"steps.vow\";

proc once() -> i64 ends { wait(1) }

rec {
  proc first(n: i64) -> i64 ends by n { if n <= 0 { top(3) } else { second(n - 1) } }
  proc second(n: i64) -> i64 ends by n { if n <= 0 { once() } else { first(n - 1) } }
}

proc main() -> i64 { a(1) + first(4) }
";
    let files = [("steps.vow", steps_file), ("main.vow", main)];
    let commands: [&[&str]; 4] =
        [&["check", "main.vow"], &["check", "main.vow", "--ends"], &["check", "main.vow"], &["check", "main.vow", "--ends", "--json"]];
    // A proc of the other file, alone and through a member of a group there, ends no more, and does again.
    let endless = "io.print_i64(n); loop () -> i64 forever { continue() }";
    let steps = [
        ("steps.vow", "io.print_i64(n); n + 1", endless, false),
        ("steps.vow", endless, "io.print_i64(n); n + 1", true),
        ("steps.vow", "n + 1 }", "loop () -> i64 { continue() } }", false),
        ("steps.vow", "loop () -> i64 { continue() } }", "n + 2 }", true),
        ("steps.vow", "{ wait(even(n)) }", "{ top(n) }", false),
        ("steps.vow", "{ top(n) }", "{ wait(odd(n)) }", true),
        // Only the reason is another one: the circle has two members, then three again.
        ("steps.vow", "{ c(n) }", "{ a(n) }", true),
        ("steps.vow", "else { a(n) }", "else { c(n) }", true),
        // `main` ends once `a` does.
        ("steps.vow", "{ b(n) }", "{ n }", true),
        ("steps.vow", "proc a(n: i64) -> i64 { n }", "proc a(n: i64) -> i64 { b(n) }", true),
    ];
    step_by_step("again-ends", &files, &steps, &commands);
    // Each command says its own.
    let dir = TempDir::new("again-ends-said");
    let cache = dir.path("cache");
    for (name, text) in &files {
        std::fs::write(dir.path(name), text).expect("write");
    }
    let said = |args: &[&str]| {
        let out = vow(&dir.0, &cache, args);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        out.stdout
    };
    let (plain, list) = (&["check", "main.vow"][..], &["check", "main.vow", "--ends"][..]);
    for _ in 0..2 {
        assert!(!said(plain).contains("procs end"));
        assert!(said(list).contains("it calls `b`, which calls `c`, which calls it again"), "{}", said(list));
    }
    // The error is in the file that did not change, and it is found although that comes from the cache.
    std::fs::write(dir.path("steps.vow"), steps_file.replace("io.print_i64(n); n + 1", endless)).expect("write");
    let out = vow(&dir.0, &cache, plain);
    assert!(out.status == Some(1) && out.stderr.contains("main.vow:3:27: error[E2702]"), "{}", out.stderr);
}

/// The rules of `std/order.vow` are about the whole program, so no file has their answer alone: the error is found when all files but one,
/// or all of them, come from the cache. And `--waits` says the same then.
#[test]
fn where_a_turn_goes_is_up_to_date() {
    let locks = "import \"std/order.vow\";
import \"std/chan.vow\";

proc add(ref a: order.Lock(i64, 1), n: i64) -> i64 {
  order.run(0, proc(u, turn) => order.use(turn, a, 0, proc(x, u, turn) => order.Did.did(x + n, x, turn)))
}

proc more(n: i64) -> i64 { n + 1 }
";
    let main = "import \"locks.vow\";

proc main() -> i64 {
  let a: order.Lock(i64, 1) = order.new(5);
  let b: order.Lock(i64, 1) = order.new(5);
  let r = order.run(0, proc(u, turn) => { let n = more(1); order.Back.back(n, turn) });
  let n = add(a, r);
  order.drop(a, proc(n) => Unit.unit);
  order.drop(b, proc(n) => Unit.unit);
  n
}
";
    let files = [("locks.vow", locks), ("main.vow", main)];
    let commands: [&[&str]; 5] = [
        &["check", "main.vow"],
        &["check", "main.vow", "--waits"],
        &["check", "main.vow"],
        &["check", "main.vow", "--waits", "--json"],
        &["build", "main.vow", "-o", "built", "--target", "linux-x86_64"],
    ];
    let second = "{ order.run(0, proc(u, turn) => order.Back.back(n + 1, turn)) }";
    // Only the list of `--waits` changes with it.
    let wait = "{ let ends(s, r) = chan.new(i64, 1); chan.close(s); let u = chan.recv(r); chan.drop(r); \
                match u { got(m) => m, closed => n + 3 } }";
    let steps = [
        ("locks.vow", "{ n + 1 }", wait, true),
        ("locks.vow", wait, "{ n + 1 }", true),
        // `more` is called where the thread has a turn.
        ("locks.vow", "{ n + 1 }", second, false),
        ("locks.vow", second, "{ n + 2 }", true),
        ("main.vow", "more(1)", "add(b, 1)", false),
        ("main.vow", "add(b, 1)", "more(1)", true),
        // By hand, in a proc that `main` does not call.
        ("locks.vow", "proc more", "proc mine() -> order.Turn(0) { order.Turn.turn(0) }\n\nproc more", false),
        ("locks.vow", "proc mine() -> order.Turn(0) { order.Turn.turn(0) }\n\n", "", true),
    ];
    step_by_step("again-turns", &files, &steps, &commands);
    // What an error is and where, with the files from the cache and in every run.
    let dir = TempDir::new("again-turns-said");
    let cache = dir.path("cache");
    let write = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    write("main.vow", main);
    for (text, status, code) in [(locks.to_string(), 0, ""), (locks.replace("{ n + 1 }", second), 1, "error[E2708]")] {
        write("locks.vow", &text);
        for args in [&["check", "main.vow"][..], &["check", "main.vow", "--waits"], &["check", "main.vow", "--no-recheck"]] {
            for _ in 0..2 {
                let out = vow(&dir.0, &cache, args);
                assert!(out.status == Some(status) && out.stderr.contains(code), "{args:?}: {}{}", out.stdout, out.stderr);
                assert_eq!(out.stdout.contains("in a circle"), status == 0 && args.contains(&"--waits"), "{args:?}: {}", out.stdout);
            }
        }
    }
}

/// Declarations that a `derive` of the program makes: each command says the same of them without a cache, in the first run, and when
/// another command has checked them before, as another one did for each but the first.
#[test]
fn what_a_derive_made_is_where_its_word_is() {
    let word = "import \"std/derive.vow\";\nimport \"std/order.vow\";\nimport \"std/chan.vow\";\nimport \"std/fs.vow\";\n\n\
                proc all.derive(ref d: derive.Data) -> derive.Made {\n  derive.Made.made(\"\", $\"\
                proc {d.name}.wait(r: chan.Receiver(i64)) -> i64 {{ let n = match chan.recv(r) {{ got(n) => n, closed => 0 }}; chan.drop(r); n }}\\n\
                proc {d.name}.sum(n: i64) -> i64 where 0 <= n ends by n {{ if n <= 0 {{ 0 }} else {{ 1 + {d.name}.sum(n - 1) }} }}\\n\
                proc {d.name}.spin(n: i64) -> i64 {{ loop (i: i64 = n) -> i64 {{ if i == 7 {{ break(i) }} else {{ continue(i * 3) }} }} }}\\n\
                proc {d.name}.there() -> Bool {{ fs.exists(\\\"x\\\") }}\\n\
                proc {d.name}.turn() -> i64 {{ order.run(0, proc(u, turn) => order.Back.back(1, turn)) }}\\n\")\n}\n";
    let main = "import \"word.vow\";\nimport \"std/chan.vow\";\nimport \"std/order.vow\";\n\ntype P { p(n: i64) } derive (all)\n\n\
                proc main() -> i64 {\n  let ends(s, r) = chan.new(i64, 1);\n  chan.put(s, 5);\n  chan.close(s);\n  \
                let n = P.turn();\n  let _ = P.there();\n  P.wait(r) + P.sum(100) + P.spin(7) + n\n}\n";
    let commands: [&[&str]; 7] = [
        &["check", "main.vow"],
        &["check", "main.vow", "--json"],
        &["check", "main.vow", "--waits"],
        &["check", "main.vow", "--ends"],
        &["check", "main.vow", "--stack"],
        &["check", "main.vow", "--ends", "--waits", "--stack", "--json"],
        &["build", "main.vow", "-o", "built", "--target", "linux-x86_64"],
    ];
    let inside = "order.run(0, proc(u, turn) => { let m = P.turn(); order.Back.back(m, turn) })";
    let forged = "proc {d.name}.forge() -> order.Turn(0) {{ order.Turn.turn(0) }}\\nproc {d.name}.wait";
    let steps = [
        ("main.vow", "P.turn()", inside, false),
        ("main.vow", inside, "P.turn()", true),
        ("word.vow", "proc {d.name}.wait", forged, false),
        ("word.vow", forged, "proc {d.name}.wait", true),
    ];
    step_by_step("again-made", &[("word.vow", word), ("main.vow", main)], &steps, &commands);
    // Where that is, for a person.
    let dir = TempDir::new("again-made-said");
    let cache = dir.path("cache");
    std::fs::write(dir.path("word.vow"), word).expect("write");
    std::fs::write(dir.path("main.vow"), main).expect("write");
    for more in [&["--no-cache"][..], &[], &["--json"], &[]] {
        let args = [&["check", "main.vow", "--waits", "--ends"], more].concat();
        let out = vow(&dir.0, &cache, &args);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        if !more.contains(&"--json") {
            for part in ["`P.wait` (main.vow:5:30): chan.recv", "`P.spin` (main.vow:5:30): it has a loop without a measure (main.vow:5:30)"]
            {
                assert!(out.stdout.contains(part), "{args:?}: no {part} in {}", out.stdout);
            }
        }
    }
}

/// What a program reaches is the same whether its files were checked now or in an earlier run, also for the operations that have no kind.
#[test]
fn the_effects_of_what_is_remembered_are_the_same() {
    let dir = TempDir::new("again-effects");
    let cache = dir.path("cache");
    let lib = "import \"std/process.vow\";\nimport \"std/term.vow\";\nimport \"std/net.vow\";\nimport \"std/crypto/sha2.vow\";\n\n\
               proc lib.go(on: Bool) -> Bool { on && process.is_fine(process.run(process.command(\"true\"))) }\n\n\
               proc lib.me() -> i64 { process.id() }\n\nproc lib.sum(ref s: Str) -> Str { sha2.of(256, s) }\n";
    std::fs::write(dir.path("lib.vow"), lib).expect("write");
    let mut said = Vec::new();
    for (i, body) in ["print(lib.me());", "print(lib.go(true));", "print(lib.sum(\"a\"));", "print(term.shows());"].iter().enumerate() {
        let main = format!("import \"lib.vow\";\nimport \"std/term.vow\";\n\nproc main() {{ {body} }}\n");
        std::fs::write(dir.path("main.vow"), main).expect("write");
        for args in [&["effects", "main.vow"][..], &["effects", "main.vow", "--json"]] {
            let all = seen(&dir.0, &cache, args);
            assert_eq!(all.0, Some(0), "{body}: {}{}", all.1, all.2);
            // Now all of the program is known, then nothing.
            assert_eq!(seen(&dir.0, &cache, args), all, "{args:?} once more: {body}");
            assert_eq!(
                seen(&dir.0, &dir.path(&format!("empty-{i}-{}", args.len())), args),
                all,
                "{args:?} with nothing remembered: {body}"
            );
            said.push(all.1);
        }
    }
    let starts: Vec<bool> = said.iter().map(|s| s.contains("programs")).collect();
    assert_eq!(starts, [false, false, true, true, false, false, false, false], "{said:?}");
}

/// `vow mcp` lets a program import only what is in its directory. A run that was allowed more does not answer for it, nor the other way round.
#[test]
fn what_may_be_imported_is_asked_again() {
    let dir = TempDir::new("again-only-in");
    let cache = dir.path("cache");
    let inside = dir.path("inside");
    std::fs::create_dir(&inside).expect("mkdir");
    // As `vow mcp` writes it.
    let inside = vow_cli::disk::canonicalize(&inside).expect("a path");
    std::fs::write(dir.path("lib.vow"), "fn one() -> i64 { 1 }\n").expect("write");
    std::fs::write(inside.join("main.vow"), "import \"../lib.vow\";\n\nproc main() { print(one()); }\n").expect("write");
    for args in [&["check", "main.vow"][..], &["build", "main.vow", "-o", "built"], &["check", "main.vow", "--json"]] {
        let run = |only: Option<&Path>, more: &[&str]| {
            let mut c = Command::new(vow_bin());
            c.args(args).args(more).current_dir(&inside).env(vow_cli::CACHE_DIR_VAR, &cache).env_remove(vow_cli::load::ONLY_IN_VAR);
            only.map(|d| c.env(vow_cli::load::ONLY_IN_VAR, d));
            let out = run_cmd(&mut c, Duration::from_secs(120));
            (out.status, plain(&out.stdout), plain(&out.stderr))
        };
        for _ in 0..2 {
            for (only, status) in [(None, 0), (Some(&*inside), 1), (inside.parent(), 0)] {
                let (with, without) = (run(only, &[]), run(only, &["--no-cache"]));
                assert_eq!(with, without, "{args:?} in {only:?}");
                assert_eq!(with.0, Some(status), "{args:?} in {only:?}: {}{}", with.1, with.2);
            }
        }
    }
}

/// What the `derive`s of a program may do together does not depend on what of it is known: the answers of files that did not
/// change cost the same as before.
#[test]
fn a_cache_does_not_pay_for_a_derive() {
    let words = "import \"std/derive.vow\";\n\nproc w.derive(ref d: derive.Data) -> derive.Made {\n  loop (i: i64 = 0) -> derive.Made { \
                 if 9000000 < i { break(derive.Made.made(\"\", \"\")) } else { continue(i + 1) } }\n}\n";
    let types = |n: &str| format!("import \"words.vow\";\n\ntype {n} {{ a }} derive (w)\n");
    let (a, b, c, d) = (types("A"), types("B"), types("C"), types("D"));
    let files = [
        ("words.vow", words),
        ("a.vow", &a),
        ("b.vow", &b),
        ("c.vow", &c),
        ("d.vow", &d),
        ("main.vow", "import \"a.vow\";\n\nproc main() {}\n"),
    ];
    let dir = TempDir::new("again-steps");
    let cache = dir.path("cache");
    let mut said = Vec::new();
    for (name, text) in &files {
        std::fs::write(dir.path(name), text).expect("write");
    }
    // One file more each time.
    for more in ["b", "c", "d"] {
        let main = std::fs::read_to_string(dir.path("main.vow")).expect("read");
        std::fs::write(dir.path("main.vow"), format!("import \"{more}.vow\";\n{main}")).expect("write");
        said.push(same_without_cache(&dir.0, &cache, &["check", "main.vow"], more));
    }
    let too_many = |s: &&Seen| s.0 == Some(1) && s.2.contains("have together");
    assert!(said[0].0 == Some(0) && said.iter().filter(too_many).count() > 0, "{said:?}");
}

/// All files below `dir` but for the cache, with their contents.
fn all_there(dir: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let own = files(dir).into_iter().filter(|f| !f.starts_with(dir.join("cache")));
    own.map(|f| (f.clone(), std::fs::read(&f).expect("a file"))).collect()
}

/// Each target and each option has answers of its own: whatever was asked before, the files are those of `--no-cache`.
#[test]
fn no_command_gets_the_answer_of_another() {
    let program = "import \"std/env.vow\";\n\nexport proc half(n: i64) -> i64 { if n < 2 { n } else { let q = n / 2; half(q) } }\n\n\
                   export proc main() -> i64 { half(37) }\n\nbench \"half\" { half(1000) == 1 }\n\nproc test.half() -> Bool { half(8) == 1 }\n";
    let page = std::fs::read_to_string(root().join("crates/cli/tests/ui/odd.vow")).expect("the page");
    let native = native();
    let build = |more: &[&'static str]| [&["build", "p.vow"], more].concat();
    let mut commands: Vec<Vec<&str>> = vec![
        vec!["check", "p.vow"],
        vec!["check", "p.vow", "--json"],
        vec!["check", "p.vow", "--ends"],
        vec!["check", "p.vow", "--ends", "--json"],
        vec!["check", "p.vow", "--ends", "--stack"],
        vec!["check", "p.vow", "--waits"],
        vec!["check", "p.vow", "--waits", "--json"],
        vec!["check", "p.vow", "--waits", "--stack"],
        vec!["check", "p.vow", "--waits", "--ends"],
        vec!["check", "p.vow", "--stack"],
        vec!["check", "p.vow", "--stack", "--json"],
        vec!["check", "p.vow", "--stack", "--most", "1"],
        vec!["check", "p.vow", "--stack", "--most", "1048576"],
        vec!["check", "page.vow", "--window", "--stack"],
        vec!["check", "p.vow", "--window"],
        vec!["check", "page.vow"],
        vec!["check", "page.vow", "--window"],
        vec!["lint", "p.vow"],
        vec!["doc", "p.vow"],
        vec!["effects", "p.vow"],
        vec!["test", "p.vow"],
        vec!["run", "p.vow"],
        build(&["--window"]),
        vec!["build", "page.vow", "--window", "-o", "built", "--no-opt"],
        vec!["build", "page.vow", "-o", "built", "--no-opt"],
        build(&["--emit", "obj", "-o", "built"]),
        build(&["--emit", "shared", "-o", "built"]),
        build(&["-o", "built", "--target", native]),
        build(&["-o", "built", "--target", native, "--no-opt"]),
        build(&["-o", "built", "--target", native, "--no-simd"]),
        build(&["-o", "built", "--target", "linux-x86_64"]),
        build(&["-o", "built", "--target", "linux-x86_64", "--symbols"]),
        build(&["-o", "built", "--target", "linux-x86_64", "--cpu", "avx2"]),
        build(&["-o", "built", "--target", "linux-arm64"]),
        build(&["-o", "built", "--target", "linux-arm64", "--symbols"]),
        build(&["-o", "built", "--target", "macos-arm64"]),
        build(&["-o", "built", "--target", "macos-x86_64"]),
    ];
    for more in [&[][..], &["--small"], &["--stoppable"], &["--threads"], &["--loader"], &["--threads", "--loader"], &["--no-opt"]] {
        commands.push(build(&[&["-o", "built", "--target", "wasm"], more].concat()));
    }
    // Some files beside these have the name of the output, or have it in them.
    for name in ["built", "other"] {
        commands.push(build(&["-o", name, "--target", "wasm", "--loader"]));
        commands.push(build(&["-o", name, "--target", "component"]));
        commands.push(build(&["-o", name, "--target", "component", "--small"]));
        commands.push(build(&["-o", name, "--target", "wasi"]));
        commands.push(build(&["-o", name, "--target", "wasi", "--small"]));
    }
    std::thread::scope(|scope| {
        for part in 0..3 {
            let (commands, page) = (&commands, &page);
            scope.spawn(move || {
                let dir = TempDir::new(&format!("again-options-{part}"));
                let cache = dir.path("cache");
                std::fs::write(dir.path("p.vow"), program).expect("write");
                std::fs::write(dir.path("page.vow"), page).expect("write");
                let first = all_there(&dir.0);
                let run = |args: &[&str]| {
                    let out = vow(&dir.0, &cache, args);
                    assert!(!out.timed_out, "{args:?}");
                    let all = all_there(&dir.0);
                    (out.status, plain(&out.stdout), plain(&out.stderr), all)
                };
                let clean =
                    || all_there(&dir.0).keys().filter(|f| !first.contains_key(*f)).for_each(|f| std::fs::remove_file(f).expect("rm"));
                // What a command says and makes the first time in this cache, after all that other ones left there.
                let mut said = Vec::new();
                for args in commands.iter().skip(part).step_by(3) {
                    let without = run(&[&args[..], &["--no-cache"]].concat());
                    // Another command has never `--no-cache`, and says so.
                    let without = if without.0 == Some(2) && args[0] == "effects" { None } else { Some(without) };
                    clean();
                    let new = run(args);
                    assert!(without.is_none_or(|w| w == new), "{args:?}: {:?} {}{}", new.0, new.1, new.2);
                    // With what is there still in the way.
                    assert!(run(args) == new, "{args:?} once more");
                    clean();
                    said.push((args, new));
                }
                for (args, new) in said.iter().rev() {
                    assert!(run(args) == *new, "{args:?} after all others");
                    clean();
                }
            });
        }
    });
}

/// `vow build --emit` makes two files, and both are there again.
#[test]
fn a_library_and_its_header_are_there_again() {
    let dir = TempDir::new("again-library");
    let cache = dir.path("cache");
    let text = std::fs::read_to_string(root().join("examples/library/series.vow")).expect("the example");
    let build = |kind: &str, to: &str, text: &str, more: &[&str]| {
        std::fs::write(dir.path("series.vow"), text).expect("write");
        let args = ["build", "series.vow", "--emit", kind, "-o", to, "--target", "linux-x86_64"];
        let out = vow(&dir.0, &cache, &[&args, more].concat());
        assert_eq!(out.status, Some(0), "{kind} {to}: {}", out.stderr);
        let mode = vow_cli::files::mode_of(&dir.path(to)).expect("built");
        let read = |name: &str| std::fs::read(dir.path(name)).expect("a file");
        let files = (mode, read(to), read("series.h"));
        std::fs::remove_file(dir.path(to)).expect("rm");
        std::fs::remove_file(dir.path("series.h")).expect("rm");
        (plain(&out.stdout), files)
    };
    let other = text
        .replace("export fn series.count(ref s: series.Series)", "export fn series.count(ref all: series.Series)")
        .replace("{ s.count }", "{ all.count }");
    assert_ne!(other, text);
    let mut seen = Vec::new();
    // A shared library has its own name in it.
    for (kind, to) in [("obj", "built"), ("shared", "built"), ("shared", "another.so")] {
        for text in [&text, &other, &text] {
            let all = build(kind, to, text, &["--no-cache"]);
            assert_eq!(build(kind, to, text, &[]), all, "{kind} {to}");
            assert_eq!(build(kind, to, text, &[]), all, "{kind} {to}, again");
            seen.push(all.1);
        }
    }
    let names: Vec<bool> = seen.chunks(3).map(|c| c[0] == c[2] && c[0].2 != c[1].2).collect();
    assert_eq!(names, [true; 3], "the header has the names of the parameters");
    assert!(seen[3].1 != seen[6].1);
    // A header that somebody wrote stays, also when nothing has changed.
    std::fs::write(dir.path("series.h"), "mine").expect("write");
    let out = vow(&dir.0, &cache, &["build", "series.vow", "--emit", "obj", "-o", "built", "--target", "linux-x86_64"]);
    assert_eq!(out.status, Some(2), "{}", out.stdout);
    assert_eq!(std::fs::read(dir.path("series.h")).expect("the header"), b"mine");
}
