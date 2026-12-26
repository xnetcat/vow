//! Programs for Windows (docs/internals/windows.md). What their files say is looked at on every system; that they run, on
//! Windows, where also all other tests of programs run them.

mod outside;

use std::collections::BTreeMap;
use vow_backend::Options;

/// A PE file, as the loader of Windows reads it.
struct Image<'a> {
    file: &'a [u8],
    /// Name, address, size in memory, offset and size in the file, flags.
    sections: Vec<(String, [u32; 5])>,
    directories: Vec<[u32; 2]>,
}

impl Image<'_> {
    fn u16(&self, at: usize) -> u16 {
        u16::from_le_bytes(self.file[at..at + 2].try_into().expect("2 bytes"))
    }

    fn u32(&self, at: usize) -> u32 {
        u32::from_le_bytes(self.file[at..at + 4].try_into().expect("4 bytes"))
    }

    fn u64(&self, at: usize) -> u64 {
        u64::from_le_bytes(self.file[at..at + 8].try_into().expect("8 bytes"))
    }

    fn header(&self) -> usize {
        self.u32(0x3C) as usize
    }

    fn new(file: &[u8]) -> Image<'_> {
        let mut i = Image { file, sections: Vec::new(), directories: Vec::new() };
        let h = i.header();
        assert_eq!((&file[..2], &file[h..h + 4]), (&b"MZ"[..], &b"PE\0\0"[..]));
        assert_eq!((i.u16(h + 4), i.u16(h + 24)), (0x8664, 0x20B), "x86-64, PE32+");
        let optional = h + 24;
        i.directories = (0..i.u32(optional + 108) as usize).map(|d| [0, 4].map(|k| i.u32(optional + 112 + 8 * d + k))).collect();
        let table = optional + usize::from(i.u16(h + 20));
        for k in 0..usize::from(i.u16(h + 6)) {
            let at = table + 40 * k;
            let name = String::from_utf8_lossy(&file[at..at + 8]).trim_end_matches('\0').to_string();
            i.sections.push((name, [12, 8, 20, 16, 36].map(|o| i.u32(at + o))));
        }
        i
    }

    /// The place in the file of what is loaded at `rva`.
    fn at(&self, rva: u32) -> usize {
        let of = |s: &&(String, [u32; 5])| (s.1[0]..s.1[0] + s.1[3]).contains(&rva);
        let (_, [address, _, offset, ..]) =
            self.sections.iter().find(of).unwrap_or_else(|| panic!("nothing in the file is loaded at {rva:#x}"));
        (rva - address + offset) as usize
    }

    fn section(&self, name: &str) -> [u32; 5] {
        self.sections.iter().find(|s| s.0 == name).unwrap_or_else(|| panic!("{name}")).1
    }

    fn text(&self, rva: u32) -> String {
        let at = self.at(rva);
        let size = self.file[at..].iter().position(|b| *b == 0).expect("an end");
        String::from_utf8(self.file[at..at + size].to_vec()).expect("a name")
    }

    /// The functions that it wants, by library.
    fn imports(&self) -> BTreeMap<String, Vec<String>> {
        let mut all = BTreeMap::new();
        let mut at = self.at(self.directories[1][0]);
        while self.u32(at + 12) != 0 {
            let mut names = Vec::new();
            let (mut wanted, mut place) = (self.at(self.u32(at)), self.at(self.u32(at + 16)));
            while self.u64(wanted) != 0 {
                assert_eq!(self.u64(wanted), self.u64(place), "the same twice, until it is loaded");
                names.push(self.text(self.u64(wanted) as u32 + 2));
                wanted += 8;
                place += 8;
            }
            assert!(all.insert(self.text(self.u32(at + 12)), names).is_none());
            at += 20;
        }
        all
    }

    /// The addresses of the words that move with the program.
    fn moved(&self) -> Vec<u32> {
        let [start, size] = self.directories[5];
        let (mut at, mut all) = (self.at(start), Vec::new());
        let end = at + size as usize;
        while at < end {
            let (page, block) = (self.u32(at), self.u32(at + 4) as usize);
            for k in (at + 8..at + block).step_by(2) {
                match self.u16(k) >> 12 {
                    0 => {}
                    10 => all.push(page + u32::from(self.u16(k) & 0xFFF)),
                    kind => panic!("a relocation of kind {kind}"),
                }
            }
            at += block;
        }
        all
    }
}

const PROGRAMS: [&str; 6] = [
    "examples/fib.vow",
    "examples/wc.vow",
    "examples/parallel.vow",
    "examples/echo_server.vow",
    "examples/word_index.vow",
    "examples/floats.vow",
];

fn built(path: &str, optimize: bool) -> Vec<u8> {
    let path = outside::root().join(path);
    let loaded = vow_cli::load::load(path.to_str().expect("path"), None, vow_cli::FIRST_USER_FILE).expect("read");
    let checked = vow_cli::check_loaded(vow_cli::new_checker(true, false), &loaded);
    let options = Options { optimize, ..Default::default() };
    let build =
        || vow_cli::build(&checked, vow_cli::Target::WindowsX86_64, &options).unwrap_or_else(|d| panic!("{}: {d:?}", path.display()));
    let file = build();
    assert!(file == build(), "{}: the same program gives the same file", path.display());
    file
}

#[test]
fn a_program_says_what_the_system_should_know() {
    for (path, optimize) in PROGRAMS.iter().flat_map(|p| [(p, true), (p, false)]) {
        let file = built(path, optimize);
        let i = Image::new(&file);
        let what = format!("{path}, optimised: {optimize}");
        let optional = i.header() + 24;

        // Any address, all 64 bits of it, no code in data, checked calls, and knows about terminal servers.
        assert_eq!(i.u16(optional + 70), 0x8000 | 0x4000 | 0x100 | 0x40 | 0x20, "{what}");
        assert_eq!(i.u32(i.header() + 8), 0, "{what}: no time of the build");
        for (name, [.., flags]) in &i.sections {
            assert!(flags >> 29 & 1 == 0 || flags >> 31 == 0, "{what}: {name} can be written and run");
        }

        // Only what every Windows has.
        let imports = i.imports();
        let libraries: Vec<&str> = imports.keys().map(|k| &k[..]).collect();
        let sockets = path.contains("server");
        let threads = path.contains("parallel");
        assert!(libraries.iter().all(|l| ["kernel32.dll", "ntdll.dll", "ws2_32.dll"].contains(l)), "{what}: {libraries:?}");
        assert_eq!(libraries.contains(&"ws2_32.dll"), sockets, "{what}: {libraries:?}");
        assert_eq!(imports["kernel32.dll"].iter().any(|f| f == "CreateThread"), threads, "{what}");

        // What moves is pointers in the data, and every one of them points into the program.
        let [text, text_size, ..] = i.section(".text");
        let base = i.u64(optional + 24);
        let size = i.u32(optional + 56);
        for at in i.moved() {
            assert!(!(text..text + text_size).contains(&at), "{what}: the code moves as it is");
            let to = i.u64(i.at(at));
            assert!((base..base + u64::from(size)).contains(&to), "{what}: {to:#x}");
        }

        // How to unwind: in order, no function twice, and a prologue that is inside of its function.
        let [start, bytes] = i.directories[3];
        let mut last = text;
        assert!(bytes > 12 && bytes % 12 == 0);
        for k in 0..bytes / 12 {
            let at = i.at(start + 12 * k);
            let [from, to, info] = [0, 4, 8].map(|o| i.u32(at + o));
            assert!(last <= from && from < to && to <= text + text_size, "{what}: {from:#x} to {to:#x} after {last:#x}");
            last = to;
            let info = i.at(info);
            let (version, prologue, codes) = (file[info] & 7, u32::from(file[info + 1]), usize::from(file[info + 2]));
            assert!((1..=2).contains(&version) && from + prologue <= to, "{what}");
            let mut before = prologue;
            let mut k = 0;
            while k < codes {
                let code = i.u16(info + 4 + 2 * k);
                let (offset, op) = (u32::from(code & 0xFF), code >> 8 & 15);
                assert!(offset <= before, "{what}: the last step comes first");
                before = offset;
                k += match (op, code >> 12) {
                    (0 | 2 | 3, _) => 1,
                    (1, 0) => 2,
                    (1, 1) => 3,
                    other => panic!("{what}: an unwind code {other:?}"),
                };
            }
            assert_eq!(k, codes, "{what}");
        }

        // The functions that may be called by address: the entry point is one, and they are in order.
        let config = i.at(i.directories[10][0]);
        assert_eq!(i.u32(config) as usize, 148, "{what}");
        assert_eq!(i.u16(config + 78), 0x800, "{what}: libraries come from the directory of the system");
        // Windows writes a random number there before the start, over the one that it knows. Without that it refuses the file.
        let cookie = (i.u64(config + 88) - base) as u32;
        let [data, _, ..] = i.section(".data");
        assert_eq!((cookie, i.u64(i.at(cookie))), (data, 0x2B99_2DDF_A232), "{what}");
        assert!(i.moved().contains(&(i.directories[10][0] + 88)), "{what}");
        let (table, count) = (i.u64(config + 128) - base, i.u64(config + 136) as usize);
        let table = i.at(table as u32);
        let targets: Vec<u32> = (0..count).map(|k| i.u32(table + 4 * k)).collect();
        assert!(
            targets.is_sorted_by(|a, b| a < b) && targets.iter().all(|t| t % 16 == 0 && (text..text + text_size).contains(t)),
            "{what}"
        );
        assert!(targets.contains(&i.u32(optional + 16)), "{what}");
    }
}

#[test]
fn a_program_that_calls_c_is_refused() {
    let dir = outside::Dir::new("refused");
    let main = dir.path("main.vow");
    std::fs::write(dir.path("vow.pkg"), "package t\nversion 0.1.0\nffi\n").expect("write");
    let text = "extern \"C\" proc t.abs(x: c.int) -> c.int = \"msvcrt\" \"abs\";\nproc main() -> i64 { t.abs(7) }\n";
    std::fs::write(&main, text).expect("write");
    let vow = |target: &str| {
        let mut c = std::process::Command::new(env!("CARGO_BIN_EXE_vow"));
        c.arg("build").arg(&main).args(["--target", target, "--no-cache", "-o"]).arg(dir.path("out"));
        c.output().expect("run")
    };
    let out = vow("windows-x86_64");
    let said = String::from_utf8_lossy(&out.stderr);
    assert_eq!((out.status.code(), said.matches("error[").count()), (Some(1), 1), "{said}");
    assert!(said.contains("error[E4070]: `t.abs` is a function of C, and a program for Windows cannot call C yet"), "{said}");
    assert!(!dir.path("out").exists());
}

#[cfg(windows)]
mod here {
    use super::outside::*;
    use std::io::Write;
    use std::path::Path;
    use std::process::{Command, Stdio};

    fn files(input: &str, dir: &std::path::Path) -> [String; 2] {
        let p = program("crates/cli/tests/outside/files.vow");
        [Target::Native, Target::Plain].map(|t| {
            let ran = p.run::<&str>(t, &[], input.as_bytes(), dir);
            assert_eq!(ran.status, Some(0), "{}", String::from_utf8_lossy(&ran.stderr));
            ran.text().to_string()
        })
    }

    /// Names that Windows would take for something else are files, as on every system, or are refused.
    #[test]
    fn names_of_files() {
        let dir = Dir::new("names");
        let long = "a".repeat(200);
        // The operation, its arguments, and what comes of it.
        let steps = [
            ("write %c3%bc%f0%9f%98%80 x", "ok"),
            ("read %c3%bc%f0%9f%98%80", "ok x"),
            ("write a%2etxt secret", "ok"),
            ("read a%2etxt", "ok secret"),
            ("read %2f%2f%2f%3f%2fa%2etxt", "22"),
            // Not UTF-8.
            ("write %ff x", "84"),
            ("mkdirs LONG%2fLONG%2fLONG", "ok"),
            ("write LONG%2fLONG%2fLONG%2ff deep", "ok"),
            ("read LONG%2f%2e%2fLONG%2f%2e%2e%2fLONG%2fLONG%2ff", "ok deep"),
            ("rename LONG%2fLONG%2fLONG%2ff f", "ok"),
            ("read f", "ok deep"),
            // The other separator works, too.
            ("read LONG%5c%2e%2e%5cf", "ok deep"),
            ("mkdir f", "17"),
            ("rmdir LONG", "39"),
            ("remove LONG", "21"),
            ("rmdir f", "20"),
        ];
        let mut input: String = steps.iter().map(|(s, _)| s.replace("LONG", &long) + "\n").collect();
        let mut want: String = steps.iter().map(|(_, w)| format!("{w}\n")).collect();
        let all = |name: &str| -> String { name.bytes().map(|b| format!("%{b:02x}")).collect() };
        // Names that lead somewhere else.
        let odd = [
            "a.txt.",
            "a.txt ",
            "a.txt::$DATA",
            "a.txt:b",
            "...",
            "x./a.txt",
            "nul",
            "NUL",
            "nul.txt",
            "x/Con",
            "aux .c",
            "com1",
            "LPT9.x",
            "com²",
            "conin$",
            "conout$",
            r"\\.\C:\a.txt",
            r"\\?\GLOBALROOT\a",
            r"\\.\pipe\a",
            "C:a.txt",
            r"\\?\C:",
        ];
        for name in odd.map(all) {
            for op in ["read", "write", "new", "mkdir", "remove", "stat"] {
                input += &format!("{op} {name} x\n");
                want += "22\n";
            }
        }
        // A drive is a directory that is there, and not the one of this drive in which the program is.
        for name in ["C:", "c:", "C:/", "C:/."].map(all) {
            input += &format!("mkdir {name} x\nwrite {name} x\nremove {name} x\n");
            want += "17\n21\n21\n";
        }
        for name in ["com", "com10", "nulls", "auxiliary.txt", ".a", "..a", "conin", "lpt"] {
            let name = all(name);
            input += &format!("write {name} same\nread {name}\n");
            want += "ok\nok same\n";
        }
        for got in files(&input, &dir.0) {
            assert_eq!(got, want);
            for e in std::fs::read_dir(&dir.0).expect("list") {
                // With the marker, or the path would be too long.
                let path = std::fs::canonicalize(e.expect("entry").path()).expect("the path");
                if path.is_dir() {
                    std::fs::remove_dir_all(path).expect("remove");
                } else {
                    std::fs::remove_file(path).expect("remove");
                }
            }
        }
    }

    /// Where a program runs, where links lead, and paths without links are what Rust's library says, with a `/` between the names.
    #[test]
    fn paths_without_links() {
        use std::os::windows::fs::{symlink_dir, symlink_file};
        let dir = Dir::new("paths");
        let ours = |p: &Path| {
            let p = p.to_str().expect("a text");
            let p = p.replace(r"\\?\UNC\", r"\\");
            let p = p.strip_prefix(r"\\?\").unwrap_or(&p);
            match p.strip_prefix(r"\\") {
                Some(rest) => format!(r"\\{}", rest.replace('\\', "/")),
                None => p.replace('\\', "/"),
            }
        };
        let here = std::fs::canonicalize(&dir.0).expect("a path");
        let here = std::path::PathBuf::from(ours(&here).replace('/', "\\"));
        std::fs::create_dir_all(here.join(r"a\b\c")).expect("directories");
        std::fs::create_dir_all(here.join(r"x\y")).expect("directories");
        std::fs::write(here.join(r"a\b\f"), "").expect("a file");
        symlink_dir(r"..\..\x\y", here.join(r"a\b\far")).expect("a link");
        symlink_dir(r"..\..\a\b\far", here.join(r"x\y\back")).expect("a link");
        symlink_dir(r"..\a\\b\", here.join(r"x\slash")).expect("a link");
        symlink_dir(here.join(r"a\b\..\b\c"), here.join(r"x\root")).expect("a link");
        symlink_dir(r"a\b", here.join("link")).expect("a link");
        symlink_dir(r"far\..\c", here.join(r"a\b\through")).expect("a link");
        symlink_file(r"b\f", here.join(r"a\file")).expect("a link");
        symlink_file("nowhere", here.join(r"x\none")).expect("a link");
        symlink_dir("round", here.join(r"x\round")).expect("a link");
        let made = Command::new("cmd").args(["/c", "mklink", "/J", r"x\junction", r"a\b"]).current_dir(&here).output().expect("start");
        assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
        let (full, marked) = (here.join(r"link\far"), format!(r"\\?\{}", here.join("link").display()));
        let names = [
            ".",
            "..",
            "",
            "/",
            "\\",
            "C:",
            r"C:\",
            "C:/.",
            "a/b/f",
            r"a\b\f",
            "a/b/f/",
            "a/b/f/..",
            r"a\b\far",
            "a/b/far/..",
            "a/b/far/back",
            "link",
            "link/",
            "link/..",
            r"link\c",
            r"x\slash\c",
            "x/root",
            "x/root/..",
            "x/junction/far",
            "x/junction",
            "a/file",
            "x/none",
            "x/round",
            "a/b/through",
            "missing",
            "missing/..",
            r"a\b\c\..\..\..\x",
            r"..\..\..\..\..\..\..\..\..\..\..\..\..",
            full.to_str().expect("a text"),
            &marked,
            r"\\localhost\C$\Windows",
        ];
        let p = program("crates/cli/tests/outside/paths.vow");
        for run_in in [here.clone(), here.join("x")] {
            for target in [Target::Native, Target::Plain] {
                let ran = run(p.command(target).args(names).current_dir(&run_in).env("PWD", "/"), b"");
                assert_eq!(ran.status, Some(0), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
                let got: Vec<&str> = ran.text().lines().collect();
                assert_eq!((got.len(), got[0]), (1 + 2 * names.len(), &ours(&run_in)[..]), "{target:?}");
                for (name, got) in names.iter().zip(got[1..].chunks(2)) {
                    // `C:` alone is the directory that was used last on that disk for Windows, and the disk here.
                    let full = if *name == "C:" { r"C:\".into() } else { run_in.join(name) };
                    // Windows takes `f/..` for nothing, whatever `f` is.
                    let gone = ["", "a/b/f/..", "missing/.."].contains(name);
                    let place = format!("{name:?} in {}, {target:?}: {got:?}", run_in.display());
                    match std::fs::canonicalize(&full) {
                        Ok(p) if !gone => assert_eq!(got[0], ours(&p), "{place}"),
                        _ => assert!(got[0].starts_with("error "), "{place}"),
                    }
                    match std::fs::read_link(&full) {
                        Ok(p) if !gone && !name.ends_with('/') => assert_eq!(got[1], ours(&p), "{place}"),
                        _ => assert!(got[1].starts_with("error "), "{place}"),
                    }
                }
            }
        }
    }

    /// A file that another program has open, and one that is read-only, can be replaced and removed.
    #[test]
    fn files_that_are_in_use() {
        let dir = Dir::new("in-use");
        let read_only = |name: &str| {
            std::fs::write(dir.path(name), "old").expect("write");
            let mut p = std::fs::metadata(dir.path(name)).expect("metadata").permissions();
            p.set_readonly(true);
            std::fs::set_permissions(dir.path(name), p).expect("read-only");
        };
        for _ in 0..1 {
            std::fs::write(dir.path("open"), "old").expect("write");
            let open = std::fs::File::open(dir.path("open")).expect("open");
            read_only("fixed");
            let input = "write new 1\nrename new open\nread open\nwrite fixed x\nwrite new 2\nrename new fixed\nread fixed\nremove open\nremove fixed\nlist %2e\n";
            let ran = program("crates/cli/tests/outside/files.vow").run::<&str>(Target::Native, &[], input.as_bytes(), &dir.0);
            assert_eq!(ran.text(), "ok\nok\nok 1\n13\nok\nok\nok 2\nok\nok\nok \n");
            drop(open);
        }
    }

    #[test]
    fn arguments_and_environment() {
        let dir = Dir::new("arguments");
        let args = ["", "a b", "\"", "a\"b", "\\", "a\\", "a b\\", "\\\"", "a\\\\\"b c\\\\", "ü😀", "*", "%PATH%", "^&|<>"];
        for target in [Target::Native, Target::Plain] {
            let mut c = program("crates/cli/tests/outside/environment.vow").command(target);
            c.args(args).env("Vow_Test", "dä=x").current_dir(&dir.0);
            let ran = run(&mut c, b"");
            let printed = ran.text();
            let mut lines = printed.lines();
            for a in args {
                assert_eq!(lines.next(), Some(a), "{target:?}: {printed}");
            }
        }
    }

    /// What ends a program ends it with the number that Windows has for it, and says so.
    #[test]
    fn a_stack_that_is_full() {
        let p = source("deep.vow", "proc deep(n: i64) -> i64 { let x = deep(n + 1); i64.xor(x + n, 5) }\nproc main() -> i64 { deep(0) }\n");
        let dir = Dir::new("deep");
        for target in [Target::Native, Target::Plain] {
            let ran = p.run::<&str>(target, &[], b"", &dir.0);
            assert_eq!(ran.status.map(|s| s as u32), Some(0xC000_00FD), "{target:?}");
            assert_eq!(String::from_utf8_lossy(&ran.stderr), "stack overflow: the recursion is too deep\n", "{target:?}");
        }
    }

    /// `vow run` gives the program its streams, its arguments and its status, and leaves no file behind.
    #[test]
    fn vow_run() {
        let dir = Dir::new("run");
        let temp = dir.path("temp");
        std::fs::create_dir(&temp).expect("directory");
        let wc = root().join("examples/wc.vow");
        let mut child = Command::new(env!("CARGO_BIN_EXE_vow"))
            .args(["run", "--no-recheck"])
            .arg(&wc)
            .current_dir(&dir.0)
            .env("TEMP", &temp)
            .env("TMP", &temp)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("start");
        child.stdin.take().expect("stdin").write_all(b"one two\n").expect("write");
        let out = child.wait_with_output().expect("wait");
        assert_eq!((out.status.code(), &out.stdout[..]), (Some(0), &b"1 2 8\n"[..]));
        assert_eq!(std::fs::read_dir(&temp).expect("list").count(), 0);
    }
}
