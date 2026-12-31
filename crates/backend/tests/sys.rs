//! The operations of the outside world: that both ways to native code agree with the
//! interpreter's world and with Linux, that output held back is never lost, late or out of
//! order, that no operation touches memory outside the program's, and that `validate`
//! rejects what the table does not allow.

mod common;
use common::*;
use std::fmt::Write as _;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use vow_backend::{Event, World};

/// Where a test program keeps text and buffers; the rest of the first page.
const TEXT: i64 = 4096;
const BUF: i64 = 16384;

/// Builds straight-line programs: steps run in order.
#[derive(Default)]
struct Steps {
    steps: Vec<Expr>,
    text: i64,
}

impl Steps {
    fn new() -> Steps {
        Steps { steps: Vec::new(), text: TEXT }
    }

    /// Stores bytes at an address of their own, which it returns.
    fn bytes(&mut self, bytes: &[u8]) -> i64 {
        let at = self.text;
        self.text += (bytes.len() as i64 + 8) & !7;
        assert!(self.text <= BUF);
        for (i, chunk) in bytes.chunks(8).enumerate() {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.push(store64(int(at + 8 * i as i64), int(i64::from_le_bytes(word))));
        }
        at
    }

    fn text(&mut self, s: &str) -> i64 {
        self.bytes(format!("{}\0", s).as_bytes())
    }

    /// A step without a result.
    fn push(&mut self, e: Expr) {
        self.steps.push(e);
    }

    /// Performs an operation and prints its result.
    fn sys(&mut self, op: SysOp, args: &[i64]) {
        self.push(print(sys(op, args.iter().map(|a| int(*a)).collect())));
    }

    /// Performs an operation without looking at its result.
    fn quietly(&mut self, op: SysOp, args: &[i64]) -> &mut Self {
        self.push(sys(op, args.iter().map(|a| int(*a)).collect()));
        self
    }

    fn say(&mut self, s: &str) {
        let at = self.bytes(s.as_bytes());
        self.push(print_bytes(int(at), int(s.len() as i64)));
    }

    fn program(self, last: Expr) -> Program {
        main_only(|fb| {
            self.steps.into_iter().rev().fold(last, |rest, e| {
                let ty = if matches!(e, Expr::Prim { op: PrimOp::Sys(_) | PrimOp::MemGrow, .. }) { Ty::I64 } else { Ty::Unit };
                let local = fb.fresh(ty);
                Expr::Let { local, val: Box::new(e), body: Box::new(rest) }
            })
        })
    }
}

/// An executable that is removed at the end.
struct Program_(PathBuf);

impl Drop for Program_ {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn install(p: &Program, mode: (bool, bool)) -> Program_ {
    let path = scratch_path("sys", "elf");
    write_executable(&path, &emit_native(p, mode).expect("emit"));
    Program_(path)
}

/// `spawn`, again while another thread's fork still has the file open for writing.
fn spawn(c: &mut Command) -> Child {
    for _ in 0..200 {
        match c.spawn() {
            Err(e) if e.raw_os_error() == Some(26) => std::thread::sleep(std::time::Duration::from_millis(10)),
            other => return other.expect("spawn"),
        }
    }
    panic!("the executable stays busy");
}

fn output(c: &mut Command) -> Output {
    c.stdout(Stdio::piped()).stderr(Stdio::piped());
    for _ in 0..200 {
        let got = spawn(c).wait_with_output().expect("wait");
        // How a shell says that the executable is busy, as in `spawn`.
        if ended(got.status).0 != Some(126) {
            return got;
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    panic!("the executable stays busy");
}

/// The command that runs `program` with no handles but the standard ones. Without this, one that uses handles by their number may read
/// what another test prints: macOS has no way to open a pipe that is closed in new programs from the start, so one that is started at
/// that moment by another thread gets it.
fn with_own_handles(program: &Path) -> Command {
    if !cfg!(target_os = "macos") {
        return common::program(program);
    }
    let mut c = Command::new("/bin/sh");
    c.arg("-c").arg("exec 3>&- 4>&- 5>&- 6>&- 7>&- 8>&- 9>&-; exec \"$0\"").arg(program);
    common::ends_alone(&mut c, 2 * common::RUN_LIMIT);
    c
}

fn interp(p: &Program, setup: impl FnOnce(&mut World)) -> (Vec<u8>, Exit, u64) {
    let mut it = Interpreter::new(p).expect("valid");
    it.set_fuel(FUEL);
    setup(it.world_mut());
    let exit = it.run_main().expect("runs");
    let n = it.world().operations();
    (it.take_output(), exit, n)
}

fn temp_dir() -> PathBuf {
    let dir = scratch_path("dir", "d");
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

// ---------------------------------------------------------------------------------------
// Files: the world in memory behaves as Linux does

/// Every path below `dir` with its kind and contents.
fn tree(dir: &Path) -> Vec<(String, Option<Vec<u8>>)> {
    fn walk(at: &Path, name: &str, out: &mut Vec<(String, Option<Vec<u8>>)>) {
        for e in std::fs::read_dir(at).expect("read_dir") {
            let e = e.expect("entry");
            let path = format!("{}/{}", name, e.file_name().to_string_lossy());
            if e.file_type().expect("type").is_dir() {
                out.push((path.clone(), None));
                walk(&e.path(), &path, out);
            } else {
                out.push((path, Some(std::fs::read(e.path()).expect("read"))));
            }
        }
    }
    let mut out = Vec::new();
    walk(dir, "", &mut out);
    out.sort();
    out
}

/// A random sequence of operations on files with few names, so that they collide.
fn file_operations(rng: &mut Rng) -> Program {
    let mut s = Steps::new();
    let names = ["a", "b", "d", "d/a", "d/e", "d/e/x", "a/x", ".", "d/", "", "d/../b", "./a", "b/", "nowhere/x"];
    let at: Vec<i64> = names.iter().map(|n| s.text(n)).collect();
    let words = s.bytes(b"The quick brown fox jumps over the lazy dog.");
    // The kind of file a `struct stat` describes.
    let kind = |at: i64| prim(PrimOp::And, vec![load64(int(at + 24)), int(0o170_000)]);
    for _ in 0..30 {
        let name = at[rng.below(at.len())];
        // Handles 3 to 6: some open, some not.
        let h = 3 + rng.below(4) as i64;
        let n = rng.below(40) as i64;
        match rng.below(19) {
            0..=3 => {
                let flags = [0, 0, 1 | 0o100, 2 | 0o100, 1 | 0o100 | 0o1000, 1 | 0o2000 | 0o100, 2, 1 | 0o100 | 0o200, 0o200_000];
                s.sys(SysOp::Open, &[name, flags[rng.below(flags.len())] | 0o2_000_000, 0o644]);
            }
            4 | 5 => {
                s.sys(SysOp::Read, &[h, BUF, n]);
                s.push(print_bytes(int(BUF), int(40)));
            }
            6..=8 => s.sys(SysOp::Write, &[h, words + rng.below(4) as i64, n]),
            9 => s.sys(SysOp::Close, &[h]),
            10 => {
                // The position in a directory is the file system's own business.
                s.quietly(SysOp::Fstat, &[h, BUF + 64]);
                let to = sys(SysOp::Lseek, vec![int(h), int(rng.below(60) as i64 - 10), int([0, 1, 2, 9][rng.below(4)])]);
                s.push(if_(eq(kind(BUF + 64), int(0o100_000)), print(to), Expr::Unit, Ty::Unit));
            }
            11 => s.sys(SysOp::Mkdir, &[name, 0o755]),
            12 => s.sys(if rng.chance(50) { SysOp::Rmdir } else { SysOp::Unlink }, &[name]),
            13 => s.sys(SysOp::Rename, &[name, at[rng.below(at.len())]]),
            14 => {
                s.quietly(SysOp::Stat, &[at[0], BUF + 64]);
                s.sys([SysOp::Stat, SysOp::Lstat][rng.below(2)], &[name, BUF + 64]);
                // The kind of file; for a file, its size.
                s.push(print(kind(BUF + 64)));
                s.push(if_(eq(kind(BUF + 64), int(0o100_000)), print(load64(int(BUF + 64 + 48))), Expr::Unit, Ty::Unit));
            }
            // Only files: the world has no permissions of directories, and they say nothing about a stream. The program has to
            // be able to open the file again, and a write takes the higher bits away. Windows keeps only whether the owner may write.
            15 | 16 => {
                s.quietly(SysOp::Fstat, &[h, BUF + 64]);
                let set = match rng.below(3) {
                    0 => sys(SysOp::Fchown, vec![int(h), int(-1), int(-1)]),
                    _ => sys(SysOp::Fchmod, vec![int(h), int(0o600 | rng.below(0o100) as i64)]),
                };
                s.push(if_(eq(kind(BUF + 64), int(0o100_000)), print(set), Expr::Unit, Ty::Unit));
                s.quietly(SysOp::Fstat, &[h, BUF + 64]);
                let mode = prim(PrimOp::And, vec![load64(int(BUF + 64 + 24)), int(if cfg!(windows) { 0o600 } else { 0o7777 })]);
                s.push(if_(eq(kind(BUF + 64), int(0o100_000)), print(mode), Expr::Unit, Ty::Unit));
            }
            18 => s.sys(SysOp::Truncate, &[h, rng.below(60) as i64 - 10]),
            _ => s.sys(SysOp::Dup, &[h, 1030, 3]),
        }
    }
    s.program(int(0))
}

#[test]
fn files_in_the_world_and_on_linux_agree() {
    let seeds: Vec<u64> = (0..150).collect();
    parallel(&seeds, |seed| {
        let p = file_operations(&mut Rng(*seed));
        let mut it = Interpreter::new(&p).unwrap_or_else(|e| panic!("seed {}: {}", seed, e));
        it.run_main().unwrap_or_else(|e| panic!("seed {}: {}", seed, e));
        for mode in NATIVE_MODES {
            let dir = temp_dir();
            let installed = install(&p, mode);
            let got = output(with_own_handles(&installed.0).current_dir(&dir));
            let files = tree(&dir);
            std::fs::remove_dir_all(&dir).expect("remove temp dir");
            let show = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
            assert_eq!(show(&got.stdout), show(it.output()), "seed {} {:?}: {:?} {}", seed, mode, got.status, show(&got.stderr));
            assert!(got.status.success(), "seed {} {:?}: {:?}", seed, mode, got.status);
            for (path, contents) in &files {
                match contents {
                    Some(c) => assert_eq!(it.world().file(path), Some(&c[..]), "seed {}: {}", seed, path),
                    None => assert!(it.world().is_dir(path), "seed {}: {}", seed, path),
                }
            }
        }
    });
}

/// The same for names in two directories that are open.
#[test]
fn names_in_an_open_directory_agree() {
    let some = |rng: &mut Rng| {
        let mut s = Steps::new();
        let names = ["a", "b", "e", "x", "nowhere"].map(|n| s.text(n));
        let [here, d, inside, was, new] = [".", "d", "e/z", "was", "new"].map(|n| s.text(n));
        s.quietly(SysOp::Mkdir, &[d, 0o755]);
        for dir in [here, d] {
            s.sys(SysOp::Open, &[dir, 0o2_200_000, 0]); // 3 and 4
        }
        s.sys(SysOp::OpenAt, &[3, here, 0o2_600_000, 0]); // 5: once more
        s.sys(SysOp::Close, &[5]);
        for _ in 0..40 {
            let dir = 3 + rng.below(2) as i64;
            let (name, other) = (names[rng.below(5)], names[rng.below(5)]);
            match rng.below(10) {
                0..=2 => {
                    let flags = [0, 1, 0o101, 0o301, 0o1001, 0o200_000];
                    s.sys(SysOp::OpenAt, &[dir, name, flags[rng.below(6)] | 0o2_400_000, 0o644]);
                    s.sys(SysOp::Write, &[5, name, 1 + rng.below(3) as i64]);
                    s.sys(SysOp::Close, &[5]);
                }
                3 => s.sys(SysOp::MkdirAt, &[dir, name, 0o755]),
                4 => s.sys(SysOp::UnlinkAt, &[dir, name, 512 * rng.below(2) as i64]),
                5 | 6 => s.sys(SysOp::RenameAt, &[dir, name, 3 + rng.below(2) as i64, other, rng.below(2) as i64]),
                // What is in a directory keeps it from being removed or replaced.
                7 => s.sys(SysOp::Mkdir, &[inside, 0o755]),
                // There is no link here: what there is, is none.
                8 => s.sys(SysOp::ReadlinkAt, &[dir, name, BUF, 256]),
                _ => {
                    s.push(prim(PrimOp::Store64, vec![int(BUF + 24), int(0)]));
                    s.sys(SysOp::StatAt, &[dir, name, BUF, 256]);
                    s.push(print(prim(PrimOp::And, vec![load64(int(BUF + 24)), int(0o170_000)])));
                }
            }
        }
        // `d` is open: it is the same directory under another name, and one that is made in its place is not.
        s.sys(SysOp::RenameAt, &[3, d, 3, was, 1]);
        s.sys(SysOp::MkdirAt, &[3, d, 0o755]);
        s.sys(SysOp::MkdirAt, &[4, new, 0o755]);
        s.sys(SysOp::UnlinkAt, &[3, d, 512]);
        s.sys(SysOp::RenameAt, &[4, new, 4, new, 1]);
        s.sys(SysOp::RenameAt, &[4, new, 3, new, 1]);
        s.sys(SysOp::RenameAt, &[4, new, 4, new, 1]);
        // The directory itself is there, is no file, and has no name that could go. macOS has other errors for it.
        if !cfg!(target_os = "macos") {
            s.sys(SysOp::MkdirAt, &[3, here, 0o755]);
            s.sys(SysOp::OpenAt, &[3, here, 0o2_400_301, 0o644]);
            s.sys(SysOp::UnlinkAt, &[3, here, 0]);
            s.sys(SysOp::UnlinkAt, &[3, here, 512]);
            s.sys(SysOp::RenameAt, &[3, here, 3, names[0], 0]);
        }
        // A file is no directory, a number that is not open none, and a name has to be one.
        let empty = s.text("");
        s.sys(SysOp::OpenAt, &[0, empty, 0, 0]);
        s.sys(SysOp::OpenAt, &[77, d, 0, 0]);
        s.sys(SysOp::OpenAt, &[1, d, 0, 0]);
        s.sys(SysOp::ReadlinkAt, &[77, d, BUF, 256]);
        // Of a name that is there: macOS looks for the name before it looks at the size.
        s.sys(SysOp::ReadlinkAt, &[3, here, BUF, 0]);
        s.program(int(0))
    };
    let seeds: Vec<u64> = (0..100).collect();
    parallel(&seeds, |seed| {
        let p = some(&mut Rng(*seed));
        let mut it = Interpreter::new(&p).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
        it.run_main().unwrap_or_else(|e| panic!("seed {seed}: {e}"));
        for mode in NATIVE_MODES {
            let dir = temp_dir();
            let installed = install(&p, mode);
            let got = output(with_own_handles(&installed.0).current_dir(&dir));
            let files = tree(&dir);
            std::fs::remove_dir_all(&dir).expect("remove temp dir");
            assert_eq!(
                String::from_utf8_lossy(&got.stdout),
                String::from_utf8_lossy(it.output()),
                "seed {seed} {mode:?}: {:?}",
                got.status
            );
            for (path, contents) in &files {
                match contents {
                    Some(c) => assert_eq!(it.world().file(path), Some(&c[..]), "seed {seed}: {path}"),
                    None => assert!(it.world().is_dir(path), "seed {seed}: {path}"),
                }
            }
        }
    });
}

/// Random locks by two handles of one file: what each operation says, and which lock is found, with every way to name the bytes.
#[cfg(target_os = "linux")]
#[test]
fn locks_in_the_world_and_on_linux_agree() {
    let locks = |rng: &mut Rng| {
        let mut s = Steps::new();
        let name = s.text("f");
        let words = s.bytes(b"some words");
        s.sys(SysOp::Open, &[name, 0o102, 0o644]);
        s.sys(SysOp::Open, &[name, [0, 2][rng.below(2)], 0]);
        s.sys(SysOp::Write, &[3, words, 10]);
        for _ in 0..60 {
            let h = 3 + rng.below(2) as i64;
            let odd = rng.chance(10);
            let find = rng.chance(40);
            let kind = if odd { [3, 8, 65535][rng.below(3)] } else { rng.below(if find { 2 } else { 3 }) as i64 };
            let whence = if rng.chance(5) { 7 } else { [0, 0, 0, 1, 2][rng.below(5)] };
            let far = [i64::MAX, i64::MAX - 1, i64::MAX - 5, i64::MIN, -11, -10, -1];
            let start = if rng.chance(15) { far[rng.below(far.len())] } else { rng.below(14) as i64 };
            // Of two locks that are in the way, each side may find another one, so one byte is asked for.
            let len = if find { 1 } else { [0, 1, 2, 3, 5, 9, -1, -2, i64::MAX, i64::MIN][rng.below(10)] };
            let pid = i64::from(rng.chance(4));
            for (i, word) in [kind | whence << 16, start, len, pid].into_iter().enumerate() {
                s.push(store64(int(BUF + 8 * i as i64), int(word)));
            }
            s.sys(if find { SysOp::FindLock } else { SysOp::Lock }, &[h, if find { 36 } else { 37 }, BUF]);
            (0..4).for_each(|i| s.push(print(load64(int(BUF + 8 * i)))));
            if rng.chance(3) {
                // Every lock of a handle goes with it.
                s.sys(SysOp::Close, &[4]);
                s.sys(SysOp::Open, &[name, 2, 0]);
            }
        }
        s.program(int(0))
    };
    let seeds: Vec<u64> = (0..1000).collect();
    parallel(&seeds, |seed| {
        let p = locks(&mut Rng(*seed));
        let (said, ..) = interp(&p, |_| {});
        let dir = temp_dir();
        let got = output(program(&install(&p, NATIVE_MODES[*seed as usize % NATIVE_MODES.len()]).0).current_dir(&dir));
        std::fs::remove_dir_all(&dir).expect("remove temp dir");
        let (want, got) = (String::from_utf8_lossy(&got.stdout).into_owned(), String::from_utf8_lossy(&said).into_owned());
        let line = want.lines().zip(got.lines()).position(|(a, b)| a != b);
        assert!(want == got, "seed {seed}, line {line:?}: {:?}", line.map(|i| (want.lines().nth(i), got.lines().nth(i))));
    });
}

/// Operations on names of every kind: files, directories, nothing, and those with a slash or
/// dots at the end. What a system says about them differs more than anything else, so each
/// answer is compared, and each operation has files of its own.
#[test]
fn every_kind_of_name_gives_the_same_answer() {
    let names = [
        "a", "a/", "a/.", "a/..", "a/x", "b", "b/", "b/.", "b/..", "b/x", "d", "d/", "d/.", "d/..", "d/a", "d/a/", "d/b", "d/b/", "d/e",
        "d/e/", "d/e/.", "d/e/..", "d/e/x", "d/../a", "d/../b", "d//e", "", "/", "//", ".", "./", "..", "a/L", "b/L", "d/L", "d/L/",
        "d/L/x",
    ];
    // Longer than the name of a file can be.
    let long = "n".repeat(256);
    // Reading, writing and both; with O_CREAT, O_EXCL, O_TRUNC, O_APPEND, O_DIRECTORY.
    let flags = [0, 1, 2, 0o100, 0o101, 0o102, 0o300, 0o301, 0o1000, 0o1001, 0o1101, 0o2001, 0o2101, 0o200_000, 0o200_001];
    // What it is, the operation with a value, and its one or two names.
    type Work = (String, SysOp, i64, Vec<&'static str>);
    let mut work: Vec<Work> = Vec::new();
    // Between two file systems, Linux says only that.
    #[cfg(unix)]
    let device = |path: &Path| std::os::unix::fs::MetadataExt::dev(&std::fs::metadata(path).expect("metadata"));
    // There, `/` is the root of the disk that the program is on.
    #[cfg(windows)]
    let device = |_: &Path| 0;
    let here = temp_dir();
    let elsewhere = device(&here) != device(Path::new("/"));
    std::fs::remove_dir(&here).expect("remove temp dir");
    let far = |name: &str| elsewhere && name.starts_with('/');
    // Of a file with a slash that would replace the directory it is in, newer kernels say that
    // the directory is not empty, and older ones that the file is no directory.
    let two_answers =
        |from: &str, to: &str| from.starts_with("d/a") && matches!(to, "d" | "d/") && (from.ends_with('/') || to.ends_with('/'));
    for (kind, name) in names.iter().enumerate() {
        let one = |op, value| (format!("{op:?} {value:o} {name:?}"), op, value, vec![*name]);
        work.extend(flags.iter().map(|f| one(SysOp::Open, *f)));
        work.extend([SysOp::Mkdir, SysOp::Rmdir, SysOp::Unlink, SysOp::Stat, SysOp::Lstat, SysOp::Readlink].map(|op| one(op, kind as i64)));
        work.extend(
            names
                .iter()
                .filter(|to| far(name) == far(to) && !two_answers(name, to))
                .map(|to| (format!("Rename {name:?} {to:?}"), SysOp::Rename, 0, vec![*name, *to])),
        );
    }
    let (long_names, others): (Vec<Work>, Vec<Work>) = work.into_iter().partition(|(.., names)| names.iter().any(|n| n.contains('L')));
    let parts: Vec<&[_]> = others.chunks(64).chain(long_names.chunks(16)).collect();
    let different = parallel(&parts, |part| {
        let mut s = Steps::new();
        for (i, (_, op, value, names)) in part.iter().enumerate() {
            let (op, value) = (*op, *value);
            let root = format!("k{i}");
            // Some names are the same for all.
            let own =
                |name: &str| if name.starts_with(['a', 'b', 'd']) { format!("{root}/{}", name.replace('L', &long)) } else { name.into() };
            let at = |s: &mut Steps, name: &str| s.text(&own(name));
            for dir in ["", "/d", "/d/e"] {
                let dir = s.text(&format!("{root}{dir}"));
                s.quietly(SysOp::Mkdir, &[dir, 0o755]);
            }
            for file in ["a", "d/a"] {
                let file = at(&mut s, file);
                s.push(sys(SysOp::Close, vec![sys(SysOp::Open, vec![int(file), int(0o101), int(0o644)])]));
            }
            let first = at(&mut s, names[0]);
            match op {
                // The handle itself says nothing, but a write says what it is for.
                SysOp::Open => {
                    let opened = sys(op, vec![int(first), int(value), int(0o644)]);
                    let write = sys(SysOp::Write, vec![int(3), int(first), int(1)]);
                    let read = sys(SysOp::Read, vec![int(3), int(BUF), int(1)]);
                    s.push(print(opened));
                    s.push(print(write));
                    s.push(print(read));
                    s.quietly(SysOp::Close, &[3]);
                }
                SysOp::Mkdir => s.sys(op, &[first, 0o755]),
                SysOp::Rename => {
                    let second = at(&mut s, names[1]);
                    s.sys(op, &[first, second]);
                }
                SysOp::Stat | SysOp::Lstat => s.sys(op, &[first, BUF]),
                SysOp::Readlink => s.sys(op, &[first, BUF, 64]),
                _ => s.sys(op, &[first]),
            }
        }
        let p = s.program(int(0));
        let mut it = Interpreter::new(&p).expect("valid");
        it.run_main().expect("runs");
        let mut different = Vec::new();
        for mode in NATIVE_MODES {
            let dir = temp_dir();
            let installed = install(&p, mode);
            let got = output(with_own_handles(&installed.0).current_dir(&dir));
            let files = tree(&dir);
            std::fs::remove_dir_all(&dir).expect("remove temp dir");
            assert!(got.status.success(), "{:?}", got.status);
            let (got, want) = (String::from_utf8_lossy(&got.stdout).into_owned(), String::from_utf8_lossy(it.output()).into_owned());
            let (mut got, mut want) = (got.lines(), want.lines());
            for (what, op, ..) in *part {
                let n = if *op == SysOp::Open { 3 } else { 1 };
                let (got, want): (Vec<_>, Vec<_>) = (got.by_ref().take(n).collect(), want.by_ref().take(n).collect());
                if got != want {
                    different.push(format!("{what} {mode:?}: {got:?}, not {want:?}"));
                }
            }
            for (path, contents) in &files {
                let same = match contents {
                    Some(c) => it.world().file(path) == Some(&c[..]),
                    None => it.world().is_dir(path),
                };
                if !same {
                    let (what, ..) = &part[path[2..].split('/').next().map_or(0, |k| k.parse().expect("a number"))];
                    different.push(format!("{what} {mode:?}: {path} is there"));
                }
            }
        }
        different
    });
    let different = different.concat();
    assert!(different.is_empty(), "{} differences:\n{}", different.len(), different.join("\n"));
}

#[test]
fn directories_list_their_entries_in_every_buffer_size() {
    // Reads a directory with 60 names through a buffer of 280 bytes and prints the names.
    let mut b = ProgramBuilder::new();
    // name(at): prints the bytes up to a zero byte, and a newline.
    let name = b.declare("name", &[Ty::I64], Ty::Unit);
    b.define(name, |fb, a| {
        let more = fb.seq(print_bytes(a[0].clone(), int(1)), call(name, vec![add(a[0].clone(), int(1))]));
        if_(eq(load8(a[0].clone()), int(0)), print_bytes(int(TEXT + 8), int(1)), more, Ty::Unit)
    });
    let show = b.declare("show", &[Ty::I64, Ty::I64], Ty::Unit);
    b.define(show, |fb, a| {
        // show(at, end): prints the name of each entry.
        let size = prim(PrimOp::And, vec![load64(add(a[0].clone(), int(16))), int(0xFFFF)]);
        let body = fb.let_(Ty::I64, size, |fb, size| {
            fb.seq(call(name, vec![add(a[0].clone(), int(19))]), call(show, vec![add(a[0].clone(), size), a[1].clone()]))
        });
        if_(lt(a[0].clone(), a[1].clone()), body, Expr::Unit, Ty::Unit)
    });
    let list = b.declare("list", &[Ty::I64], Ty::I64);
    b.define(list, |fb, a| {
        fb.let_(Ty::I64, sys(SysOp::Getdents, vec![a[0].clone(), int(BUF), int(280)]), |fb, n| {
            let more = fb.seq(call(show, vec![int(BUF), add(int(BUF), n.clone())]), call(list, vec![a[0].clone()]));
            if_(lt(int(0), n.clone()), more, n, Ty::I64)
        })
    });
    let main = b.func("main", &[], Ty::I64, |fb, _| {
        let list = call(list, vec![sys(SysOp::Open, vec![int(TEXT), int(0o200_000), int(0)])]);
        let list = fb.seq(store8(int(TEXT + 8), int(i64::from(b'\n'))), list);
        fb.seq(store64(int(TEXT), int(i64::from(b'.'))), list)
    });
    let p = b.finish(main);
    let names: Vec<String> = (0..60).map(|i| format!("file-{}{}", i, "x".repeat(i))).collect();
    let mut want: Vec<String> = names.iter().cloned().chain([".".into(), "..".into()]).collect();
    want.sort();
    let sorted = |out: &[u8]| {
        let mut got: Vec<String> =
            out.split(|b| *b == b'\n').filter(|n| !n.is_empty()).map(|n| String::from_utf8_lossy(n).into_owned()).collect();
        got.sort();
        got
    };
    let (out, exit, _) = interp(&p, |w| {
        w.set_args(&[]);
        for n in &names {
            w.add_file(&format!("/here/{}", n), "");
        }
        // The world's working directory is its root, which has directories of its own.
    });
    assert_eq!(exit, Exit::Return(0));
    assert_eq!(sorted(&out), [".", "..", "here", "proc"]);
    let dir = temp_dir();
    names.iter().for_each(|n| std::fs::write(dir.join(n), "").expect("write"));
    for mode in NATIVE_MODES {
        let got = output(with_own_handles(&install(&p, mode).0).current_dir(&dir));
        assert_eq!((ended(got.status).0, sorted(&got.stdout)), (Some(0), want.clone()));
    }
    std::fs::remove_dir_all(&dir).expect("remove");
}

// ---------------------------------------------------------------------------------------
// Sockets

/// A listener on a loopback address prints its port, takes one connection, and echoes one
/// message; then nothing more comes, so a time limit passes.
#[test]
fn a_connection_works_in_the_world_and_on_linux() {
    let mut s = Steps::new();
    // sockaddr_in { AF_INET, port 0, 127.0.0.1 }
    let address = s.bytes(&[2, 0, 0, 0, 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]);
    let length = s.bytes(&28u32.to_le_bytes());
    let time = s.bytes(&[1i64.to_le_bytes(), 0i64.to_le_bytes()].concat());
    s.sys(SysOp::Socket, &[2, 1 | 0o2_000_000, 0]);
    s.sys(SysOp::Bind, &[3, address, 16]);
    s.sys(SysOp::Listen, &[3, 16]);
    s.sys(SysOp::Getsockname, &[3, BUF, length]);
    s.push(print(load64(int(length)))); // 16
    let byte = |at: i64| load8(int(BUF + at));
    s.say("port ");
    s.push(print(add(mul(byte(2), int(256)), byte(3))));
    s.sys(SysOp::Accept, &[3, 0, 0, 0o2_000_000]);
    s.sys(SysOp::Getpeername, &[4, BUF + 64, length]);
    s.push(print(load8(int(BUF + 64))));
    s.sys(SysOp::Setsockopt, &[4, 1, 20, time, 16]); // SO_RCVTIMEO: one second
                                                     // Windows has no signals, so nothing asks for the limits there.
    if !cfg!(windows) {
        s.sys(SysOp::Getsockopt, &[4, 1, 20, BUF + 64, length]);
        s.push(print(load64(int(BUF + 64)))); // the second
        s.sys(SysOp::Getsockopt, &[4, 1, 21, BUF + 64, length]);
        s.push(print(load64(int(BUF + 64)))); // no limit for writing
    }
    s.sys(SysOp::Read, &[4, BUF, 100]);
    s.push(print(sys(SysOp::Write, vec![int(4), int(BUF), int(5)])));
    s.sys(SysOp::Read, &[4, BUF, 100]); // EAGAIN after the second
    s.sys(SysOp::Shutdown, &[4, 1]);
    s.sys(SysOp::Write, &[4, BUF, 5]); // EPIPE, and the program goes on
    s.sys(SysOp::Close, &[4]);
    s.sys(SysOp::Close, &[3]);
    s.sys(SysOp::Close, &[3]);
    let p = s.program(int(7));
    let limits = if cfg!(windows) { "" } else { "0\n1\n0\n0\n" };
    let want = |port: &str| format!("3\n0\n0\n0\n16\nport {port}\n4\n0\n2\n0\n{limits}5\n5\n-11\n0\n-32\n0\n0\n-9\n");

    let mut it = Interpreter::new(&p).expect("valid");
    it.world_mut().add_incoming(vec![Event::Data(b"hello".to_vec()), Event::Silence]);
    assert_eq!(it.run_main().expect("runs"), Exit::Return(7));
    let out = String::from_utf8(it.take_output()).expect("text");
    let port = |out: &str| out.lines().find_map(|l| l.strip_prefix("port ").map(String::from)).expect("a port");
    assert_eq!(out, want(&port(&out)));
    assert_eq!(it.world().connections()[0].sent, b"hello");
    assert!(it.world().connections()[0].closed && it.world().connections()[0].finished);
    assert_eq!(it.world().open_handles(), 0);

    for mode in NATIVE_MODES {
        let installed = install(&p, mode);
        let mut child = spawn(with_own_handles(&installed.0).stdout(Stdio::piped()));
        let mut out = child.stdout.take().expect("piped");
        // The port is visible before the program waits for a connection.
        let mut text = String::new();
        let mut byte = [0];
        while !text.contains("port ") || !text.ends_with('\n') {
            out.read_exact(&mut byte).expect("the port");
            text.push(char::from(byte[0]));
        }
        let mut client = std::net::TcpStream::connect(("127.0.0.1", port(&text).parse().expect("a number"))).expect("connect");
        client.write_all(b"hello").expect("send");
        let mut back = Vec::new();
        client.read_to_end(&mut back).expect("receive");
        assert_eq!(back, b"hello");
        out.read_to_string(&mut text).expect("the rest");
        assert_eq!(text, want(&port(&text)), "{:?}", mode);
        assert_eq!(child.wait().expect("wait").code(), Some(7));
    }
}

/// `poll` says which of two is ready, and stops at its limit; a pipe whose end to write to is closed is over; and a
/// connection that must not wait says so.
#[test]
fn files_that_are_waited_for() {
    let mut s = Steps::new();
    let address = s.bytes(&[2, 0, 0, 0, 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]);
    let length = s.bytes(&28u32.to_le_bytes());
    let (yes, no) = (s.bytes(&[1, 0, 0, 0]), s.bytes(&[0, 0, 0, 0]));
    let ask = |a: i64, b: i64, what: i64| [(a & 0xFFFF_FFFF) | what << 32, (b & 0xFFFF_FFFF) | 1 << 32];
    let poll = |s: &mut Steps, a: i64, b: i64, what: i64, ms: i64| {
        let words = ask(a, b, what);
        s.push(store64(int(BUF), int(words[0])));
        s.push(store64(int(BUF + 8), int(words[1])));
        s.sys(SysOp::Poll, &[BUF, 2, ms]);
        for i in 0..2 {
            s.push(print(prim(PrimOp::ShrU, vec![load64(int(BUF + 8 * i)), int(48)])));
        }
    };
    s.sys(SysOp::Pipe, &[BUF + 64, 0o2_000_000]);
    s.push(print(load64(int(BUF + 64))));
    poll(&mut s, 3, -1, 1, 0);
    poll(&mut s, 3, -1, 1, 5);
    s.sys(SysOp::Nonblock, &[3, 0x5421, yes]);
    s.sys(SysOp::Socket, &[2, 1 | 0o2_000_000, 0]);
    s.sys(SysOp::Bind, &[5, address, 16]);
    s.sys(SysOp::Listen, &[5, 16]);
    s.quietly(SysOp::Getsockname, &[5, BUF, length]);
    s.say("port ");
    s.push(print(add(mul(load8(int(BUF + 2)), int(256)), load8(int(BUF + 3)))));
    poll(&mut s, 5, 3, 1, -1); // somebody connects
    s.sys(SysOp::Accept, &[5, 0, 0, 0o2_000_000]);
    s.sys(SysOp::Nonblock, &[6, 0x5421, yes]);
    s.sys(SysOp::Read, &[6, BUF, 100]); // EAGAIN at once
    poll(&mut s, 6, 3, 4, -1); // room to write
    s.sys(SysOp::Write, &[6, yes, 1]);
    poll(&mut s, 6, 3, 1, -1); // the answer
    s.sys(SysOp::Read, &[6, BUF, 100]);
    s.sys(SysOp::Read, &[6, BUF, 100]);
    poll(&mut s, 6, 3, 1, 5);
    s.sys(SysOp::Close, &[4]);
    poll(&mut s, 6, 3, 1, -1); // POLLHUP
    s.sys(SysOp::Nonblock, &[6, 0x5421, no]);
    poll(&mut s, 99, 3, 1, -1); // POLLNVAL
                                // The same with `Watch`, of three and of one: 5 ms, and never less than nothing.
    let watch = |s: &mut Steps, handles: &[i64], ns: i64| {
        s.push(store64(int(BUF + 128), int(0)));
        s.push(store64(int(BUF + 136), int(ns)));
        for (i, h) in handles.iter().enumerate() {
            s.push(store64(int(BUF + 144 + 8 * i as i64), int(h | 1 << 32)));
        }
        s.sys(SysOp::Watch, &[BUF + 144, 8 * handles.len() as i64, BUF + 128, 0, 0]);
        for i in 0..handles.len() as i64 {
            s.push(print(prim(PrimOp::ShrU, vec![load64(int(BUF + 144 + 8 * i)), int(48)])));
        }
    };
    watch(&mut s, &[3, 6, 99], 5_000_000);
    watch(&mut s, &[6], 5_000_000);
    watch(&mut s, &[], 0);
    let p = s.program(int(7));
    // On macOS and FreeBSD what is over can be read as well: `POLLHUP | POLLIN`.
    let want = |port: &str, over: i64| {
        let first = format!("0\n{}\n0\n0\n0\n0\n0\n0\n0\n5\n0\n0\nport {port}\n", 3 | 4i64 << 32);
        first
            + &format!(
                "1\n1\n0\n6\n0\n-11\n1\n4\n0\n1\n1\n1\n0\n5\n-11\n0\n0\n0\n0\n1\n0\n{over}\n0\n2\n32\n{over}\n2\n{over}\n0\n32\n0\n0\n0\n"
            )
    };
    let port = |out: &str| out.lines().find_map(|l| l.strip_prefix("port ").map(String::from)).expect("a port");

    let mut it = Interpreter::new(&p).expect("valid");
    it.world_mut().add_incoming(vec![
        Event::Pause(3_000_000),
        Event::Data(b"hello".to_vec()),
        Event::Silence,
        Event::Silence,
        Event::Silence,
        Event::Silence,
    ]);
    assert_eq!(it.run_main().expect("runs"), Exit::Return(7));
    let out = String::from_utf8(it.take_output()).expect("text");
    assert_eq!(out, want(&port(&out), 16));

    for mode in NATIVE_MODES {
        let installed = install(&p, mode);
        let mut child = spawn(with_own_handles(&installed.0).stdout(Stdio::piped()));
        let mut out = child.stdout.take().expect("piped");
        let mut text = String::new();
        let mut byte = [0];
        while !text.contains("port ") || !text.ends_with('\n') {
            out.read_exact(&mut byte).expect("the port");
            text.push(char::from(byte[0]));
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
        let mut client = std::net::TcpStream::connect(("127.0.0.1", port(&text).parse().expect("a number"))).expect("connect");
        client.read_exact(&mut byte).expect("the question");
        client.write_all(b"hello").expect("send");
        out.read_to_string(&mut text).expect("the rest");
        assert_eq!(text, want(&port(&text), if cfg!(any(target_os = "macos", target_os = "freebsd")) { 17 } else { 16 }), "{mode:?}");
        assert_eq!(child.wait().expect("wait").code(), Some(7));
    }
}

/// Every system refuses a time to wait that is none, and the time stays as it was. As a number without a sign it would be a long one.
#[test]
fn a_wrong_time_to_wait() {
    let mut s = Steps::new();
    for (seconds, more) in [(-1, 0), (-1, 5), (i64::MIN, 0), (0, -1), (1, i64::MIN), (0, 1_000_000_000), (0, i64::MAX), (0, 999_999)] {
        s.push(store64(int(BUF), int(seconds)));
        s.push(store64(int(BUF + 8), int(more)));
        s.sys(SysOp::Watch, &[BUF + 16, 0, BUF, 0, 0]);
        s.push(print(load64(int(BUF))));
    }
    let p = s.program(int(7));
    let want = format!("-22\n-1\n-22\n-1\n-22\n{}\n-22\n0\n-22\n1\n-22\n0\n-22\n0\n0\n0\n", i64::MIN);
    let mut it = Interpreter::new(&p).expect("valid");
    assert_eq!(it.run_main().expect("runs"), Exit::Return(7));
    assert_eq!(String::from_utf8(it.take_output()).expect("text"), want);
    for mode in NATIVE_MODES {
        let got = output(program(&install(&p, mode).0).stdout(Stdio::piped()));
        assert_eq!((String::from_utf8_lossy(&got.stdout).as_ref(), got.status.code()), (want.as_str(), Some(7)), "{mode:?}");
    }
}

/// Whether a file waits can be asked, whoever said that it does not. Windows does not say.
#[test]
fn a_file_says_whether_it_waits() {
    let mut s = Steps::new();
    let (yes, no) = (s.bytes(&[1, 0, 0, 0]), s.bytes(&[0, 0, 0, 0]));
    s.sys(SysOp::Pipe, &[BUF, 0o2_000_000]);
    s.sys(SysOp::Flags, &[3, vow_ir::GET_FLAGS]);
    for how in [yes, no] {
        s.sys(SysOp::Nonblock, &[3, 0x5421, how]);
        s.sys(SysOp::Flags, &[3, vow_ir::GET_FLAGS]);
    }
    // One that was made so.
    s.sys(SysOp::Pipe, &[BUF, 0o2_004_000]);
    s.sys(SysOp::Flags, &[5, vow_ir::GET_FLAGS]);
    s.sys(SysOp::Flags, &[99, vow_ir::GET_FLAGS]); // EBADF
    let p = s.program(int(7));
    let want = "0\n0\n0\n2048\n0\n0\n0\n2048\n-9\n";
    let mut it = Interpreter::new(&p).expect("valid");
    assert_eq!(it.run_main().expect("runs"), Exit::Return(7));
    assert_eq!(String::from_utf8(it.take_output()).expect("text"), want);
    let want = if cfg!(windows) { "0\n-38\n0\n-38\n0\n-38\n0\n-38\n-38\n" } else { want };
    for mode in NATIVE_MODES {
        let got = output(program(&install(&p, mode).0).stdout(Stdio::piped()));
        assert_eq!((String::from_utf8_lossy(&got.stdout).as_ref(), got.status.code()), (want, Some(7)), "{mode:?}");
    }
}

/// A listener that is stopped gives no connection, and says so to whoever waits for one. Windows has nothing like it, so that the
/// runtime does it (macOS does it in its own way, and the world without the numbers).
#[cfg(not(target_os = "macos"))]
#[test]
fn a_listener_that_is_stopped() {
    let mut s = Steps::new();
    let address = s.bytes(&[2, 0, 0, 0, 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]);
    s.sys(SysOp::Socket, &[2, 1 | 0o2_000_000, 0]);
    s.sys(SysOp::Shutdown, &[3, 0]); // ENOTCONN
    s.sys(SysOp::Bind, &[3, address, 16]);
    s.sys(SysOp::Listen, &[3, 16]);
    let poll = |s: &mut Steps, what: i64, ms: i64| {
        s.push(store64(int(BUF), int(3 | what << 32)));
        s.push(store64(int(BUF + 8), int(0xFFFF_FFFF)));
        s.sys(SysOp::Poll, &[BUF, 2, ms]);
        s.push(print(prim(PrimOp::ShrU, vec![load64(int(BUF)), int(48)])));
    };
    s.sys(SysOp::Shutdown, &[3, 3]); // EINVAL
    s.sys(SysOp::Shutdown, &[3, 1]); // there is nothing to end
    poll(&mut s, 1, 0);
    for how in [2, 0] {
        s.sys(SysOp::Shutdown, &[3, how]);
        poll(&mut s, 1, -1); // POLLHUP, and accept does not wait
        poll(&mut s, 5, 0);
        s.sys(SysOp::Accept, &[3, 0, 0, 0o2_000_000]); // EINVAL
        s.sys(SysOp::Accept, &[3, 0, 0, 0o2_000_000]);
        s.sys(SysOp::Shutdown, &[3, 2]); // ENOTCONN
        s.sys(SysOp::Listen, &[3, 16]); // and it listens again
        if cfg!(target_os = "freebsd") {
            break;
        }
        poll(&mut s, 1, 0);
    }
    s.sys(SysOp::Close, &[3]);
    let p = s.program(int(7));
    let stopped = "0\n1\n16\n1\n20\n-22\n-22\n-107\n0\n0\n0\n";
    let begins = "3\n-107\n0\n0\n-22\n0\n0\n0\n";
    // On FreeBSD it does not, and says so (EINVAL).
    let want = match cfg!(target_os = "freebsd") {
        true => format!("{begins}0\n1\n16\n1\n20\n-22\n-22\n-107\n-22\n0\n"),
        false => format!("{begins}{stopped}{stopped}0\n"),
    };
    for mode in NATIVE_MODES {
        let got = output(program(&install(&p, mode).0).stdout(Stdio::piped()));
        assert_eq!((String::from_utf8(got.stdout).expect("text"), got.status.code()), (want.clone(), Some(7)), "{mode:?}");
    }
}

/// A datagram arrives whole up to the longest that there is, and a longer one is `EMSGSIZE`. (macOS
/// has a limit of 9216 bytes unless the socket asks for more, and drops one of IPv6 that is too long.)
#[test]
fn datagrams_of_every_length() {
    const FAR: i64 = 100_000;
    let v6 = std::net::UdpSocket::bind("[::1]:0").is_ok();
    if !v6 {
        println!("skipped: datagrams of IPv6, which this machine does not have");
    }
    let mut v4_address = [0; 28];
    v4_address[..8].copy_from_slice(&[2, 0, 0, 0, 127, 0, 0, 1]);
    let mut v6_address = [0; 28];
    (v6_address[0], v6_address[23]) = (10, 1);
    for (family, address, bytes, most) in [(2, v4_address, 16, 65_507), (10, v6_address, 28, 65_527)] {
        if family == 10 && !v6 {
            continue;
        }
        let mut s = Steps::new();
        let to = s.bytes(&address);
        let length = s.bytes(&28u32.to_le_bytes());
        let time = s.bytes(&[5i64.to_le_bytes(), 0i64.to_le_bytes()].concat());
        s.push(mem_grow(int(400_000)));
        s.sys(SysOp::Socket, &[family, 2 | 0o2_000_000, 0]);
        s.sys(SysOp::Bind, &[3, to, bytes]);
        s.sys(SysOp::Getsockname, &[3, to, length]);
        s.sys(SysOp::Setsockopt, &[3, 1, 20, time, 16]); // SO_RCVTIMEO
        let mut want = String::from("3\n0\n0\n0\n");
        for (i, n) in [0, 1, 9216, 9217, most, most + 1, 65_528, 131_072, 212_993, 1].into_iter().enumerate() {
            // The last byte tells this datagram from those before.
            if n > 0 {
                s.push(store8(int(BUF + n - 1), int(i as i64 + 1)));
            }
            s.sys(SysOp::Sendto, &[3, BUF, n, 0, to, bytes]);
            if n > most {
                want += "-90\n";
                continue;
            }
            s.sys(SysOp::Recvfrom, &[3, BUF + FAR, FAR, 0, BUF + 2 * FAR, length]);
            if n > 0 {
                s.push(print(load8(int(BUF + FAR + n - 1))));
            }
            let _ = if n > 0 { writeln!(want, "{n}\n{n}\n{}", i + 1) } else { writeln!(want, "0\n0") };
        }
        let p = s.program(int(0));
        let (out, exit, _) = interp(&p, |w| w.set_datagrams(|at, bytes| vec![(at, bytes.to_vec())]));
        assert_eq!((String::from_utf8_lossy(&out).as_ref(), exit), (&want[..], Exit::Return(0)));
        for mode in NATIVE_MODES {
            let installed = install(&p, mode);
            let out = output(&mut with_own_handles(&installed.0));
            assert_eq!((String::from_utf8_lossy(&out.stdout).as_ref(), ended(out.status).0), (&want[..], Some(0)), "{mode:?}, {family}");
        }
    }
}

// ---------------------------------------------------------------------------------------
// Standard output is held back, and never lost, late or out of order

/// `f(n)`: prints n and calls itself with n - 1, `last` at 0.
fn printing(n: i64, last: impl FnOnce(&mut Fb) -> Expr) -> Program {
    let mut b = ProgramBuilder::new();
    let f = b.declare("f", &[Ty::I64], Ty::I64);
    b.define(f, |fb, a| {
        let last = last(fb);
        let more = fb.seq(print(a[0].clone()), call(f, vec![sub(a[0].clone(), int(1))]));
        if_(eq(a[0].clone(), int(0)), last, more, Ty::I64)
    });
    let main = b.func("main", &[], Ty::I64, |_, _| call(f, vec![int(n)]));
    b.finish(main)
}

fn countdown(n: i64) -> Vec<u8> {
    lines(&(1..=n).rev().collect::<Vec<i64>>())
}

#[test]
fn output_survives_every_way_to_end() {
    // Runs the stack full, in a function that cannot become a loop: it has something to do
    // after the call.
    let mut overflow = printing(1000, |_| call(FuncId(2), vec![int(1)]));
    overflow.funcs.push(Func {
        name: "deep".into(),
        params: 1,
        locals: vec![Ty::I64, Ty::I64, Ty::Unit],
        ret: Ty::I64,
        body: Expr::Let {
            local: LocalId(1),
            val: Box::new(call(FuncId(2), vec![add(Expr::Local(LocalId(0)), int(1))])),
            body: Box::new(Expr::Let {
                local: LocalId(2),
                val: Box::new(print(Expr::Local(LocalId(1)))),
                body: Box::new(Expr::Local(LocalId(1))),
            }),
        },
    });
    let programs = [
        ("return", printing(1000, |_| int(3)), Some(3), ""),
        ("abort", printing(1000, |fb| fb.seq(abort(int(5)), int(0))), Some(5), ""),
        ("no memory", printing(1000, |fb| grow_or_end(fb, int(i64::MAX))), Some(134), "out of memory"),
        ("outside", printing(1000, |_| load64(int(i64::MAX))), None, ""),
        ("full stack", overflow, None, "stack overflow"),
    ];
    for (name, p, status, message) in &programs {
        for mode in NATIVE_MODES {
            if *name == "outside" && !mode.1 {
                continue; // nothing is checked in this mode, and nothing is promised
            }
            let installed = install(p, mode);
            let got = output(&mut common::program(&installed.0));
            let err = String::from_utf8_lossy(&got.stderr);
            assert!(got.stdout == countdown(1000), "{} {:?}: {} bytes, {:?}", name, mode, got.stdout.len(), got.status);
            assert_eq!(ended(got.status).0, *status, "{} {:?}: {}", name, mode, err);
            assert!(err.contains(message), "{} {:?}: {}", name, mode, err);
            if status.is_none() {
                let signal = ended(got.status).1;
                assert!(matches!(signal, Some(4 | 11)), "{} {:?}: {:?}", name, mode, signal);
            }
        }
    }
}

#[test]
fn ordered_with_every_other_way_to_the_same_output() {
    let mut s = Steps::new();
    s.quietly(SysOp::Dup, &[1, 1030, 3]);
    let w = s.bytes(b"direct\nother\n");
    for i in 0..5 {
        s.push(print(int(i)));
        s.quietly(SysOp::Write, &[1, w, 7]);
        s.say("printed ");
        s.quietly(SysOp::Write, &[3, w + 7, 6]);
    }
    let p = s.program(int(0));
    let want: String = (0..5).map(|i| format!("{}\ndirect\nprinted other\n", i)).collect();
    let (out, _, _) = interp(&p, |_| {});
    assert_eq!(String::from_utf8_lossy(&out), want);
    for mode in NATIVE_MODES {
        let installed = install(&p, mode);
        assert_eq!(String::from_utf8_lossy(&output(&mut common::program(&installed.0)).stdout), want, "{:?}", mode);
        // Into a file, too.
        let path = scratch_path("out", "txt");
        let file = std::fs::File::create(&path).expect("create");
        assert!(spawn(program(&installed.0).stdout(file)).wait().expect("wait").success());
        assert_eq!(std::fs::read_to_string(&path).expect("read"), want);
        std::fs::remove_file(&path).expect("remove");
    }
}

#[test]
fn large_pieces_and_every_length_come_out_whole() {
    // print_bytes of every length from 0 to 200, then pieces as large as the buffer and
    // larger, with small ones between.
    let mut b = ProgramBuilder::new();
    let fill = b.declare("fill", &[Ty::I64], Ty::Unit);
    b.define(fill, |fb, a| {
        let value = add(int(33), rem(mul(a[0].clone(), int(7)), int(89)));
        let more = fb.seq(store8(a[0].clone(), value), call(fill, vec![add(a[0].clone(), int(1))]));
        if_(lt(a[0].clone(), int(200_000)), more, Expr::Unit, Ty::Unit)
    });
    let lengths = b.declare("lengths", &[Ty::I64], Ty::Unit);
    b.define(lengths, |fb, a| {
        let more = fb.seq(print_bytes(add(int(64), a[0].clone()), a[0].clone()), call(lengths, vec![add(a[0].clone(), int(1))]));
        if_(lt(a[0].clone(), int(1500)), more, Expr::Unit, Ty::Unit)
    });
    let main = b.func("main", &[], Ty::I64, |fb, _| {
        let mut body = int(0);
        for n in [1, 65_536, 5, 65_535, 1, 1, 65_537, 40_000, 40_000, 131_072, 3, 199_000] {
            body = fb.seq(print_bytes(int(64), int(n)), body);
        }
        let body = fb.seq(call(lengths, vec![int(0)]), body);
        let body = fb.seq(call(fill, vec![int(64)]), body);
        fb.let_(Ty::I64, mem_grow(int(150_000)), |_, _| body)
    });
    check("large pieces", b.finish(main));
}

/// The device that is always empty.
const NOTHING: &str = if cfg!(windows) { "NUL" } else { "/dev/null" };

#[test]
fn a_closed_or_full_output_ends_the_program() {
    // Many prints: the buffer runs over long before the end.
    let long = printing(200_000, |_| int(0));
    let short = printing(10, |_| int(0));
    for mode in NATIVE_MODES {
        for p in [&long, &short] {
            let installed = install(p, mode);
            // A file that is only read takes no output either, where there is no device for this.
            let full = std::fs::OpenOptions::new().write(true).open("/dev/full");
            let full = full.unwrap_or_else(|_| std::fs::File::open(NOTHING).expect("the empty device"));
            let got = spawn(program(&installed.0).stdout(full).stderr(Stdio::piped())).wait_with_output().expect("wait");
            assert_eq!(ended(got.status).0, Some(1), "{:?}", mode);
            assert_eq!(String::from_utf8_lossy(&got.stderr), "cannot write to standard output\n");

            if cfg!(windows) {
                continue; // `printing_to_a_closed_pipe_ends_with_status_1` has the rest.
            }
            // A reader that is gone: the signal, as for every filter. (Rust ignores it, and
            // a program inherits that; so the default is set again.)
            let (reader, writer) = std::io::pipe().expect("pipe");
            drop(reader);
            let mut c = Command::new("sh");
            c.arg("-c").arg("exec \"$0\"").arg(&installed.0).stdout(writer).stderr(Stdio::piped());
            let got = spawn(&mut c).wait_with_output().expect("wait");
            assert!(ended(got.status).1 == Some(13) || ended(got.status).0 == Some(1), "{:?} {:?}", mode, got.status);
            assert!(got.stderr.is_empty(), "nothing is said about a reader that is gone");

            // No standard output at all.
            let mut c = Command::new("sh");
            c.arg("-c").arg("exec \"$0\" >&-").arg(&installed.0).stderr(Stdio::piped());
            let got = spawn(&mut c).wait_with_output().expect("wait");
            assert_eq!(ended(got.status).0, Some(1), "{:?}", mode);
        }
    }
}

#[cfg(unix)]
#[test]
fn an_output_that_does_not_block_is_waited_for() {
    let p = printing(200_000, |_| int(0));
    for mode in NATIVE_MODES {
        // One end of a socket pair in non-blocking mode; the other is read slowly.
        let (ours, theirs) = std::os::unix::net::UnixStream::pair().expect("pair");
        theirs.set_nonblocking(true).expect("nonblocking");
        let installed = install(&p, mode);
        let mut child = spawn(program(&installed.0).stdout(std::os::fd::OwnedFd::from(theirs)));
        std::thread::sleep(std::time::Duration::from_millis(100));
        let (mut got, mut ours) = (Vec::new(), ours);
        ours.read_to_end(&mut got).expect("read");
        assert!(child.wait().expect("wait").success());
        assert!(got == countdown(200_000), "{:?}: {} bytes", mode, got.len());
    }
}

#[test]
fn output_is_written_in_large_pieces() {
    // Git for Windows has a program of this name that does something else.
    if !cfg!(target_os = "linux") || Command::new("strace").arg("-V").output().is_err() {
        eprintln!("no strace: not counted");
        return;
    }
    let trace = |p: &Program, mode| {
        let installed = install(p, mode);
        let log = scratch_path("strace", "log");
        // A copy that nothing holds open for writing: strace cannot tell us it was busy.
        std::thread::sleep(std::time::Duration::from_millis(50));
        let got = output(Command::new("strace").arg("-f").arg("-o").arg(&log).arg(&installed.0));
        assert!(got.status.success(), "{:?}: {}", got.status, String::from_utf8_lossy(&got.stderr));
        let calls: Vec<String> = std::fs::read_to_string(&log)
            .expect("log")
            .lines()
            .filter_map(|l| Some(l.split_once(' ')?.1.trim().split_once('(')?.0.to_string()))
            .collect();
        std::fs::remove_file(&log).expect("remove");
        calls
    };
    let p = printing(100_000, |_| int(0)); // 588,895 bytes
    for mode in NATIVE_MODES {
        let calls = trace(&p, mode);
        let writes = calls.iter().filter(|c| *c == "write").count();
        assert_eq!(writes, 588_895_usize.div_ceil(65_536 - 7).max(9), "{:?}: {:?}", mode, calls);
        // A program that neither prints nor touches the world: nothing but its end (and
        // what sets up the message for a full stack).
        let calls = trace(&main_only(|_| int(0)), mode);
        assert!(calls.iter().all(|c| ["execve", "sigaltstack", "rt_sigaction", "exit_group"].contains(&&c[..])), "{:?}", calls);
    }
}

// ---------------------------------------------------------------------------------------
// The table is obeyed

/// Operands that satisfy every operation's row: addresses inside the memory, counts small,
/// handles that are not open.
fn harmless(op: SysOp) -> Vec<i64> {
    let row = op.row();
    row.args
        .iter()
        .enumerate()
        .map(|(i, a)| match a {
            SysArg::Is(n) => *n,
            SysArg::Text => TEXT, // empty text: no such file
            SysArg::Reads(_) | SysArg::Writes(_) | SysArg::Updates(Extent::Operand(_)) => BUF + 256 * i as i64,
            SysArg::Updates(_) => TEXT + 8, // a length of 0
            // No flags: a newer Linux may give one a meaning that the world does not know.
            SysArg::Int if op == SysOp::Open || (SysOp::OpenAt..=SysOp::RenameAt).contains(&op) => 0,
            // Counts are 8; a handle is -1; a clock is none.
            SysArg::Int
                if row
                    .args
                    .iter()
                    .any(|b| matches!(b, SysArg::Reads(Extent::Operand(j)) | SysArg::Writes(Extent::Operand(j)) | SysArg::Updates(Extent::Operand(j)) if *j as usize == i)) =>
            {
                8
            }
            SysArg::Int | SysArg::Short => -1,
        })
        .collect()
}

#[test]
fn every_operation_runs_on_every_target() {
    // `crypt.rs` has the last seven, which no system performs.
    let rows = || SYS_TABLE.iter().filter(|r| r.op < SysOp::Processor);
    let mut s = Steps::new();
    for row in rows() {
        s.sys(row.op, &harmless(row.op));
    }
    let p = s.program(int(0));
    vow_backend::validate(&p).expect("valid");
    // The three that would wait for ever on Linux (`files_that_are_waited_for`, and `tasks.rs` of the command line).
    let waits = |op| matches!(op, SysOp::Poll | SysOp::Sigwait | SysOp::Watch);
    // And those that find nothing wrong (`only_the_pages_that_are_discarded_change`, `programs_are_started`,
    // `the_directory_in_which_it_runs`).
    let fine = |op| matches!(op, SysOp::Discard | SysOp::Getpid | SysOp::Release | SysOp::Pty | SysOp::Getcwd);
    let table: Vec<_> = rows().filter(|r| !waits(r.op) && !fine(r.op)).collect();
    let mut s = Steps::new();
    for row in &table {
        s.sys(row.op, &harmless(row.op));
    }
    let on_linux = s.program(int(0));
    let (out, _, n) = interp(&on_linux, |_| {});
    assert_eq!(n, table.len() as u64);
    let shown = String::from_utf8(out).expect("text");
    let results: Vec<i64> = shown.lines().map(|l| l.parse().expect("a number")).collect();
    assert_eq!(results.len(), table.len());
    for mode in NATIVE_MODES {
        let got = output(&mut with_own_handles(&install(&on_linux, mode).0));
        let lines: Vec<i64> = String::from_utf8(got.stdout).expect("text").lines().map(|l| l.parse().expect("a number")).collect();
        assert_eq!(lines.len(), results.len(), "{:?}: {:?}", mode, got.status);
        for ((row, here), there) in table.iter().zip(&lines).zip(&results) {
            assert!(*here < 0 && *there < 0, "{}: {} on Linux, {} in the world", row.name, here, there);
        }
    }
    // The module passes each number, the operands and zeros to `vow.sys`.
    let calls = rows()
        .map(|r| {
            let mut c = vec![r.number];
            c.extend(harmless(r.op));
            c.resize(1 + MAX_SYS_ARGS, 0);
            c.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(",")
        })
        .collect::<Vec<_>>();
    for optimize in MODES {
        assert_eq!(calls_of_sys(&emit_wasm_with(&p, optimize).expect("emit")), calls);
    }
}

/// What a module gives `vow.sys`, one line per call.
fn calls_of_sys(module: &[u8]) -> Vec<String> {
    let (js, wasm) = (scratch_path("sys", "js"), scratch_path("sys", "wasm"));
    std::fs::write(&wasm, module).expect("write");
    let source = "const m = new WebAssembly.Module(require('fs').readFileSync(process.argv[2]));\n\
        const vow = { print_i64() {}, sys: (...a) => { console.log(a.join(',')); return -38n; } };\n\
        new WebAssembly.Instance(m, { vow }).exports.main();\n";
    std::fs::write(&js, source).expect("write");
    let out = Command::new("node").arg(&js).arg(&wasm).output().expect("node");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let _ = (std::fs::remove_file(&js), std::fs::remove_file(&wasm));
    String::from_utf8(out.stdout).expect("text").lines().map(String::from).collect()
}

/// Every address of every operation, moved so that its range leaves the memory in all the
/// ways there are: the native program must stop before the system call, in every mode (the
/// checks are not among those the program's proofs make unnecessary).
#[test]
fn no_operation_leaves_the_memory() {
    let end = INITIAL_MEMORY;
    let mut jobs: Vec<(String, Program)> = Vec::new();
    for row in SYS_TABLE.iter() {
        for (i, a) in row.args.iter().enumerate() {
            let len = match a {
                SysArg::Int | SysArg::Short | SysArg::Is(_) => continue,
                SysArg::Text => 1,
                SysArg::Reads(e) | SysArg::Writes(e) | SysArg::Updates(e) => match e {
                    Extent::Bytes(n) => *n,
                    Extent::Operand(_) => 8,
                    Extent::At(_) => 16,
                },
            };
            let mut try_ = |what: &str, change: &dyn Fn(&mut Vec<i64>)| {
                let mut args = harmless(row.op);
                let mut s = Steps::new();
                if row.args.iter().any(|a| matches!(a, SysArg::Writes(Extent::At(_)))) {
                    s.push(store64(int(TEXT + 8), int(16)));
                }
                change(&mut args);
                // The operands come from memory, so that no optimiser can see them.
                let at = 1024;
                args.iter().enumerate().for_each(|(k, v)| s.push(store64(int(at + 8 * k as i64), int(*v))));
                s.push(print(int(1)));
                let operands = row.args.iter().zip(&args).enumerate().map(|(k, (a, v))| match a {
                    SysArg::Is(_) => int(*v),
                    _ => load64(int(at + 8 * k as i64)),
                });
                s.push(print(sys(row.op, operands.collect())));
                jobs.push((format!("{} operand {} {}", row.name, i, what), s.program(int(0))));
            };
            try_("one byte over the end", &|a| a[i] = end - len + 1);
            try_("at the end", &|a| a[i] = end);
            try_("negative", &|a| a[i] = -len);
            try_("far away", &|a| a[i] = i64::MAX - 3);
            try_("wrapping", &|a| a[i] = -1);
            if let SysArg::Reads(Extent::Operand(j)) | SysArg::Writes(Extent::Operand(j)) | SysArg::Updates(Extent::Operand(j)) = a {
                try_("negative count", &|a| a[*j as usize] = -1);
                try_("smallest count", &|a| a[*j as usize] = i64::MIN);
                try_("largest count", &|a| a[*j as usize] = i64::MAX);
                try_("count over the end", &|a| a[*j as usize] = end - a[i] + 1);
            }
        }
    }
    assert!(jobs.len() > 150, "{}", jobs.len());
    parallel(&jobs, |(name, p)| {
        let mut it = Interpreter::new(p).unwrap_or_else(|e| panic!("{}: {}", name, e));
        let e = it.run_main().expect_err(name);
        assert!(e.message.contains("outside the memory"), "{}: {}", name, e);
        for mode in NATIVE_MODES {
            let got = output(&mut with_own_handles(&install(p, mode).0));
            assert_eq!((ended(got.status).1, &got.stdout[..]), (Some(4), &b"1\n"[..]), "{} {:?}", name, mode);
        }
    });
}

/// The last byte of the memory is inside, and so is an empty range at its end.
#[test]
fn the_edges_of_the_memory_are_inside() {
    let end = INITIAL_MEMORY;
    let mut s = Steps::new();
    s.push(store8(int(end - 1), int(65)));
    s.sys(SysOp::Write, &[1, end - 1, 1]);
    s.sys(SysOp::Write, &[1, end, 0]);
    s.sys(SysOp::Write, &[1, 0, 0]);
    s.push(store8(int(end - 1), int(0)));
    s.sys(SysOp::Unlink, &[end - 1]);
    s.sys(SysOp::Read, &[0, end - 1, 1]);
    s.push(print(load8(int(end - 1))));
    s.sys(SysOp::Getrandom, &[end - 1, 1, 0]);
    let p = s.program(int(0));
    let want = "A1\n0\n0\n-2\n1\n90\n1\n";
    let (out, _, _) = interp(&p, |w| w.set_stdin("Z"));
    assert_eq!(String::from_utf8_lossy(&out), want);
    for mode in NATIVE_MODES {
        let installed = install(&p, mode);
        let mut child = spawn(program(&installed.0).stdin(Stdio::piped()).stdout(Stdio::piped()));
        child.stdin.take().expect("piped").write_all(b"Z").expect("write");
        let got = child.wait_with_output().expect("wait");
        assert_eq!(String::from_utf8_lossy(&got.stdout), want, "{:?}", mode);
    }
}

/// What an operation writes is read after it, and what was stored before it is there when
/// it reads: the optimiser may not carry memory across.
#[test]
fn memory_is_not_carried_across_an_operation() {
    let mut s = Steps::new();
    s.push(store64(int(BUF), int(1)));
    s.push(print(load64(int(BUF))));
    s.sys(SysOp::Read, &[0, BUF, 8]);
    s.push(print(load64(int(BUF))));
    s.push(store64(int(BUF), int(i64::from_le_bytes(*b"stored.\n"))));
    s.sys(SysOp::Write, &[1, BUF, 8]);
    s.push(store64(int(BUF), int(2)));
    s.push(print(load64(int(BUF))));
    let p = s.program(int(0));
    let outcome = check("memory across operations", p);
    let read = i64::from_le_bytes(stdin_bytes()[..8].try_into().expect("eight"));
    assert_eq!(String::from_utf8_lossy(&outcome.output), format!("1\n8\n{}\nstored.\n8\n2\n", read));
}

/// What is before and behind discarded pages stays, and they can be written again.
#[test]
fn only_the_pages_that_are_discarded_change() {
    const PAGES: i64 = 1 << 16;
    let mut s = Steps::new();
    s.push(prim(PrimOp::MemGrow, vec![int(8 * PAGES)]));
    let words = [PAGES - 8, PAGES, 2 * PAGES + 4096, 3 * PAGES - 8, 3 * PAGES];
    for (i, at) in words.iter().enumerate() {
        s.push(store64(int(*at), int(i as i64 + 10)));
    }
    s.sys(SysOp::Discard, &[PAGES, 2 * PAGES, 4]);
    for at in [words[0], words[4]] {
        s.push(print(load64(int(at))));
    }
    // What was stored before is not known any more.
    for (i, word) in words.iter().enumerate().take(4).skip(1) {
        s.push(print(if_(eq(load64(int(*word)), int(i as i64 + 10)), int(1), int(0), Ty::I64)));
    }
    for at in &words[1..4] {
        s.push(store64(int(*at), int(*at)));
        s.push(print(load64(int(*at))));
    }
    let p = s.program(int(0));
    let again: String = words[1..4].iter().map(|at| format!("{at}\n")).collect();
    let want = format!("0\n10\n14\n0\n0\n0\n{again}");
    // Not in WebAssembly, whose hosts do not have the operation.
    assert_eq!(String::from_utf8_lossy(&interp(&p, |_| {}).0), want);
    for mode in NATIVE_MODES {
        let got = output(&mut program(&install(&p, mode).0));
        assert_eq!((String::from_utf8_lossy(&got.stdout).into_owned(), ended(got.status).0), (want.clone(), Some(0)), "{mode:?}");
    }
}

/// The name of the directory and the zero behind it count, and without room for them nothing is written.
#[test]
fn the_directory_in_which_it_runs() {
    let mut s = Steps::new();
    s.push(store64(int(BUF), int(7)));
    s.sys(SysOp::Getcwd, &[BUF, 1]);
    s.push(print(load64(int(BUF))));
    s.sys(SysOp::Getcwd, &[BUF, 4096]);
    s.sys(SysOp::Getcwd, &[BUF, 2]);
    let p = s.program(int(0));
    assert_eq!(String::from_utf8_lossy(&interp(&p, |_| {}).0), "-34\n7\n2\n2\n");
    let here = std::env::temp_dir().canonicalize().expect("a directory");
    // Rust's library puts a mark in front that says nothing.
    #[cfg(windows)]
    let here = std::path::PathBuf::from(here.to_str().expect("a text").trim_start_matches(r"\\?\"));
    let bytes = here.as_os_str().len() + 1;
    for mode in NATIVE_MODES {
        let got = output(common::program(&install(&p, mode).0).current_dir(&here).env("PWD", "/elsewhere"));
        let want = format!("-34\n7\n{bytes}\n-34\n");
        assert_eq!((String::from_utf8_lossy(&got.stdout).into_owned(), got.status.code()), (want, Some(0)), "{mode:?}");
    }
}

/// An operation whose result nobody uses still happens, once, in order.
#[test]
fn an_unused_result_does_not_drop_the_operation() {
    let mut s = Steps::new();
    let at = s.bytes(b"abc");
    s.quietly(SysOp::Write, &[1, at, 1]);
    s.quietly(SysOp::Write, &[1, at + 1, 1]);
    s.quietly(SysOp::Write, &[1, at + 1, 1]);
    s.quietly(SysOp::Write, &[1, at + 2, 1]);
    assert_eq!(check("unused results", s.program(int(0))).output, b"abbc");
}

#[test]
fn what_the_table_forbids_is_invalid() {
    let invalid = |e: Expr, what: &str| {
        let e = vow_backend::validate(&main_only(|_| e)).expect_err(what);
        assert_eq!(e.kind, ErrorKind::Invalid, "{}: {}", what, e);
    };
    invalid(sys(SysOp::Read, vec![int(0), int(64)]), "an operand missing");
    invalid(sys(SysOp::Close, vec![int(0), int(64)]), "one too many");
    invalid(sys(SysOp::Close, vec![boolean(true)]), "not a number");
    invalid(sys(SysOp::Accept, vec![int(3), int(64), int(0), int(0)]), "a pointer the table does not know");
    invalid(sys(SysOp::Accept, vec![int(3), int(0), add(int(0), int(0)), int(0)]), "a pointer that is not a literal");
    invalid(sys(SysOp::Dup, vec![int(3), int(0), int(3)]), "another fcntl command");
    invalid(sys(SysOp::Dup, vec![int(3), int(1030), int(0)]), "a handle below 3");
    invalid(sys(SysOp::Sleep, vec![int(0), int(0), int(64), int(64)]), "the time that is left");
    vow_backend::validate(&main_only(|_| sys(SysOp::Close, vec![int(3)]))).expect("valid");
}

/// A closed standard input or output number is given to the next file. `Dup` never is.
#[test]
fn a_duplicate_is_never_a_standard_stream() {
    let mut s = Steps::new();
    let name = s.text("/dev/null");
    s.sys(SysOp::Open, &[name, 0, 0]);
    s.sys(SysOp::Dup, &[0, 1030, 3]);
    let p = s.program(int(0));
    let (out, _, _) = interp(&p, |w| {
        w.close_standard_streams();
        w.add_file("/dev/null", "");
    });
    assert_eq!(out, b"0\n3\n");
    if cfg!(windows) {
        return; // No shell starts a program without a standard input there.
    }
    for mode in NATIVE_MODES {
        let installed = install(&p, mode);
        let got = output(Command::new("sh").arg("-c").arg("exec \"$0\" <&-").arg(&installed.0));
        assert_eq!(String::from_utf8_lossy(&got.stdout), "0\n3\n", "{:?}", mode);
    }
}

/// A program says why it ends when it has no routines for output, too.
#[test]
fn a_program_that_prints_nothing_says_why_it_ends() {
    let mut b = ProgramBuilder::new();
    let deep = b.declare("deep", &[Ty::I64], Ty::I64);
    b.define(deep, |_, a| prim(PrimOp::Xor, vec![call(deep, vec![add(a[0].clone(), int(1))]), a[0].clone()]));
    let main = b.func("main", &[], Ty::I64, |_, _| call(deep, vec![int(1)]));
    let overflow = b.finish(main);
    let grow = main_only(|fb| grow_or_end(fb, int(i64::MAX)));
    let gives_up = main_only(|fb| {
        let end = fb.seq(abort(int(134)), int(0));
        if_(lt(mem_grow(int(64)), int(0)), int(0), end, Ty::I64)
    });
    for (name, p, status, message) in [
        ("full stack", overflow, None, "stack overflow: the recursion is too deep\n"),
        ("no memory", grow, Some(134), "out of memory\n"),
        ("abort", gives_up, Some(134), "out of memory\n"),
    ] {
        for mode in NATIVE_MODES {
            let installed = install(&p, mode);
            let got = output(&mut common::program(&installed.0));
            assert_eq!(String::from_utf8_lossy(&got.stderr), message, "{} {:?}", name, mode);
            assert_eq!((ended(got.status).0, got.stdout.len()), (status, 0), "{} {:?}", name, mode);
        }
    }
}

/// The same in a thread, which has a stack of its own: with frames that are small, and with the largest
/// there are, which must not step over what lies below the stack.
#[test]
fn a_thread_that_fails_says_why_the_program_ends() {
    // Slots enough for a frame just under the limit of the back end.
    const WIDE: i64 = 3_700;
    let program = |make: &dyn Fn(&mut ProgramBuilder) -> FuncId| {
        let mut b = ProgramBuilder::new();
        let fails = make(&mut b);
        let thread = b.func("thread", &[Ty::I64], Ty::Unit, |fb, a| fb.let_(Ty::I64, call(fails, vec![a[0].clone()]), |_, _| Expr::Unit));
        let main = b.func("main", &[], Ty::I64, |fb, _| {
            let wait = prim(PrimOp::Wait, vec![int(64), int(0), int(-1)]);
            let two = fb.seq(Expr::Spawn { func: thread, args: vec![int(1)] }, Expr::Spawn { func: thread, args: vec![int(2)] });
            let both = fb.seq(two, wait);
            fb.seq(both, int(0))
        });
        b.finish(main)
    };
    let deeper = |f: FuncId, a: &[Expr]| prim(PrimOp::Xor, vec![call(f, vec![add(a[0].clone(), int(1))]), a[0].clone()]);
    let small = program(&|b| {
        let deep = b.declare("deep", &[Ty::I64], Ty::I64);
        b.define(deep, |_, a| deeper(deep, a));
        deep
    });
    let wide = program(&|b| {
        let deep = b.declare("deep", &[Ty::I64], Ty::I64);
        b.define(deep, |fb, a| {
            let words: Vec<LocalId> = (0..WIDE).map(|_| fb.fresh(Ty::I64)).collect();
            let sums: Vec<LocalId> = (0..WIDE).map(|_| fb.fresh(Ty::I64)).collect();
            let mut body = Expr::Local(sums[WIDE as usize - 1]);
            for i in (0..WIDE as usize).rev() {
                let before = if i == 0 { int(0) } else { Expr::Local(sums[i - 1]) };
                body = Expr::Let { local: sums[i], val: Box::new(add(before, Expr::Local(words[i]))), body: Box::new(body) };
            }
            for i in (0..WIDE as usize).rev() {
                body = Expr::Let { local: words[i], val: Box::new(load64(int(8 * i as i64))), body: Box::new(body) };
            }
            if_(lt(a[0].clone(), int(0)), body, deeper(deep, a), Ty::I64)
        });
        deep
    });
    let memory = program(&|b| b.func("grow", &[Ty::I64], Ty::I64, |fb, _| grow_or_end(fb, int(i64::MAX))));
    for (name, p, status, message) in [
        ("small frames", small, None, "stack overflow: the recursion is too deep\n"),
        ("large frames", wide, None, "stack overflow: the recursion is too deep\n"),
        ("no memory", memory, Some(134), "out of memory\n"),
    ] {
        for mode in NATIVE_MODES {
            let installed = install(&p, mode);
            for i in 0..10 {
                let got = output(&mut common::program(&installed.0));
                assert_eq!(String::from_utf8_lossy(&got.stderr), message, "{name} {mode:?} run {i}");
                assert_eq!((ended(got.status).0, got.stdout.len()), (status, 0), "{name} {mode:?} run {i}");
            }
        }
    }
}

/// A reader that went away ends a program that prints with status 1 and nothing said, whatever
/// else the program can do: not with `SIGPIPE`, which a shell shows as 141.
#[test]
fn printing_to_a_closed_pipe_ends_with_status_1() {
    let mut s = Steps::new();
    s.quietly(SysOp::Dup, &[1, 1030, 3]);
    (0..3).for_each(|i| s.push(print(int(i))));
    for p in [printing(3, |_| int(0)), printing(100_000, |_| int(0)), s.program(int(0))] {
        for mode in NATIVE_MODES {
            let (reader, writer) = std::io::pipe().expect("pipe");
            drop(reader);
            let installed = install(&p, mode);
            let got = spawn(program(&installed.0).stdout(writer).stderr(Stdio::piped())).wait_with_output().expect("wait");
            assert_eq!(ended(got.status).0, Some(1), "{:?} {:?}", mode, got.status);
            assert_eq!(String::from_utf8_lossy(&got.stderr), "", "{:?}", mode);
        }
    }
}

#[test]
fn writing_to_a_closed_pipe_is_an_error_value() {
    let mut s = Steps::new();
    let at = s.bytes(b"x");
    s.quietly(SysOp::Write, &[1, at, 1]);
    s.push(if_(eq(sys(SysOp::Write, vec![int(1), int(at), int(1)]), int(-32)), abort(int(9)), Expr::Unit, Ty::Unit));
    let p = s.program(int(0));
    for mode in NATIVE_MODES {
        let (reader, writer) = std::io::pipe().expect("pipe");
        drop(reader);
        let installed = install(&p, mode);
        let status = spawn(program(&installed.0).stdout(writer)).wait().expect("wait");
        assert_eq!(ended(status).0, Some(9), "{:?} {:?}", mode, status);
    }
}

// ---------------------------------------------------------------------------------------
// Other programs

/// What `Spawn` takes: the words, then the texts.
fn description(path: &str, dir: &str, args: &[&str], env: &[&str]) -> Vec<u8> {
    let count = vow_ir::SPAWN_WORDS as usize + args.len() + env.len() + 2;
    let (mut words, mut texts) = (Vec::new(), Vec::new());
    let mut place = |s: &str| {
        let at = 8 * count + texts.len();
        texts.extend(s.bytes().chain([0]));
        at as i64
    };
    words.extend([count as i64, vow_ir::SPAWN_WORDS + args.len() as i64 + 1, place(path)]);
    words.push(if dir.is_empty() { 0 } else { place(dir) });
    words.extend(args.iter().map(|a| place(a)));
    words.push(0);
    words.extend(env.iter().map(|a| place(a)));
    words.push(0);
    words.iter().flat_map(|w| w.to_le_bytes()).chain(texts).collect()
}

/// A program starts with its arguments, variables and directory, and says how it ended.
#[cfg(unix)]
#[test]
fn programs_are_started() {
    let mut s = Steps::new();
    let script = "echo \"$0 $1 $V $W $(pwd) $#\"; exit 7";
    let d = description("/bin/sh", "/usr", &["sh", "-c", script, "zero", "a b"], &["V=v w", "PATH=/bin:/usr/bin"]);
    let at = s.bytes(&d);
    s.push(sys(SysOp::Spawn, vec![int(at), int(d.len() as i64), int(0), int(1), int(2), int(0)]));
    s.push(sys(SysOp::Wait, vec![int(-1), int(BUF), int(0), int(0)]));
    s.push(print(load64(int(BUF))));
    let missing = description("/no/such/program", "", &["x"], &[]);
    let at = s.bytes(&missing);
    s.sys(SysOp::Spawn, &[at, missing.len() as i64, 0, 1, 2, 0]);
    let nowhere = description("/bin/sh", "/no/such/directory", &["x"], &[]);
    let at = s.bytes(&nowhere);
    s.sys(SysOp::Spawn, &[at, nowhere.len() as i64, 0, 1, 2, 0]);
    // Nobody is left to wait for, and a program that did not start leaves nothing behind.
    s.sys(SysOp::Wait, &[-1, BUF, 0, 0]);
    s.sys(SysOp::Release, &[]);
    let p = s.program(int(0));
    for mode in NATIVE_MODES {
        let got = output(&mut with_own_handles(&install(&p, mode).0));
        let want = "zero a b v w  /usr 1\n1792\n-2\n-2\n-10\n0\n";
        assert_eq!(String::from_utf8_lossy(&got.stdout), want, "{mode:?}: {:?}", got.status);
    }
}

/// The system reads 32 bits of these numbers: of 4294967295 it would see -1, which is every process for a signal and every child
/// for a wait. Only signal 0 is sent here, which does nothing.
#[test]
fn a_process_has_no_number_beyond_32_bits() {
    let mut s = Steps::new();
    let beyond = [1 << 31, (1 << 32) - 1, 1 << 32, (1 << 32) + 1, -(1 << 31) - 1, -(1 << 32), i64::MAX, i64::MIN];
    for n in beyond {
        s.sys(SysOp::Kill, &[n, 0]);
        s.sys(SysOp::Wait, &[n, BUF, 0, 0]);
    }
    // Their lower halves are the signal 0 and no option.
    s.sys(SysOp::Kill, &[0, 1 << 32]);
    s.sys(SysOp::Wait, &[-1, BUF, 1 << 32, 0]);
    let refused = 2 * beyond.len() + 2;
    // The largest number is one, though nobody has it.
    s.sys(SysOp::Kill, &[i64::from(i32::MAX), 0]);
    s.sys(SysOp::Wait, &[i64::from(i32::MAX), BUF, 0, 0]);
    let p = s.program(int(0));
    let lines =
        |out: Vec<u8>| -> Vec<i64> { String::from_utf8(out).expect("text").lines().map(|l| l.parse().expect("a number")).collect() };
    let there = lines(interp(&p, |_| {}).0);
    assert_eq!((&there[..refused], &there[refused..]), (&vec![-22; refused][..], &[-3, -10][..]));
    for mode in NATIVE_MODES {
        let here = lines(output(&mut with_own_handles(&install(&p, mode).0)).stdout);
        assert_eq!((&here[..refused], &here[refused..]), (&vec![-22; refused][..], &[-3, -10][..]), "{mode:?}");
    }
}

/// A description that is not one is refused before anything is done with it.
#[test]
fn damaged_descriptions_of_programs_are_refused() {
    // A text may begin anywhere in the description, whose last byte ends it.
    let (shell, dir) = if cfg!(windows) { ("C:/Windows/System32/cmd.exe", "C:/") } else { ("/bin/sh", "/") };
    let good = description(shell, dir, &["sh", "-c", "echo started"], &["A=b"]);
    let (words, len) = (10, good.len() as i64);
    let change = |word: usize, to: i64| {
        let mut d = good.clone();
        d[8 * word..8 * word + 8].copy_from_slice(&to.to_le_bytes());
        d
    };
    let mut bad: Vec<Vec<u8>> = Vec::new();
    for to in [i64::MIN, -1, 0, 1, 4, 5, words - 1, words + 1, len / 8, len, i64::MAX / 8 + 2, i64::MAX] {
        bad.push(change(0, to));
    }
    for to in [i64::MIN, -1, 0, 3, 4, 6, 7, 9, words, words + 1, len, i64::MAX] {
        bad.push(change(1, to));
    }
    for word in [2, 3, 4, 5, 6, 8] {
        for to in [i64::MIN, -8, -1, len, len + 1, i64::MAX] {
            bad.push(change(word, to));
        }
    }
    bad.push(change(2, 0));
    // The last text does not end.
    let mut open = good.clone();
    *open.last_mut().expect("a byte") = b'x';
    bad.push(open);
    bad.push(good[..good.len() - 1].to_vec());
    bad.push(good[..24].to_vec());
    bad.push(good[..7].to_vec());
    let programs: Vec<Program> = bad
        .chunks(8)
        .map(|some| {
            let mut s = Steps::new();
            for d in some {
                let at = s.bytes(d);
                s.sys(SysOp::Spawn, &[at, d.len() as i64, 0, 1, 2, 0]);
            }
            s.program(int(0))
        })
        .collect();
    for mode in NATIVE_MODES {
        let mut results = Vec::new();
        for p in &programs {
            let got = output(&mut with_own_handles(&install(p, mode).0));
            results.extend(String::from_utf8(got.stdout).expect("text").lines().map(String::from));
        }
        let taken: Vec<_> = results.iter().enumerate().filter(|(_, r)| *r != "-22").collect();
        assert!(taken.is_empty() && results.len() == bad.len(), "{mode:?}: {taken:?} of {}", bad.len());
    }
}

/// What does not hold a terminal says why, and leaves nothing that `Release` would end.
#[test]
fn only_a_terminal_is_held() {
    let mut s = Steps::new();
    let name = s.text("/dev/null");
    s.push(sys(SysOp::Open, vec![int(name), int(2), int(0)]));
    s.sys(SysOp::Hold, &[3, 1, TEXT, 1, 3]);
    s.sys(SysOp::Hold, &[3, 1, TEXT, vow_ir::HOLD_TEXT + 1, 3]);
    s.sys(SysOp::Hold, &[3, 9, TEXT, 1, 3]);
    s.sys(SysOp::Hold, &[0, 1, TEXT, 1, 3]);
    s.sys(SysOp::Hold, &[99, 1, TEXT, 1, 3]);
    s.sys(SysOp::Screen, &[99, BUF, 0]);
    s.sys(SysOp::Screen, &[3, BUF, 0]);
    s.sys(SysOp::Release, &[]);
    let p = s.program(int(0));
    for mode in NATIVE_MODES {
        let got = output(&mut with_own_handles(&install(&p, mode).0));
        let text = String::from_utf8(got.stdout).expect("text");
        let lines: Vec<i64> = text.lines().map(|l| l.parse().expect("a number")).collect();
        // `ENOTTY`; macOS has `ENODEV` or another reason for `/dev/null`.
        assert!(lines.len() == 8 && lines[..7].iter().all(|n| *n < 0) && lines[7] == 0, "{mode:?}: {lines:?}");
        assert_eq!((&lines[1..4], &lines[4..6]), (&[-22; 3][..], &[-9; 2][..]), "{mode:?}");
    }
}

/// Where the system refuses the pages, and not only the size: the program goes on with what it has.
#[test]
#[cfg(target_os = "linux")]
fn growth_that_the_system_refuses_yields_minus_one() {
    const STEP: i64 = 1 << 20;
    let mut pb = ProgramBuilder::new();
    let lp = pb.declare("lp", &[Ty::I64], Ty::I64);
    pb.define(lp, |fb, p| {
        fb.let_(Ty::I64, mem_grow(int(STEP)), |fb, at| {
            let touched = fb.seq(store64(at.clone(), at.clone()), call(lp, vec![add(p[0].clone(), int(1))]));
            // The first word of the last step is still there.
            let right = prim(PrimOp::Eq, vec![load64(sub(mem_size(), int(STEP))), sub(mem_size(), int(STEP))]);
            let steps = if_(lt(int(1), p[0].clone()), if_(right, int(3), int(4), Ty::I64), int(5), Ty::I64);
            if_(lt(at, int(0)), steps, touched, Ty::I64)
        })
    });
    let m = pb.func("main", &[], Ty::I64, |_, _| call(lp, vec![int(0)]));
    let p = pb.finish(m);
    for mode in NATIVE_MODES {
        let installed = install(&p, mode);
        let program = common::program(&installed.0);
        let status = Command::new("sh")
            .args(["-c", "ulimit -d 30000 && exec \"$0\" \"$@\""])
            .arg(program.get_program())
            .args(program.get_args())
            .status()
            .expect("sh runs");
        assert_eq!(status.code(), Some(3), "{mode:?}");
    }
}
