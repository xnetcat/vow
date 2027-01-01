//! Helpers for the end-to-end tests: running the built `vow` binary with a timeout,
//! temporary directories, and the reference pipeline through the library.
#![allow(dead_code)]

pub mod c;

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

pub fn root() -> PathBuf {
    vow_cli::disk::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")).expect("workspace root")
}

pub fn vow_bin() -> &'static str {
    env!("CARGO_BIN_EXE_vow")
}

/// The name of the target whose programs run here, for `--target`.
pub fn native() -> &'static str {
    vow_cli::Target::host().expect("the tests need a machine that a native target is for").name()
}

/// Whether this is an ARM64 Mac that also runs programs for Intel, with Rosetta.
pub fn rosetta() -> bool {
    static THERE: OnceLock<bool> = OnceLock::new();
    *THERE.get_or_init(|| {
        let mut arch = Command::new("arch");
        cfg!(all(target_os = "macos", target_arch = "aarch64"))
            && arch.args(["-x86_64", "/usr/bin/true"]).stderr(Stdio::null()).status().is_ok_and(|s| s.success())
    })
}

/// Whether `ulimit -v` limits the memory of a process. Where it does not, a program with a limit
/// is one that was built with it ([`build_limited`]), and `vow` itself has none.
pub const ULIMIT: bool = cfg!(target_os = "linux");

/// Writes an executable that can be started at once. Written by this process, it could not: another thread may start a process while the
/// file is open for writing, and that child holds it until its own program begins (`ETXTBSY`). `cp` is never forked again.
#[cfg(unix)]
pub fn write_executable(path: &Path, bytes: &[u8]) {
    use std::os::unix::fs::PermissionsExt;
    let temp = path.with_extension("tmp");
    std::fs::write(&temp, bytes).expect("write");
    copy_executable(&temp, path);
    let _ = std::fs::remove_file(&temp);
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).expect("chmod");
}

/// The same on Windows, where a file has no such mode and starting a process copies no handles that are not meant for it.
#[cfg(windows)]
pub fn write_executable(path: &Path, bytes: &[u8]) {
    std::fs::write(path, bytes).expect("write");
}

/// A copy of the executable `from`, for the same reason by a process of its own.
pub fn copy_executable(from: &Path, to: &Path) {
    // Removed first: macOS remembers the signature of a file that was run, and one that runs cannot be written.
    let _ = std::fs::remove_file(to);
    #[cfg(unix)]
    assert!(std::process::Command::new("cp").arg(from).arg(to).status().expect("cp").success(), "cp {} {}", from.display(), to.display());
    #[cfg(windows)]
    std::fs::copy(from, to).unwrap_or_else(|e| panic!("copy {} {}: {e}", from.display(), to.display()));
}

/// Builds `file` for this machine so that its memory cannot grow over `kib`.
pub fn build_limited(file: &Path, exe: &Path, optimize: bool, kib: u64) {
    let loaded = vow_cli::load::load(s(file), None, vow_cli::FIRST_USER_FILE).expect("read");
    let checked = vow_cli::check_loaded(vow_cli::new_checker(true, false), &loaded);
    let options = vow_backend::Options { optimize, most_memory: Some(kib << 10), ..Default::default() };
    let bytes = vow_cli::build(&checked, vow_cli::Target::host().expect("a native target"), &options);
    write_executable(exe, &bytes.unwrap_or_else(|d| panic!("{d:?}")));
}

/// A shell command that runs `exe` with at most `kib` of memory. `exe` is built again for that
/// where the system has no such limit.
pub fn limited(file: &Path, exe: &Path, optimize: bool, kib: u64) -> String {
    if ULIMIT {
        return format!("ulimit -v {kib}; ");
    }
    build_limited(file, exe, optimize, kib);
    String::new()
}

pub struct Out {
    pub status: Option<i32>,
    /// What ended it, if it has no status.
    pub signal: Option<i32>,
    pub stdout: String,
    pub stderr: String,
    pub timed_out: bool,
}

/// The cache directory every spawned `vow` uses: fresh for each test process, so a run
/// never sees verdicts from an earlier build, and shared within the process, so the
/// tests exercise warm and concurrent use.
pub fn cache_dir() -> &'static Path {
    static DIR: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    DIR.get_or_init(|| {
        let tmp = Path::new(env!("CARGO_TARGET_TMPDIR"));
        // Nothing removes the directory of a process that ends, so the next one does.
        for old in std::fs::read_dir(tmp).into_iter().flatten().flatten() {
            let name = old.file_name();
            let pid = name.to_str().and_then(|n| n.strip_prefix("vow-cache-")).filter(|n| n.parse::<u32>().is_ok());
            if pid.is_some_and(|pid| Path::new("/proc/self").exists() && !Path::new("/proc").join(pid).exists()) {
                let _ = std::fs::remove_dir_all(old.path());
            }
        }
        let dir = tmp.join(format!("vow-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        dir
    })
}

/// Runs a command, killing it after `limit`, or after [`PATIENCE`] when that is longer: what a test has to say about time it measures itself.
/// On Linux that is processor time, and six times as much by the clock.
pub fn run_cmd(cmd: &mut Command, limit: Duration) -> Out {
    run_child(cmd.stdin(Stdio::null()), Limit::Patient(limit), |_| ())
}

/// Runs a command that may well have no end, and kills it after exactly `limit` by the clock.
pub fn run_until(cmd: &mut Command, limit: Duration) -> Out {
    run_child(cmd.stdin(Stdio::null()), Limit::Exact(limit), |_| ())
}

/// The same, with a thread that has the standard input of the program, a pipe.
pub fn run_fed(cmd: &mut Command, limit: Duration, feed: fn(std::process::ChildStdin)) -> Out {
    run_child(cmd.stdin(Stdio::piped()), Limit::Patient(limit), move |child| {
        let stdin = child.stdin.take().expect("stdin");
        std::thread::spawn(move || feed(stdin));
    })
}

/// When a command is killed.
enum Limit {
    /// It has an end, and is only killed when something is wrong: see [`run_cmd`].
    Patient(Duration),
    Exact(Duration),
}

fn run_child(cmd: &mut Command, limit: Limit, started: impl FnOnce(&mut std::process::Child)) -> Out {
    if !cmd.get_envs().any(|(name, _)| name == vow_cli::CACHE_DIR_VAR) {
        cmd.env(vow_cli::CACHE_DIR_VAR, cache_dir());
    }
    // Whoever runs the tests may ask Node, Bun and Deno for colours, also where they write into a pipe.
    for name in ["FORCE_COLOR", "CLICOLOR_FORCE"] {
        if !cmd.get_envs().any(|(n, _)| n == name) {
            cmd.env_remove(name);
        }
    }
    // As in `vow test`: on macOS a program would inherit the pipes that another thread is making for its own.
    let alone = vow_cli::testing::alone();
    let mut child = cmd.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap_or_else(|e| panic!("cannot spawn {cmd:?}: {e}"));
    drop(alone);
    started(&mut child);
    let mut so = child.stdout.take().expect("stdout");
    let mut se = child.stderr.take().expect("stderr");
    let t1 = std::thread::spawn(move || {
        let mut s = Vec::new();
        let _ = so.read_to_end(&mut s);
        s
    });
    let t2 = std::thread::spawn(move || {
        let mut s = Vec::new();
        let _ = se.read_to_end(&mut s);
        s
    });
    let start = Instant::now();
    let over = |id: u32| {
        let ran = start.elapsed();
        match limit {
            Limit::Exact(limit) => ran > limit,
            Limit::Patient(limit) => {
                let limit = limit.max(PATIENCE);
                ran > limit && (worked(id).is_none_or(|w| w > limit) || ran > 6 * limit)
            }
        }
    };
    let mut timed_out = false;
    let status = loop {
        match child.try_wait().expect("wait") {
            Some(s) => break s,
            None if over(child.id()) => {
                timed_out = true;
                let _ = child.kill();
                break child.wait().expect("wait after kill");
            }
            None => std::thread::sleep(Duration::from_millis(5)),
        }
    };
    let stdout = String::from_utf8_lossy(&t1.join().unwrap_or_default()).into_owned();
    let stderr = String::from_utf8_lossy(&t2.join().unwrap_or_default()).into_owned();
    #[cfg(unix)]
    let signal = std::os::unix::process::ExitStatusExt::signal(&status);
    #[cfg(not(unix))]
    let signal = None;
    Out { status: status.code(), signal, stdout, stderr, timed_out }
}

/// The processor time of a process and of those that it waited for. A program without an end uses it up, and a machine with a lot to do gives
/// others little of it. `None` where the system does not say it like this.
fn worked(pid: u32) -> Option<Duration> {
    let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    // The name of the program is in parentheses and can have any signs. The fields after it begin with the third.
    let fields: Vec<&str> = stat.rsplit_once(')')?.1.split_whitespace().collect();
    let ticks: u64 = fields.get(11..15)?.iter().filter_map(|f| f.parse::<u64>().ok()).sum();
    Some(Duration::from_millis(ticks * 10))
}

/// How long a test waits for what has to come. When that is over it never comes: a busy machine takes less.
pub const PATIENCE: Duration = Duration::from_secs(300);

pub fn vow(args: &[&str]) -> Out {
    run_cmd(Command::new(vow_bin()).args(args), PATIENCE)
}

/// The command that runs a WebAssembly module as a program (`tests/program.mjs`) in `engine`, one of [`engines`].
pub fn in_engine(engine: &str, module: &Path) -> Command {
    let mut c = Command::new(engine);
    if engine == "deno" {
        c.args(["run", "--quiet", "--no-lock", "-A"]);
    }
    c.arg(root().join("crates/cli/tests/program.mjs")).arg(module);
    c
}

/// Node, and Bun and Deno where they are installed.
pub fn engines() -> &'static [&'static str] {
    static FOUND: std::sync::OnceLock<Vec<&str>> = std::sync::OnceLock::new();
    FOUND.get_or_init(|| {
        let there = |name: &&str| {
            let there = Command::new(name).arg("--version").stdout(Stdio::null()).stderr(Stdio::null()).status().is_ok_and(|s| s.success());
            if !there {
                println!("skipped: {name} is not installed, so no program with threads runs there");
            }
            there
        };
        std::iter::once("node").chain(["bun", "deno"].into_iter().filter(there)).collect()
    })
}

/// A fresh, empty directory under the target directory, removed on drop.
pub struct TempDir(pub PathBuf);

impl TempDir {
    pub fn new(tag: &str) -> TempDir {
        static COUNTER: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = COUNTER.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        let dir = std::env::temp_dir().join(format!("vow-test-{}-{tag}-{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("temp dir");
        TempDir(dir)
    }

    pub fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

pub fn s(p: &Path) -> &str {
    p.to_str().expect("utf-8 path")
}

/// `.vow` files directly in `dir`, sorted.
pub fn vow_files(dir: &Path) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "vow"))
        .collect();
    v.sort();
    v
}

/// Parses `json` with Node and evaluates `expr` (with the document bound to `j`),
/// returning what it prints.
pub fn node_json(json: &str, expr: &str) -> String {
    let dir = TempDir::new("json");
    let file = dir.path("doc.json");
    std::fs::write(&file, json).expect("write json");
    let script = format!("const j = JSON.parse(require('fs').readFileSync(process.argv[1], 'utf8')); console.log({expr});");
    let out = run_cmd(Command::new("node").arg("-e").arg(script).arg(&file), Duration::from_secs(60));
    assert_eq!(out.status, Some(0), "node rejected the JSON: {}\n{json}", out.stderr);
    out.stdout.trim_end().to_string()
}

/// What the program `text` does natively, optimised and not, and as WebAssembly in Node. All three do the same.
pub fn everywhere(name: &str, text: &str) -> Out {
    let dir = TempDir::new(name);
    let main = dir.path("main.vow");
    std::fs::write(&main, text).expect("write");
    let out = vow(&["run", s(&main)]);
    assert_eq!(out.status, Some(0), "{name}: {}", out.stderr);
    let plain = vow(&["run", s(&main), "--no-opt"]);
    assert_eq!((&plain.stdout, plain.status), (&out.stdout, out.status), "{name} without the optimiser");
    let module = dir.path("m.wasm");
    let built = vow(&["build", s(&main), "--target", "wasm", "-o", s(&module)]);
    assert_eq!(built.status, Some(0), "{name}: {}", built.stderr);
    let runner = root().join("crates/cli/tests/run_wasm.mjs");
    let wasm = run_cmd(Command::new("node").arg(runner).arg(&module), Duration::from_secs(100));
    assert_eq!((wasm.stdout, wasm.status), (format!("{}main: 0\n", out.stdout), Some(0)), "{name} in Node: {}", wasm.stderr);
    out
}
