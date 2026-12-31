//! Running programs that use the outside world: in the interpreter with its in-memory world,
//! as native executables, optimised and not, and as WebAssembly under Node.
#![allow(dead_code)]

use std::collections::HashMap;
use std::ffi::OsStr;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};
use vow_backend::{Exit, Interpreter, World};

pub fn root() -> PathBuf {
    vow_cli::disk::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")).expect("workspace root")
}

/// A fresh, empty directory, removed on drop.
pub struct Dir(pub PathBuf);

impl Dir {
    pub fn new(tag: &str) -> Dir {
        static COUNTER: AtomicUsize = AtomicUsize::new(0);
        let n = COUNTER.fetch_add(1, Ordering::SeqCst);
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("io-{}-{tag}-{n}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("temporary directory");
        Dir(dir)
    }

    pub fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Target {
    Native,
    /// Native without the optimiser.
    Plain,
    Wasm,
    /// WebAssembly as `vow build` makes it, loaded by `web/vow.js`: a program with sockets has threads there.
    Loaded,
    /// WebAssembly for a host of WASI, which is Node here.
    Wasi,
    /// A component for a host of WASI 0.2, in the `wasmtime` that `VOW_WASMTIME` names.
    Wasmtime,
    /// The same in Node, by the `jco` that `VOW_JCO` names.
    Jco,
}

/// The hosts of WASI 0.2 that are there.
pub fn hosts_of_two() -> Vec<Target> {
    let there = |name: &str, target| std::env::var_os(name).map(|_| target);
    let all: Vec<Target> = [there("VOW_WASMTIME", Target::Wasmtime), there("VOW_JCO", Target::Jco)].into_iter().flatten().collect();
    if all.is_empty() {
        println!("skipped for WASI 0.2: neither VOW_WASMTIME nor VOW_JCO names a host");
    }
    all
}

pub const TARGETS: [Target; 3] = [Target::Native, Target::Plain, Target::Wasm];
/// For programs with neither threads nor sockets.
pub fn with_wasi() -> Vec<Target> {
    let mut all = vec![Target::Native, Target::Plain, Target::Wasm, Target::Wasi];
    all.extend(hosts_of_two());
    all
}

/// The status with which a program for a target ends that would end with `status` elsewhere: WASI 0.2 knows only whether it is 0.
pub fn status_on(target: Target, status: i32) -> i32 {
    if target.is_two() {
        i32::from(status != 0)
    } else {
        status
    }
}

impl Target {
    pub fn is_wasi(self) -> bool {
        self == Target::Wasi || self.is_two()
    }

    pub fn is_two(self) -> bool {
        matches!(self, Target::Wasmtime | Target::Jco)
    }
}

/// A checked program and what it was built to.
pub struct Program {
    path: PathBuf,
    text: String,
    ir: vow_ir::Program,
    built: Mutex<HashMap<Target, PathBuf>>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Ran {
    pub status: Option<i32>,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

impl Ran {
    pub fn text(&self) -> &str {
        std::str::from_utf8(&self.stdout).expect("text")
    }

    /// The same for output that may be anything, such as that of a script that failed.
    pub fn lossy(&self) -> String {
        String::from_utf8_lossy(&self.stdout).into_owned()
    }
}

/// The program in `path` below the repository, checked and lowered once per test process.
pub fn program(path: &str) -> &'static Program {
    let path = root().join(path);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    source(path.to_str().expect("path"), &text)
}

/// The same for a program in a string. `name` stands for its path.
pub fn source(name: &str, text: &str) -> &'static Program {
    static ALL: OnceLock<Mutex<HashMap<String, &'static Program>>> = OnceLock::new();
    let mut all = ALL.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner());
    if let Some(p) = all.get(name) {
        assert_eq!(p.text, text, "{name}: two programs with one name");
        return p;
    }
    let checked = vow_cli::check_program(vow_cli::new_checker(true, false), name, text);
    assert!(checked.ok(), "{name}: {:?}", checked.diags);
    let ir = vow_lower::lower(checked.checker.env()).unwrap_or_else(|e| panic!("{name}: {e:?}"));
    let p = Box::leak(Box::new(Program { path: name.into(), text: text.into(), ir, built: Mutex::default() }));
    all.insert(name.into(), p);
    p
}

/// How long a test waits for what has to come. When that is over it never comes: a busy machine takes less.
pub const PATIENCE: Duration = Duration::from_secs(300);

/// Waits for a child, and kills it after `limit`.
pub fn wait(child: &mut Child, limit: Duration) -> Option<i32> {
    wait_saying(child, limit, String::new)
}

/// The same; `so_far` says what is known of a child that had to be killed.
fn wait_saying(child: &mut Child, limit: Duration, so_far: impl FnOnce() -> String) -> Option<i32> {
    let start = Instant::now();
    loop {
        match child.try_wait().expect("wait") {
            Some(s) => return s.code(),
            None if start.elapsed() > limit => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("the program did not end within {limit:?}{}", so_far());
            }
            None => std::thread::sleep(Duration::from_millis(2)),
        }
    }
}

/// Reads a stream on a thread of its own. What came is there before the end, too: programs that the child started may
/// have the other end for ever.
fn collect(mut from: impl Read + Send + 'static) -> (Arc<Mutex<Vec<u8>>>, JoinHandle<()>) {
    let all = Arc::new(Mutex::new(Vec::new()));
    let to = all.clone();
    let thread = std::thread::spawn(move || {
        let mut part = [0; 65536];
        while let Ok(n @ 1..) = from.read(&mut part) {
            to.lock().expect("no panic").extend_from_slice(&part[..n]);
        }
    });
    (all, thread)
}

/// Runs a script with Node for at most so many seconds. Then `children.mjs` ends it and says what every program had said. If
/// the script does not even do that, it is killed. No program that it started is left behind: it would hold the pipes open,
/// and the test would wait for ever.
pub fn node(cmd: &mut Command, seconds: u64) -> Ran {
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(cmd, 0);
    let mut child = cmd
        .env("LIMIT_MS", (seconds * 1000).to_string())
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("cannot start {cmd:?}: {e}"));
    let collect = |mut from: Box<dyn Read + Send>| {
        std::thread::spawn(move || {
            let mut v = Vec::new();
            let _ = from.read_to_end(&mut v);
            v
        })
    };
    let out = collect(Box::new(child.stdout.take().expect("stdout")));
    let err = collect(Box::new(child.stderr.take().expect("stderr")));
    let start = Instant::now();
    let limit = Duration::from_secs(seconds + 20);
    let mut status = None;
    while status.is_none() && start.elapsed() < limit {
        status = child.try_wait().expect("wait");
        std::thread::sleep(Duration::from_millis(5));
    }
    // Windows finds the programs by the script that started them, as long as it runs.
    let end = if cfg!(windows) { format!("taskkill /T /F /PID {}", child.id()) } else { format!("kill -9 -{}", child.id()) };
    let shell = if cfg!(windows) { ["cmd", "/C"] } else { ["sh", "-c"] };
    if cfg!(unix) || status.is_none() {
        let _ = Command::new(shell[0]).args([shell[1], &end]).stdout(Stdio::null()).stderr(Stdio::null()).status();
    }
    let _ = child.wait();
    let mut ran = Ran { status: status.and_then(|s| s.code()), stdout: out.join().expect("stdout"), stderr: err.join().expect("stderr") };
    if status.is_none() {
        ran.stderr.extend_from_slice(format!("killed after {limit:?}\n").as_bytes());
    }
    ran
}

/// Writes a program as a component beside `out`, and what the host makes of it to `out`.
pub fn build_two(checked: &vow_cli::Checked, out: &Path, target: Target, options: &vow_backend::Options) -> PathBuf {
    let c = vow_cli::component::build_program(checked, "prog", options).unwrap_or_else(|e| panic!("{e:?}"));
    let component = out.with_extension("component");
    std::fs::write(&component, c.bytes).expect("write");
    let host = |name| Command::new(std::env::var_os(name).expect("a host"));
    let ran = match target {
        Target::Wasmtime => run(host("VOW_WASMTIME").args(["compile", "-o"]).arg(out).arg(&component), b""),
        _ => run(
            host("VOW_JCO").arg("transpile").arg(&component).args(["--name", "prog", "--instantiation", "sync", "-q", "-o"]).arg(out),
            b"",
        ),
    };
    assert_eq!(ran.status, Some(0), "{}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
    out.into()
}

/// A command that runs what [`build_two`] made, with the network and these directories: `PATH`, or `NAME=PATH` for another name in the program.
pub fn two(built: &Path, target: Target, dirs: &[&str]) -> Command {
    let named = |d: &str| d.split_once('=').map_or((d.to_owned(), d.to_owned()), |(name, path)| (name.into(), path.into()));
    if target == Target::Wasmtime {
        let mut c = Command::new(std::env::var_os("VOW_WASMTIME").expect("wasmtime"));
        c.args(["run", "--allow-precompiled", "-S", "inherit-env,inherit-network,allow-ip-name-lookup"]);
        for (name, path) in dirs.iter().map(|d| named(d)) {
            c.args(["--dir", &format!("{path}::{name}")]);
        }
        c.arg(built);
        return c;
    }
    // Beside `.bin`, where the command is.
    let shim = PathBuf::from(std::env::var_os("VOW_JCO").expect("jco"));
    let shim = shim.parent().and_then(Path::parent).expect("a directory").join("@bytecodealliance/preview2-shim");
    let mut c = Command::new("node");
    c.arg(root().join("crates/cli/tests/run_wasi2.mjs")).arg(built).arg(shim);
    let dirs: Vec<String> = dirs.iter().map(|d| named(d)).map(|(name, path)| format!("{name}={path}")).collect();
    c.env("WASI_DIRS", dirs.join(","));
    c
}

/// Runs a command with this standard input and collects what it writes.
pub fn run(cmd: &mut Command, stdin: &[u8]) -> Ran {
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("cannot start {cmd:?}: {e}"));
    let mut input = child.stdin.take().expect("stdin");
    let (out, reads) = collect(child.stdout.take().expect("stdout"));
    let (err, reads_errors) = collect(child.stderr.take().expect("stderr"));
    let status = std::thread::scope(|scope| {
        scope.spawn(move || {
            // The program may end without reading everything.
            let _ = input.write_all(stdin);
        });
        wait_saying(&mut child, PATIENCE, || {
            // What was written before it was killed is on its way.
            std::thread::sleep(Duration::from_millis(200));
            let text = |v: &Mutex<Vec<u8>>| String::from_utf8_lossy(&v.lock().expect("no panic")).into_owned();
            format!(": {cmd:?}\nIts output so far:\n{}\nits errors:\n{}", text(&out), text(&err))
        })
    });
    reads.join().expect("stdout");
    reads_errors.join().expect("stderr");
    let all = |v: &Mutex<Vec<u8>>| std::mem::take(&mut *v.lock().expect("no panic"));
    let (stdout, stderr) = (all(&out), all(&err));
    Ran { status, stdout, stderr }
}

impl Program {
    /// Runs `main` in the interpreter, in the world that `setup` makes.
    pub fn interpret_raw(&self, setup: impl FnOnce(&mut World)) -> (Interpreter<'_, 'static>, Exit) {
        self.interpret_order(None, setup)
    }

    /// The same, with its threads in the order that belongs to this number.
    pub fn interpret_order(&self, order: Option<u64>, setup: impl FnOnce(&mut World)) -> (Interpreter<'_, 'static>, Exit) {
        let mut it = Interpreter::new(&self.ir).expect("valid program");
        it.set_fuel(4_000_000_000);
        if let Some(seed) = order {
            it.set_schedule(seed);
        }
        setup(it.world_mut());
        let exit = it.run_main().unwrap_or_else(|e| panic!("{}: {e}", self.path.display()));
        (it, exit)
    }

    /// The same; the program must return, and then have neither a heap block nor a handle.
    pub fn interpret(&self, setup: impl FnOnce(&mut World)) -> (Interpreter<'_, 'static>, i64) {
        self.interpret_in(None, setup)
    }

    /// The same with at most `steps` steps, see `Interpreter::set_steps`: what `steps` of the interpreter gives afterwards is left of them.
    pub fn interpret_counted(&self, steps: u64, setup: impl FnOnce(&mut World)) -> (Interpreter<'_, 'static>, i64) {
        let mut it = Interpreter::new(&self.ir).expect("valid program");
        it.set_fuel(4_000_000_000);
        it.set_steps(steps);
        setup(it.world_mut());
        let exit = it.run_main().unwrap_or_else(|e| panic!("{}: {e}", self.path.display()));
        let Exit::Return(result) = exit else { panic!("{}: {exit:?}", self.path.display()) };
        (it, result)
    }

    /// Both together.
    pub fn interpret_in(&self, order: Option<u64>, setup: impl FnOnce(&mut World)) -> (Interpreter<'_, 'static>, i64) {
        let (it, exit) = self.interpret_order(order, setup);
        let Exit::Return(result) = exit else { panic!("{}: {exit:?}", self.path.display()) };
        if let Some(live) = it.memory().get(16..24) {
            let live = i64::from_le_bytes(live.try_into().expect("8 bytes"));
            assert_eq!(live, 0, "{}: heap blocks live after `main`", self.path.display());
        }
        assert_eq!(it.world().open_handles(), 0, "{}: handles open after `main`", self.path.display());
        (it, result)
    }

    /// The built program.
    pub fn build(&self, target: Target) -> PathBuf {
        let mut built = self.built.lock().unwrap_or_else(|e| e.into_inner());
        built
            .entry(target)
            .or_insert_with(|| {
                static COUNTER: AtomicUsize = AtomicUsize::new(0);
                let n = COUNTER.fetch_add(1, Ordering::SeqCst);
                let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("io-programs");
                std::fs::create_dir_all(&dir).expect("directory");
                // Other programs start this one, and on Windows some want the end of the name.
                let end = if target == Target::Wasm { "" } else { std::env::consts::EXE_SUFFIX };
                let out = dir.join(format!("{}-{n}{end}", std::process::id()));
                let options = vow_backend::Options { optimize: target != Target::Plain, ..Default::default() };
                if target.is_two() {
                    let name = self.path.to_str().expect("path");
                    return build_two(&vow_cli::check_program(vow_cli::new_checker(true, false), name, &self.text), &out, target, &options);
                }
                if matches!(target, Target::Loaded | Target::Wasi) {
                    let name = self.path.to_str().expect("path");
                    let checked = vow_cli::check_program(vow_cli::new_checker(true, false), name, &self.text);
                    let of = if target == Target::Wasi { vow_cli::Target::Wasi } else { vow_cli::Target::Wasm };
                    std::fs::write(&out, vow_cli::build(&checked, of, &options).expect("build")).expect("write");
                    return out;
                }
                let bytes = match target {
                    Target::Wasm => vow_backend::emit_wasm(&self.ir, &options),
                    _ => vow_backend::emit_native(&self.ir, &options, vow_backend::Target::host().expect("a native target")),
                };
                write_executable(&out, &bytes.expect("emit"));
                out
            })
            .clone()
    }

    /// A command that runs the program; arguments can be added.
    pub fn command(&self, target: Target) -> Command {
        let built = self.build(target);
        if target == Target::Wasm {
            let mut c = Command::new("node");
            c.arg(root().join("crates/cli/tests/run_wasm.mjs")).arg(built);
            c
        } else if target == Target::Wasi {
            // The first argument of a host is the name of the program. Without the warning that this part of Node may change.
            let mut c = Command::new("node");
            // And without what makes `node:wasi` of Node 22 end with a segmentation fault now and then: docs/WEB.md, "A module for WASI".
            c.args(["--no-warnings", "--no-turbo-fast-api-calls"]).arg(root().join("crates/cli/tests/run_wasi.mjs")).arg(built);
            c
        } else if target.is_two() {
            two(&built, target, &[".", "/"])
        } else if target == Target::Loaded {
            // `VOW_ENGINE`: `bun`, or `deno run -A`.
            let engine = std::env::var("VOW_ENGINE").unwrap_or("node".into());
            let mut words = engine.split(' ');
            let mut c = Command::new(words.next().expect("an engine"));
            c.args(words).arg(root().join("crates/cli/tests/program.mjs")).arg(built);
            c
        } else {
            Command::new(built)
        }
    }

    /// Runs the program in `dir`. The status of the WebAssembly module is taken from the
    /// line that the runner adds.
    pub fn run<S: AsRef<OsStr>>(&self, target: Target, args: &[S], stdin: &[u8], dir: &Path) -> Ran {
        let mut ran = run(self.command(target).args(args).current_dir(dir), stdin);
        if target == Target::Wasm {
            assert_eq!(ran.status, Some(0), "{}: node: {}", self.path.display(), String::from_utf8_lossy(&ran.stderr));
            let at = ran.stdout.len() - 1;
            let start = ran.stdout[..at].windows(6).rposition(|w| w == b"main: ").expect("main line");
            let result: i64 = std::str::from_utf8(&ran.stdout[start + 6..at]).expect("number").parse().expect("number");
            ran.stdout.truncate(start);
            ran.status = Some((result & 255) as i32);
        }
        ran
    }
}

/// Whether `f` is ever done within `limit`: what waits for longer is not, and on a busy machine only some of the tries take that long.
pub fn within(limit: Duration, mut f: impl FnMut()) -> bool {
    (0..20).any(|_| {
        let start = Instant::now();
        f();
        start.elapsed() < limit
    })
}

/// Runs `exe` in `dir`, which may use a processor for so many seconds. Little goes in and comes out. Without a status it used more.
#[cfg(unix)]
pub fn run_for(seconds: u32, exe: &Path, args: &[&str], dir: &Path, stdin: &[u8]) -> Ran {
    let limit = format!("ulimit -t {seconds}; exec \"$0\" \"$@\"");
    run(Command::new("bash").arg("-c").arg(limit).arg(exe).args(args).current_dir(dir), stdin)
}

/// The same. A `bash` that is found here may be that of a Linux which is not installed.
#[cfg(windows)]
pub fn run_for(seconds: u32, exe: &Path, args: &[&str], dir: &Path, stdin: &[u8]) -> Ran {
    let (piped, limit) = (Stdio::piped, Duration::from_secs(seconds.into()));
    let mut child = Command::new(exe).args(args).current_dir(dir).stdin(piped()).stdout(piped()).stderr(piped()).spawn().expect("start");
    // The program may end without reading everything.
    let _ = child.stdin.take().expect("stdin").write_all(stdin);
    let start = Instant::now();
    while child.try_wait().expect("wait").is_none() {
        // One that waits for ever uses no processor.
        let waits = start.elapsed() > PATIENCE;
        if waits || usage(&child).0 > limit {
            child.kill().expect("kill");
        }
        assert!(!waits, "it is there after {PATIENCE:?}");
        std::thread::sleep(Duration::from_millis(5));
    }
    let used = usage(&child).0;
    let out = child.wait_with_output().expect("output");
    assert!(used <= limit, "it used a processor for {used:?}");
    Ran { status: out.status.code(), stdout: out.stdout, stderr: out.stderr }
}

/// For how long `child` used a processor, and how many handles it has.
#[cfg(windows)]
pub fn usage(child: &Child) -> (Duration, u32) {
    use std::os::windows::io::{AsRawHandle, RawHandle};
    extern "system" {
        fn GetProcessTimes(process: RawHandle, made: *mut u64, ended: *mut u64, kernel: *mut u64, user: *mut u64) -> i32;
        fn GetProcessHandleCount(process: RawHandle, count: *mut u32) -> i32;
    }
    let process = child.as_raw_handle();
    let (mut made, mut ended, mut kernel, mut user, mut handles) = (0, 0, 0, 0, 0);
    // SAFETY: the handle is open as long as `child` is there, each of the four has room for a `FILETIME`, which is 64 bits in
    // steps of 100 ns, and `handles` for the count. One that has ended has no handles, which is an error that leaves 0.
    let ok = unsafe {
        GetProcessHandleCount(process, &mut handles);
        GetProcessTimes(process, &mut made, &mut ended, &mut kernel, &mut user)
    };
    assert!(ok != 0, "{}", std::io::Error::last_os_error());
    (Duration::from_nanos((kernel + user) * 100), handles)
}

/// Writes an executable that no other thread's child process holds open for writing: a
/// child forked between the write and the close would make starting it fail with `ETXTBSY`.
#[cfg(unix)]
pub fn write_executable(path: &Path, bytes: &[u8]) {
    use std::os::unix::fs::PermissionsExt;
    let temp = path.with_extension("tmp");
    std::fs::write(&temp, bytes).expect("write");
    let status = Command::new("cp").arg(&temp).arg(path).status().expect("cp");
    assert!(status.success());
    let _ = std::fs::remove_file(&temp);
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).expect("chmod");
}

#[cfg(windows)]
pub fn write_executable(path: &Path, bytes: &[u8]) {
    std::fs::write(path, bytes).expect("write");
}

/// SplitMix64: test data that is the same on every run.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number below `n`, which is not 0.
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    pub fn pick<'a, T>(&mut self, from: &'a [T]) -> &'a T {
        &from[self.below(from.len())]
    }
}

/// What a run of a program in the interpreter's world came to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub result: i64,
    pub output: Vec<u8>,
    /// What `inspect` found in the world.
    pub world: Vec<Vec<u8>>,
}

/// Runs a program in a world where one operation fails: every operation once, with each of
/// some errors, and once more with every transfer cut short. It must always return, without
/// a heap block or a handle left ([`Program::interpret`] checks that). When the operation was only
/// interrupted, or transfers were short, everything must be as in a world where all goes
/// well; `inspect` says what everything is. `check` looks at the outcome after an error: the
/// first argument is that of the good run.
pub fn with_faults(
    p: &Program,
    errors: &[i64],
    setup: impl Fn(&mut World),
    inspect: impl Fn(&World) -> Vec<Vec<u8>>,
    check: impl Fn(&Outcome, &Outcome, &str),
) -> Outcome {
    let run = |change: &dyn Fn(&mut World)| {
        let (it, result) = p.interpret(|w| {
            setup(w);
            change(w);
        });
        (Outcome { result, output: it.output().to_vec(), world: inspect(it.world()) }, it.world().operations())
    };
    let (good, operations) = run(&|_| {});
    assert!(operations > 0);
    for bytes in [1, 3, 1000] {
        let (short, _) = run(&|w| w.limit_transfers(bytes));
        assert_eq!(short, good, "{}: transfers of {bytes} bytes", p.path.display());
    }
    for at in 0..operations {
        let (interrupted, _) = run(&|w| w.fail_at(at, 4));
        assert_eq!(interrupted, good, "{}: operation {at} of {operations} interrupted", p.path.display());
        for error in errors {
            let (failed, _) = run(&|w| w.fail_at(at, *error));
            check(&good, &failed, &format!("{}: operation {at} of {operations} failed with {error}", p.path.display()));
        }
    }
    good
}

/// A server for one connection, from which it reads nothing for a while. Its port, and how many bytes came until the end.
pub fn slow_server() -> (u16, std::sync::mpsc::Receiver<std::io::Result<u64>>) {
    let listener = std::net::TcpListener::bind(("127.0.0.1", 0)).expect("listen");
    let port = listener.local_addr().expect("address").port();
    let (told, came) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let count = || {
            let (mut c, _) = listener.accept()?;
            std::thread::sleep(Duration::from_millis(300));
            c.set_read_timeout(Some(Duration::from_secs(20)))?;
            std::io::copy(&mut c, &mut std::io::sink())
        };
        let _ = told.send(count());
    });
    (port, came)
}
