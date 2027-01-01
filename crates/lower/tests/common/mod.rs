//! Shared harness: checks `.vow` sources against the real standard library, lowers them,
//! and runs them on the reference interpreter (with leak checks), under Node 22 as
//! WebAssembly, and as an executable for the machine the tests run on.
#![allow(dead_code)]

#[path = "../../../backend/tests/common/race.rs"]
pub mod race;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vow_backend::{Exit, Interpreter, Options, Target, Vectors};
use vow_core::{Diag, Overflow};
use vow_ir::Program;
use vow_kernel::Env;
use vow_lower::runtime::{LIVE_BLOCKS, LIVE_BYTES};
use vow_syntax::{parse_file, Globals, ParseOptions};

pub fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Checks the standard library and then `files` (in order, each seeing the earlier
/// ones; `std/NAME.vow` stands for that module). Returns the environment or every
/// diagnostic.
pub fn check_files(files: &[&str]) -> Result<Env, Vec<Diag>> {
    check_in(Env::new(), files).map(|(_, env)| env)
}

/// The same with what is known of the names, in an environment that can be set to go on behind some errors.
pub fn check_in(mut env: Env, files: &[&str]) -> Result<(Globals, Env), Vec<Diag>> {
    let mut globals = Globals::with_builtins();
    let builtins = std::fs::read_to_string(repo().join("std/builtins.vow")).expect("std/builtins.vow");
    let std = std::fs::read_to_string(repo().join("std/std.vow")).expect("std/std.vow");
    let mut all: Vec<(String, bool)> = vec![(builtins, true), (std, true)];
    // The modules use the lemmas of this one.
    let eq = files.iter().any(|f| f.starts_with("std/")).then_some("std/eq.vow");
    all.extend(eq.iter().chain(files).map(|f| match f.strip_prefix("std/") {
        Some(_) => (std::fs::read_to_string(repo().join(f)).expect("a module of the library"), true),
        None => (f.to_string(), false),
    }));
    for (i, (src, allow_builtin)) in all.iter().enumerate() {
        let opts = ParseOptions { allow_builtin: *allow_builtin, visible: None };
        if *allow_builtin {
            // As the compiler reads the modules that need it: a loop that counts its rounds ends because the sum is tested.
            globals.set_overflow(i as u32, Overflow::Trap);
        }
        let decls = parse_file(&mut globals, i as u32, src, &opts)?;
        let mut diags = Vec::new();
        for d in &decls {
            if let Err(e) = env.check_decl(d) {
                diags.extend(e);
            }
        }
        if !diags.is_empty() {
            return Err(diags);
        }
    }
    Ok((globals, env))
}

pub fn check(src: &str) -> Env {
    check_files(&[src]).unwrap_or_else(|d| panic!("check failed: {d:#?}"))
}

pub fn lower(src: &str) -> Program {
    let env = check(src);
    vow_lower::lower(&env).unwrap_or_else(|d| panic!("lower failed: {d:#?}"))
}

pub fn lower_err(src: &str) -> Vec<Diag> {
    let env = check(src);
    match vow_lower::lower(&env) {
        Ok(_) => panic!("expected a lowering error"),
        Err(d) => d,
    }
}

/// Asserts that lowering `src` fails with `code` (and only lowering).
pub fn rejects(src: &str, code: &str) {
    let d = lower_err(src);
    assert!(d.iter().any(|d| d.code == code), "expected {code}, got {d:#?}");
}

pub fn word(mem: &[u8], at: i64) -> i64 {
    i64::from_le_bytes(mem[at as usize..at as usize + 8].try_into().unwrap())
}

/// The result of running `main` somewhere.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub output: Vec<u8>,
    /// `main`'s result (on Linux, the exit status: its low eight bits).
    pub exit: Exit,
}

/// Runs `main` in the reference interpreter. Returns the outcome and the live block and
/// byte counters at the end.
pub fn interp_counted(p: &Program) -> (Outcome, i64, i64, usize) {
    let mut it = Interpreter::new(p).expect("valid program");
    let exit = it.run_main().expect("interpreter run");
    let mem = it.memory();
    let (blocks, bytes) = (word(mem, LIVE_BLOCKS), word(mem, LIVE_BYTES));
    (Outcome { output: it.output().to_vec(), exit }, blocks, bytes, mem.len())
}

/// Runs `main` in the interpreter and asserts that it freed everything.
pub fn interp(p: &Program) -> Outcome {
    let (o, blocks, bytes, _) = interp_counted(p);
    assert_eq!((blocks, bytes), (0, 0), "leak: {blocks} blocks, {bytes} bytes live at exit");
    o
}

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn scratch(ext: &str) -> PathBuf {
    let n = COUNTER.fetch_add(1, Ordering::SeqCst);
    PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("lower-{}-{n}.{ext}", std::process::id()))
}

const OPTS: Options = Options {
    optimize: false,
    bounds_checks: true,
    vectors: Vectors::Auto,
    most_memory: None,
    deletes_itself: false,
    validate: true,
    counts: None,
    workers: vow_backend::Workers(1),
    threads: false,
    nested: Vec::new(),
    small: false,
    stoppable: false,
    library: None,
};

/// The target whose programs run here.
pub fn host() -> Target {
    Target::host().expect("the tests need a machine that a native target is for")
}

/// Writes an executable that can be started at once. Written by this process, it could not: another thread may start a process while the
/// file is open for writing, and that child holds it until its own program begins (`ETXTBSY`). `cp` is never forked again.
#[cfg(unix)]
pub fn write_executable(path: &Path, bytes: &[u8]) {
    use std::os::unix::fs::PermissionsExt;
    let temp = path.with_extension("tmp");
    std::fs::write(&temp, bytes).expect("write");
    let _ = std::fs::remove_file(path);
    assert!(Command::new("cp").arg(&temp).arg(path).status().expect("cp").success());
    let _ = std::fs::remove_file(&temp);
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).expect("chmod");
}

/// The same on Windows, where a file has no such mode and starting a process copies no handles that are not meant for it.
#[cfg(windows)]
pub fn write_executable(path: &Path, bytes: &[u8]) {
    std::fs::write(path, bytes).expect("write");
}

/// Builds and runs the native executable. The exit is `Return(status)` (low eight bits).
pub fn native(p: &Program) -> Outcome {
    native_with(p, &OPTS)
}

pub fn native_with(p: &Program, opts: &Options) -> Outcome {
    let elf = vow_backend::emit_native(p, opts, host()).expect("emit an executable");
    let path = scratch("elf");
    std::fs::write(&path, elf).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    // Another test's thread that starts a process at this moment holds the file open for
    // writing until that process begins its program; the file cannot be run before that.
    let mut out = Command::new(&path).output();
    for _ in 0..1000 {
        if !matches!(&out, Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy) {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
        out = Command::new(&path).output();
    }
    let out = out.expect("run native executable");
    let _ = std::fs::remove_file(&path);
    let code = out.status.code().unwrap_or_else(|| panic!("killed by a signal: {:?}", out.status));
    Outcome { output: out.stdout, exit: Exit::Return(i64::from(code)) }
}

/// One call to make on a WebAssembly instance: export name and arguments.
pub type Call<'a> = (&'a str, Vec<i64>);

/// What a WebAssembly session produced.
#[derive(Clone, Debug)]
pub struct WasmSession {
    pub output: Vec<u8>,
    /// One result per call made (`Abort(code)` stops the session).
    pub exits: Vec<Exit>,
    pub live_blocks: i64,
    pub live_bytes: i64,
    pub memory_size: i64,
    pub imports: String,
    pub exports: String,
}

const NODE_RUNNER: &str = r#"
const fs = require('fs');
class VowAbort { constructor(code) { this.code = code; } }
const [wasmPath, callsJson] = process.argv.slice(2);
const calls = JSON.parse(callsJson);
const out = [];
let memory = null;
const bytesAt = (addr, len) => new Uint8Array(memory.buffer, Number(addr), Number(len));
const text = (addr, len) => Buffer.from(bytesAt(addr, len)).toString('latin1');
const vow = {
  print_i64: (x) => { out.push(Buffer.from(`${x}\n`)); },
  print_bytes: (addr, len) => { out.push(Buffer.from(bytesAt(addr >>> 0, len >>> 0))); },
  abort: (code) => { throw new VowAbort(code); },
};
// The secret of the hash maps, a new one for each instance as in web/vow.js.
crypto.getRandomValues(new BigInt64Array(5)).forEach((word, k) => { vow[`secret${k}`] = word; });
const env = {
  log: (level, addr, len) => { out.push(Buffer.from(`[${level}] ${text(addr, len)}\n`, 'latin1')); },
  show: (addr, len) => { out.push(Buffer.from(`<${text(addr, len)}>\n`, 'latin1')); },
  ints: (a, b, c) => { out.push(Buffer.from(`ints ${a} ${b} ${c}\n`)); return BigInt.asIntN(64, a * 100n + b * 10n + c); },
  flag: (b) => { out.push(Buffer.from(`flag ${b}\n`)); return b === 1n ? 10n : 20n; },
  odd: (x) => (x % 2n !== 0n) ? 1n : 0n,
  mixed: (n, addr, len, b) => { out.push(Buffer.from(`mixed ${n} ${text(addr, len)} ${b}\n`, 'latin1')); },
};
const mod = new WebAssembly.Module(fs.readFileSync(wasmPath));
const importList = WebAssembly.Module.imports(mod).map(i => `${i.module}.${i.name}`).join(',') || '-';
const exportList = WebAssembly.Module.exports(mod).map(e => e.name).join(',');
const instance = new WebAssembly.Instance(mod, { vow, env });
memory = instance.exports.memory || null;
const exits = [];
for (const [name, ...args] of calls) {
  try {
    const r = instance.exports[name](...args.map(BigInt));
    exits.push('R' + (r === undefined ? 0n : r));
  } catch (e) {
    if (e instanceof VowAbort) { exits.push('A' + e.code); break; }
    throw e;
  }
}
let blocks = 0n, bytes = 0n, size = 0;
if (memory !== null) {
  const view = new DataView(memory.buffer);
  blocks = view.getBigInt64(16, true);
  bytes = view.getBigInt64(24, true);
  size = memory.buffer.byteLength;
}
process.stdout.write(JSON.stringify({ out: Buffer.concat(out).toString('hex'), exits, blocks: String(blocks), bytes: String(bytes), size, imports: importList, exports: exportList }));
"#;

fn json_field<'a>(json: &'a str, name: &str) -> &'a str {
    let key = format!("\"{name}\":");
    let i = json.find(&key).unwrap_or_else(|| panic!("no {name} in {json}")) + key.len();
    let rest = &json[i..];
    if let Some(r) = rest.strip_prefix('"') {
        &r[..r.find('"').unwrap()]
    } else if rest.starts_with('[') {
        &rest[1..rest.find(']').unwrap()]
    } else {
        &rest[..rest.find([',', '}']).unwrap()]
    }
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// Runs a WebAssembly module under Node, making `calls`.
pub fn wasm_session(p: &Program, calls: &[Call]) -> WasmSession {
    let module = vow_backend::emit_wasm(p, &OPTS).expect("emit Wasm");
    let path = scratch("wasm");
    std::fs::write(&path, module).unwrap();
    let runner = scratch("cjs");
    std::fs::write(&runner, NODE_RUNNER).unwrap();
    let calls_json = format!(
        "[{}]",
        calls
            .iter()
            .map(|(n, args)| {
                let mut items = vec![format!("{n:?}")];
                items.extend(args.iter().map(|a| format!("\"{a}\"")));
                format!("[{}]", items.join(","))
            })
            .collect::<Vec<_>>()
            .join(",")
    );
    let out = Command::new("node")
        .arg("--stack-size=4000")
        .arg(&runner)
        .arg(&path)
        .arg(&calls_json)
        .output()
        .expect("`node` (22) must be installed for the WebAssembly tests");
    let _ = std::fs::remove_file(&path);
    let _ = std::fs::remove_file(&runner);
    assert!(out.status.success(), "node failed: {}", String::from_utf8_lossy(&out.stderr));
    let json = String::from_utf8(out.stdout).unwrap();
    let exits = json_field(&json, "exits")
        .split(',')
        .filter(|s| !s.is_empty())
        .map(|s| {
            let s = s.trim_matches('"');
            let n: i64 = s[1..].parse().unwrap();
            if s.starts_with('A') {
                Exit::Abort(n)
            } else {
                Exit::Return(n)
            }
        })
        .collect();
    WasmSession {
        output: unhex(json_field(&json, "out")),
        exits,
        live_blocks: json_field(&json, "blocks").parse().unwrap(),
        live_bytes: json_field(&json, "bytes").parse().unwrap(),
        memory_size: json_field(&json, "size").parse().unwrap(),
        imports: json_field(&json, "imports").to_string(),
        exports: json_field(&json, "exports").to_string(),
    }
}

/// Runs `main` under Node and asserts that it freed everything.
pub fn wasm(p: &Program) -> Outcome {
    let s = wasm_session(p, &[("main", vec![])]);
    assert_eq!((s.live_blocks, s.live_bytes), (0, 0), "Wasm leak");
    Outcome { output: s.output, exit: s.exits[0] }
}

/// Lowers `src` and runs `main` on all three, asserting the same output and result
/// everywhere (the native result is compared on its low eight bits) and no leak.
/// Returns the output as text and `main`'s result.
pub fn run_all_files(files: &[&str]) -> (String, i64) {
    let env = check_files(files).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    let p = vow_lower::lower(&env).unwrap_or_else(|d| panic!("lower failed: {d:#?}"));
    let here = vow_lower::lower_for(&env, host()).unwrap_or_else(|d| panic!("lower failed: {d:#?}"));
    let i = interp(&p);
    // Not `p`, which has the allocator for threads when the program has a `par let`.
    let w = wasm(&vow_lower::lower_for(&env, Target::Wasm).unwrap_or_else(|d| panic!("lower failed: {d:#?}")));
    assert_eq!(i, w, "interpreter and WebAssembly differ");
    if vow_backend::validate_for(&here, host()).is_ok() {
        assert_eq!(interp(&here), i, "the native lowering behaves differently");
        let n = native(&here);
        assert_eq!(n.output, i.output, "native output differs");
        assert_eq!(n.exit, Exit::Return(i.exit.code() & 0xFF), "native exit differs");
        // As `vow build` makes it: optimised, and without the checks of the interpreter.
        let o = native_with(&here, &Options::default());
        assert_eq!(o, n, "the optimised executable behaves differently");
    }
    let Exit::Return(code) = i.exit else { panic!("aborted: {:?}", i.exit) };
    (String::from_utf8_lossy(&i.output).into_owned(), code)
}

pub fn run_all(src: &str) -> (String, i64) {
    run_all_files(&[src])
}

/// Runs `main` only in the interpreter (for programs too slow to run thrice), with the
/// leak check.
pub fn run_interp(src: &str) -> (String, i64) {
    run_interp_files(&[src])
}

/// The same for several files, as `run_all_files` takes them.
pub fn run_interp_files(files: &[&str]) -> (String, i64) {
    let env = check_files(files).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    let i = interp(&vow_lower::lower(&env).unwrap_or_else(|d| panic!("lower failed: {d:#?}")));
    let Exit::Return(code) = i.exit else { panic!("aborted: {:?}", i.exit) };
    (String::from_utf8_lossy(&i.output).into_owned(), code)
}

/// Lowers the files and runs `main` on every target, with the leak checks, for a program whose
/// output depends on the secret of the process, which differs between them: the name of each
/// target and the output it gave. Every run must return 0.
pub fn outputs_all_files(files: &[&str]) -> Vec<(&'static str, String)> {
    let env = check_files(files).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    let lowered = |t| vow_lower::lower_for(&env, t).unwrap_or_else(|d| panic!("lower failed: {d:#?}"));
    let here = lowered(host());
    let runs = vec![
        ("interpreter", interp(&vow_lower::lower(&env).unwrap_or_else(|d| panic!("lower failed: {d:#?}")))),
        ("wasm", wasm(&lowered(Target::Wasm))),
        ("native", native(&here)),
        ("native optimised", native_with(&here, &Options::default())),
    ];
    runs.into_iter()
        .map(|(name, o)| {
            assert_eq!(o.exit, Exit::Return(0), "{name}");
            (name, String::from_utf8(o.output).expect("text"))
        })
        .collect()
}

/// Pseudo-random numbers, insertion sort in place, checked against Rust's sort.
pub fn sort_program(n: i64, seed: i64) -> String {
    format!(
        r#"
proc fill_random(n: i64, seed: i64, ghost nonneg: Eq(Bool, 0 <= n, true)) -> Array(i64, n) {{
  let a = Array.new(i64, n, 0, nonneg);
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), x: i64 = seed, arr: Array(i64, n) = a) -> Array(i64, n) {{
    if i < n with h {{
      let next = i64.rem((x * 1103515245) + 12345, 2147483648, refl(Bool, false));
      continue(i + 1, auto, next, Array.set(i64, n, arr, i, i64.rem(next, 100000, refl(Bool, false)), lo, h))
    }} else {{
      break(arr)
    }}
  }}
}}

proc isort(n: i64, a: Array(i64, n)) -> Array(i64, n) {{
  loop (i: i64 = 1, ghost ilo: Eq(Bool, 1 <= i, true) = refl(Bool, true), arr: Array(i64, n) = a) -> Array(i64, n) {{
    if i < n with hi {{
      let sorted = loop (
        j: i64 = i,
        ghost jlo: Eq(Bool, 0 <= j, true) = auto,
        ghost jhi: Eq(Bool, j < n, true) = hi,
        b: Array(i64, n) = arr,
      ) -> Array(i64, n) {{
        if 0 < j with hj {{
          let x = Array.get(i64, n, b, j - 1, auto, auto);
          let y = Array.get(i64, n, b, j, jlo, jhi);
          if y < x {{
            let b1 = Array.set(i64, n, b, j - 1, y, auto, auto);
            let b2 = Array.set(i64, n, b1, j, x, jlo, jhi);
            continue(j - 1, auto, auto, b2)
          }} else {{
            break(b)
          }}
        }} else {{
          break(b)
        }}
      }};
      continue(i + 1, auto, sorted)
    }} else {{
      break(arr)
    }}
  }}
}}

proc print_all(n: i64, ref a: Array(i64, n)) -> Unit {{
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true)) -> Unit {{
    if i < n with h {{ io.print_i64(Array.get(i64, n, a, i, lo, h)); continue(i + 1, auto) }} else {{ break(Unit.unit) }}
  }}
}}

proc main() -> i64 {{
  let a = fill_random({n}, {seed}, refl(Bool, true));
  let s = isort({n}, a);
  print_all({n}, s);
  Array.drop(i64, {n}, s);
  0
}}
"#
    )
}

pub fn expected_sorted(n: i64, seed: i64) -> String {
    let mut x = seed;
    let mut v = Vec::new();
    for _ in 0..n {
        x = x.wrapping_mul(1103515245).wrapping_add(12345) % 2147483648;
        v.push(x % 100000);
    }
    v.sort();
    v.iter().map(|x| format!("{x}\n")).collect()
}

/// Modules with threads for [`race::Machine`], by the plain and by the optimising emitter, and each
/// also with threads that sleep soon.
pub fn race_modules(p: &Program) -> Vec<race::Module> {
    let module = |optimize| {
        // There are no vector instructions with bounds checks.
        let options = Options { optimize, bounds_checks: !optimize, threads: true, ..OPTS };
        race::Module::new(&vow_backend::emit_wasm(p, &options).expect("emit Wasm"))
    };
    let quick = |mut m: race::Module| {
        m.hurry();
        m
    };
    vec![module(false), module(true), quick(module(false)), quick(module(true))]
}

/// Runs `main` in as many orders on a machine that sees every race: how each ended, what it printed,
/// and the live blocks and bytes.
pub fn race_runs(p: &Program, orders: u64) -> Vec<(race::End, String, i64, i64)> {
    let modules = race_modules(p);
    let next = AtomicU64::new(0);
    let mut runs: Vec<(u64, _)> = std::thread::scope(|scope| {
        let work = || {
            let mut runs = Vec::new();
            loop {
                let seed = next.fetch_add(1, Ordering::Relaxed);
                if seed >= orders {
                    return runs;
                }
                let module = &modules[seed as usize % modules.len()];
                let mut m = race::Machine::new(module, race::Host { seed, wakes: seed % 3 == 1, ..race::Host::default() });
                let end = m.main();
                let output = String::from_utf8_lossy(&m.output).into_owned();
                runs.push((seed, (end, output, m.word(LIVE_BLOCKS), m.word(LIVE_BYTES))));
            }
        };
        let threads: Vec<_> = (0..4).map(|_| scope.spawn(work)).collect();
        threads.into_iter().flat_map(|t| t.join().expect("a run")).collect()
    });
    runs.sort_by_key(|r| r.0);
    runs.into_iter().map(|r| r.1).collect()
}

/// Runs `main` of the last of `files` in up to `orders` orders of its threads that are decided completely
/// (`vow_backend::schedule`): each prints `want`.
#[allow(dead_code)]
pub fn in_planned_orders(name: &str, files: &[&str], orders: u64, want: &str) {
    use vow_backend::schedule::{explore, Limits, Ran, Settings};
    let test = format!("{}\nproc test.whole() -> Bool {{ main() == 0 }}\n", files[files.len() - 1]);
    let all: Vec<&str> = files[..files.len() - 1].iter().copied().chain([&*test]).collect();
    let env = check_files(&all).unwrap_or_else(|d| panic!("{name}: {d:#?}"));
    // The library comes first, with three files that are always there.
    let library: Vec<u32> = (0..files.len() as u32 + 2).collect();
    let (program, _) = vow_lower::lower_schedules(&env, "test.whole", 1, 0, &library).unwrap_or_else(|d| panic!("{name}: {d:#?}"));
    let limits = Limits { memory: 1 << 28, fuel: 50_000_000, steps: 50_000, time: std::time::Duration::from_secs(60) };
    let minute = std::time::Duration::from_secs(60);
    let settings = Settings { orders, seed: 0, time: minute, shrink: minute / 3, limits };
    let passes = |r: &Ran| r.end == vow_backend::schedule::End::Returned(1) && r.output == want.as_bytes();
    let found = on_one_processor(|| explore(&program, &settings, &passes, &mut || {}).expect("a valid program"));
    println!("{name}: {} orders, all {}, {:?}", found.orders, found.all, found.elapsed);
    if let Some(f) = found.failed {
        panic!("{name}: {:?} and {:?} with {:?}: {:#?}", f.ran.end, String::from_utf8_lossy(&f.ran.output), f.ran.tape, f.ran.steps);
    }
}

/// Runs `f`, whose threads take turns, on the processor where this thread is: that is many times faster than waking another
/// one for every turn.
#[allow(dead_code)]
pub fn on_one_processor<T>(f: impl FnOnce() -> T) -> T {
    #[cfg(target_os = "linux")]
    {
        extern "C" {
            fn sched_getaffinity(thread: i32, size: usize, processors: *mut u64) -> i32;
            fn sched_setaffinity(thread: i32, size: usize, processors: *const u64) -> i32;
            fn sched_getcpu() -> i32;
        }
        let (mut all, mut one) = ([0u64; 128], [0u64; 128]);
        // SAFETY: the calls read and write arrays of the size that they are told.
        unsafe {
            sched_getaffinity(0, 1024, all.as_mut_ptr());
            let here = sched_getcpu().max(0) as usize;
            one[here / 64] = 1 << (here % 64);
            sched_setaffinity(0, 1024, one.as_ptr());
        }
        let result = f();
        // SAFETY: as above.
        unsafe { sched_setaffinity(0, 1024, all.as_ptr()) };
        result
    }
    #[cfg(not(target_os = "linux"))]
    f()
}

/// What `derive (eq, show)` calls for a field of each of these types, which refine `i64`: the name, and its parameters.
#[allow(dead_code)]
pub fn eq_and_show(types: &[(&str, &[&str])]) -> String {
    let mut s = String::new();
    for (name, params) in types {
        let declared: String = params.iter().map(|p| format!("{p}: i64, ")).collect();
        let whole = if params.is_empty() { name.to_string() } else { format!("{name}({})", params.join(", ")) };
        s += &format!("fn {name}.eq({declared}a: {whole}, b: {whole}) -> Bool {{ a == b }}\n");
        s += &format!("fn {name}.show({declared}a: {whole}) -> Str {{ Str.from_i64(a) }}\n");
    }
    s
}
