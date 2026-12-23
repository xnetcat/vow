//! `vow check | build | run`. Exit status: 0 success, 1 diagnostics, 2 usage or IO error;
//! `vow run` exits with the program's own status, or 125 when the program does not check
//! or build and 126 when its input cannot be read or its executable cannot be written or
//! started.

use std::ffi::OsString;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use vow_cli::json::Json;
use vow_cli::{build, check_loaded, load, new_checker, new_checker_with, render, Checked, DeclChecker, Target, FIRST_USER_FILE};
use vow_core::Diag;

const USAGE: &str = "\
usage:
  vow check FILE [--json] [--no-cache] [--no-recheck]
  vow build FILE --target wasm|linux-x86_64 [-o OUT] [--json] [--no-cache] [--no-recheck] [--no-opt]
  vow run FILE [--no-cache] [--no-recheck] [--no-opt] [-- ARG...]
FILE is the root file; the files it imports are loaded with it. Every declaration is
checked by the kernel and re-checked by an independent second checker; it is accepted
only when both accept it (linear ownership is checked by the kernel's ownership checker
only).
--json        print one JSON document on stdout instead of text
--no-cache    check every declaration, reading and writing no proof cache
--no-recheck  check with the kernel alone, without the second checker
--no-opt      do not optimise the generated code
-- ARG...     arguments for the program (`env.args` of std/env.vow)
exit status: 0 ok, 1 diagnostics, 2 usage or IO error. `vow run` exits with the
program's status (main's result, low 8 bits), or 125 if the program does not check or
build, 126 if FILE cannot be read or the executable cannot be written or started";

/// `vow run` statuses that are not the program's own.
const RUN_NOT_BUILT: u8 = 125;
const RUN_NOT_STARTED: u8 = 126;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Cmd {
    Check,
    Build,
    Run,
}

struct Args {
    cmd: Cmd,
    file: String,
    json: bool,
    no_cache: bool,
    no_recheck: bool,
    no_opt: bool,
    target: Option<Target>,
    out: Option<String>,
    /// What follows `--`, for the program that `vow run` starts.
    program_args: Vec<OsString>,
}

fn parse_args(mut argv: Vec<OsString>) -> Result<Args, String> {
    // The program's arguments are any bytes; vow's own must be text.
    let mut program_args = Vec::new();
    if argv.first().is_some_and(|a| a == "run") {
        if let Some(i) = argv.iter().position(|a| a == "--") {
            program_args = argv.split_off(i + 1);
            argv.pop();
        }
    }
    let text = |a: OsString| a.into_string().map_err(|a| format!("not valid UTF-8: `{}`", a.to_string_lossy()));
    let argv = argv.into_iter().map(text).collect::<Result<Vec<String>, String>>()?;
    let cmd = match argv.first().map(String::as_str) {
        Some("check") => Cmd::Check,
        Some("build") => Cmd::Build,
        Some("run") => Cmd::Run,
        Some(other) => return Err(format!("unknown command `{other}`")),
        None => return Err("missing command".into()),
    };
    let mut args =
        Args { cmd, file: String::new(), json: false, no_cache: false, no_recheck: false, no_opt: false, target: None, out: None, program_args };
    let mut file = None;
    let mut it = argv[1..].iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--json" if cmd != Cmd::Run => args.json = true,
            "--no-cache" => args.no_cache = true,
            "--no-recheck" => args.no_recheck = true,
            "--no-opt" if cmd != Cmd::Check => args.no_opt = true,
            "--target" if cmd == Cmd::Build => {
                args.target = Some(match it.next().map(String::as_str) {
                    Some("wasm") => Target::Wasm,
                    Some("linux-x86_64") => Target::LinuxX86_64,
                    Some(t) => return Err(format!("unknown target `{t}`; expected wasm or linux-x86_64")),
                    None => return Err("--target needs a value".into()),
                })
            }
            "-o" if cmd == Cmd::Build => match it.next() {
                Some(o) => args.out = Some(o.clone()),
                None => return Err("-o needs a value".into()),
            },
            s if s.starts_with('-') && s != "-" => return Err(format!("unknown option `{s}`")),
            s => {
                if file.is_some() {
                    return Err(format!("unexpected argument `{s}`"));
                }
                file = Some(s.to_string());
            }
        }
    }
    args.file = file.ok_or("missing FILE")?;
    if cmd == Cmd::Build && args.target.is_none() {
        return Err("missing --target wasm|linux-x86_64".into());
    }
    Ok(args)
}

fn main() -> ExitCode {
    // One large stack for the whole run: the kernel then checks every declaration inline
    // instead of starting a thread per call.
    vow_kernel::with_big_stack(run)
}

fn run() -> ExitCode {
    let args = match parse_args(std::env::args_os().skip(1).collect()) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("vow: {e}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    let loaded = match load::load(&args.file, None, FIRST_USER_FILE) {
        Ok(l) => l,
        Err(e) => {
            match e {
                load::RootError::NotUtf8 => eprintln!("vow: {} is not valid UTF-8", args.file),
                load::RootError::Io(e) => eprintln!("vow: cannot read {}: {e}", args.file),
            }
            return ExitCode::from(if args.cmd == Cmd::Run { RUN_NOT_STARTED } else { 2 });
        }
    };
    if let (Cmd::Build, Some(target)) = (args.cmd, args.target) {
        let out = output_path(&args, target);
        // Never overwrite a source: the root or any file it imports.
        let inputs = std::iter::once(Path::new(&args.file)).chain(loaded.files.iter().map(|f| f.canon.as_path()));
        if let Some(input) = inputs.into_iter().find(|i| same_file(i, &out)) {
            eprintln!(
                "vow: the output {} is the input file {}; choose another -o\n{USAGE}",
                out.display(),
                input.display()
            );
            return ExitCode::from(2);
        }
    }
    let checked = check_loaded(checker(&args), &loaded);
    match args.cmd {
        Cmd::Check => {
            report(&args, &checked, &checked.diags);
            status(checked.ok())
        }
        Cmd::Build => cmd_build(&args, &checked),
        Cmd::Run => cmd_run(&args, &checked),
    }
}

/// The declaration checker for `args`. In debug builds, `VOW_TEST_RECHECK_REJECT=NAME`
/// makes the second checker reject `NAME` (see `vow_cli::testing`).
fn checker(args: &Args) -> Box<dyn DeclChecker> {
    if cfg!(debug_assertions) && !args.no_recheck {
        if let Some(name) = std::env::var_os(vow_cli::testing::REJECT_VAR).filter(|v| !v.is_empty()) {
            let second = vow_cli::testing::RejectNamed::new(&name.to_string_lossy());
            return new_checker_with(args.no_cache, Some(Box::new(second)));
        }
    }
    new_checker(args.no_cache, !args.no_recheck)
}

fn status(ok: bool) -> ExitCode {
    ExitCode::from(if ok { 0 } else { 1 })
}

fn summary(c: &Checked) -> String {
    let axioms = if c.axioms.is_empty() { "none".to_string() } else { c.axioms.join(", ") };
    let laws = if c.laws.is_empty() { String::new() } else { format!("; library laws used: {}", c.laws.join(", ")) };
    let second = match c.checker.rechecked() {
        Some(n) => format!("{n} re-checked by the second checker"),
        None => "second checker off".to_string(),
    };
    format!("ok: {} declarations, {} reused from cache, {second}; axioms used: {axioms}{laws}", c.declarations, c.checker.reused())
}

/// Prints diagnostics and the summary (text) or the JSON document.
fn report(args: &Args, c: &Checked, diags: &[Diag]) {
    if args.json {
        let doc = Json::Obj(vec![
            ("ok", Json::Bool(diags.is_empty())),
            ("diagnostics", Json::Arr(diags.iter().map(|d| render::json(d, &c.sources, &args.file)).collect())),
            ("declarations", Json::Num(c.declarations as i64)),
            ("reused", Json::Num(c.checker.reused() as i64)),
            ("recheck", Json::Bool(c.checker.rechecked().is_some())),
            ("rechecked", Json::Num(c.checker.rechecked().unwrap_or(0) as i64)),
            ("axioms", Json::Arr(c.axioms.iter().map(|a| Json::str(a.clone())).collect())),
            ("laws", Json::Arr(c.laws.iter().map(|a| Json::str(a.clone())).collect())),
        ]);
        println!("{}", doc.encode());
        return;
    }
    let mut err = std::io::stderr().lock();
    for d in diags {
        let _ = err.write_all(render::human(d, &c.sources, &args.file).as_bytes());
    }
    if diags.is_empty() {
        if args.cmd == Cmd::Run {
            let _ = writeln!(err, "{}", summary(c));
        } else {
            println!("{}", summary(c));
        }
    } else {
        let _ = writeln!(err, "{} error(s)", diags.len());
    }
}

fn default_output(file: &str, target: Target) -> PathBuf {
    let p = Path::new(file);
    let stem = p.file_stem().map(|s| s.to_os_string()).unwrap_or_else(|| "out".into());
    let mut out = p.with_file_name(stem);
    if target == Target::Wasm {
        out.set_extension("wasm");
    }
    out
}

fn output_path(args: &Args, target: Target) -> PathBuf {
    args.out.clone().map(PathBuf::from).unwrap_or_else(|| default_output(&args.file, target))
}

/// Whether `a` and `b` name the same file, through any path, symlink or hard link.
fn same_file(a: &Path, b: &Path) -> bool {
    use std::os::unix::fs::MetadataExt;
    match (std::fs::metadata(a), std::fs::metadata(b)) {
        (Ok(x), Ok(y)) => x.dev() == y.dev() && x.ino() == y.ino(),
        _ => false,
    }
}

fn compile(args: &Args, c: &Checked, target: Target) -> Result<Vec<u8>, Vec<Diag>> {
    if !c.ok() {
        return Err(c.diags.clone());
    }
    build(c, target, &vow_backend::Options { optimize: !args.no_opt, ..Default::default() })
}

fn cmd_build(args: &Args, c: &Checked) -> ExitCode {
    let Some(target) = args.target else { return ExitCode::from(2) };
    let bytes = match compile(args, c, target) {
        Ok(b) => b,
        Err(diags) => {
            report(args, c, &diags);
            return ExitCode::from(1);
        }
    };
    let out = output_path(args, target);
    let mode = if target == Target::LinuxX86_64 { 0o755 } else { 0o644 };
    if let Err(e) = write_file(&out, &bytes, mode) {
        eprintln!("vow: cannot write {}: {e}", out.display());
        return ExitCode::from(2);
    }
    report(args, c, &[]);
    if !args.json {
        println!("wrote {} ({} bytes)", out.display(), bytes.len());
    }
    ExitCode::from(0)
}

/// Writes `bytes` to a temporary file next to `path` and renames it into place, so that
/// a failed write never leaves a partial output. When `path` exists and is not a
/// regular file (a device such as `/dev/null`, or a pipe), writes to it directly.
fn write_file(path: &Path, bytes: &[u8], mode: u32) -> std::io::Result<()> {
    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
    if std::fs::metadata(path).is_ok_and(|m| !m.is_file() && !m.is_dir()) {
        let mut f = std::fs::OpenOptions::new().write(true).truncate(true).open(path)?;
        return f.write_all(bytes);
    }
    let dir = path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let name = path.file_name().ok_or_else(|| std::io::Error::other("output path has no file name"))?;
    let tmp = dir.join(format!(".{}.{}.tmp", name.to_string_lossy(), std::process::id()));
    let r = (|| {
        let mut f = std::fs::OpenOptions::new().write(true).create_new(true).mode(mode).open(&tmp)?;
        f.write_all(bytes)?;
        f.sync_all()?;
        drop(f);
        std::fs::set_permissions(&tmp, std::fs::Permissions::from_mode(mode))?;
        std::fs::rename(&tmp, path)
    })();
    if r.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    r
}

fn cmd_run(args: &Args, c: &Checked) -> ExitCode {
    let bytes = match compile(args, c, Target::LinuxX86_64) {
        Ok(b) => b,
        Err(diags) => {
            report(args, c, &diags);
            return ExitCode::from(RUN_NOT_BUILT);
        }
    };
    report(args, c, &[]);
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    let exe = std::env::temp_dir().join(format!("vow-run-{}-{nanos}", std::process::id()));
    if let Err(e) = write_file(&exe, &bytes, 0o700) {
        eprintln!("vow: cannot write {}: {e}", exe.display());
        return ExitCode::from(RUN_NOT_STARTED);
    }
    let opened = std::fs::File::open(&exe);
    let _ = std::fs::remove_file(&exe);
    let e = match opened {
        Ok(f) => become_program(&f, &args.program_args),
        Err(e) => e,
    };
    eprintln!("vow: cannot run {}: {e}", exe.display());
    ExitCode::from(RUN_NOT_STARTED)
}

/// Replaces this process with the executable `f`, whose file is already removed, so that
/// nothing is left behind however the program ends, and every signal, its exit status
/// and the terminal are the program's own. A child process would outlive a `vow run`
/// that is killed. Returns only when the program cannot be started; retries briefly on
/// `ETXTBSY`.
fn become_program(f: &std::fs::File, args: &[OsString]) -> std::io::Error {
    use std::os::fd::AsRawFd;
    use std::os::unix::process::CommandExt;
    let path = format!("/proc/self/fd/{}", f.as_raw_fd());
    let mut tries = 0;
    loop {
        let e = std::process::Command::new(&path).arg0("vow-program").args(args).exec();
        if e.raw_os_error() != Some(26) || tries == 50 {
            return e;
        }
        tries += 1;
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
}
