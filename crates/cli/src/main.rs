//! `vow check | build | run`. Exit status: 0 success, 1 diagnostics, 2 usage or IO error;
//! `vow run` exits with the program's own status, or 125 when the program does not check
//! or build and 126 when its input cannot be read or its executable cannot be written or
//! started.

use std::ffi::OsString;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use vow_cli::commands::{guide, help, remote};
use vow_cli::effects::Effects;
use vow_cli::ends;
use vow_cli::files::write_file;
use vow_cli::json::Json;
use vow_cli::order;
use vow_cli::stack::Report;
use vow_cli::{
    build, build_with_symbols, check_loaded, commands, complain, host, library, load, new_checker, new_checker_with, render, say, web,
    Checked, DeclChecker, Target, FIRST_USER_FILE, NO_HOST,
};
use vow_core::Diag;

const TARGETS: &str = "wasm, wasi, component, linux-x86_64, linux-arm64, macos-arm64, macos-x86_64 or web";

/// `vow run` statuses that are not the program's own.
const RUN_NOT_BUILT: u8 = 125;
const RUN_NOT_STARTED: u8 = 126;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Cmd {
    Check,
    Build,
    Run,
}

/// The processor that a program may expect.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Cpu {
    /// This machine's.
    Native,
    Avx2,
}

struct Args {
    cmd: Cmd,
    file: String,
    json: bool,
    no_cache: bool,
    no_recheck: bool,
    no_opt: bool,
    no_simd: bool,
    cpu: Option<Cpu>,
    threads: bool,
    /// `vow check`: say how much stack the program needs, and how much it may.
    stack: bool,
    most: Option<u64>,
    /// `vow check`: say which procs end.
    ends: bool,
    /// `vow check`: say where threads wait without an order.
    waits: bool,
    /// For `--target wasm` and `web`: the smallest module.
    small: bool,
    /// For `--target wasm`: the host can end the program while it computes. A page always can.
    stoppable: bool,
    /// For `--target wasm`: also write the scripts that load the module.
    loader: bool,
    /// For Linux: with the functions, for `perf` and `gdb`.
    symbols: bool,
    /// The program is a page, which gets a window.
    window: bool,
    /// Not a program, but a library for C.
    emit: Option<library::Kind>,
    target: Option<Target>,
    out: Option<String>,
    /// For `--target web`: the page's title, language, style sheet, script and base.
    site: Option<SiteArgs>,
    /// What follows `--`, for the program that `vow run` starts.
    program_args: Vec<OsString>,
}

#[derive(Default)]
struct SiteArgs {
    title: Option<String>,
    lang: Option<String>,
    style: Option<String>,
    script: Option<String>,
    base: Option<String>,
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
    let mut args = Args {
        cmd,
        file: String::new(),
        json: false,
        no_cache: false,
        no_recheck: false,
        no_opt: false,
        no_simd: false,
        cpu: None,
        threads: false,
        stack: false,
        most: None,
        ends: false,
        waits: false,
        small: false,
        stoppable: false,
        loader: false,
        symbols: false,
        window: false,
        emit: None,
        target: None,
        out: None,
        site: None,
        program_args,
    };
    let mut file = None;
    let mut site = SiteArgs::default();
    let mut web = false;
    let mut only_web = None; // an option that means nothing without `--target web`
    let mut it = argv[1..].iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--json" if cmd != Cmd::Run => args.json = true,
            "--no-cache" => args.no_cache = true,
            "--no-recheck" => args.no_recheck = true,
            "--stack" if cmd == Cmd::Check => args.stack = true,
            "--ends" if cmd == Cmd::Check => args.ends = true,
            "--waits" if cmd == Cmd::Check => args.waits = true,
            "--most" if cmd == Cmd::Check => {
                let most = it.next().ok_or("--most needs a value: a number of bytes, as in 65536 or 64K")?;
                args.most = Some(bytes(most).ok_or_else(|| format!("`{most}` is no number of bytes, as in 65536, 64K or 8M"))?);
            }
            "--no-opt" if cmd != Cmd::Check => args.no_opt = true,
            "--no-simd" if cmd != Cmd::Check => args.no_simd = true,
            "--cpu" if cmd != Cmd::Check => {
                args.cpu = Some(match it.next().map(String::as_str) {
                    Some("native") => Cpu::Native,
                    Some("avx2") => Cpu::Avx2,
                    Some(c) => return Err(format!("unknown processor `{c}`; expected native or avx2")),
                    None => return Err("--cpu needs a value: native or avx2".into()),
                });
            }
            "--threads" if cmd == Cmd::Build => args.threads = true,
            "--window" => args.window = true,
            "--loader" if cmd == Cmd::Build => args.loader = true,
            "--symbols" if cmd == Cmd::Build => args.symbols = true,
            "--small" if cmd == Cmd::Build => args.small = true,
            "--stoppable" if cmd == Cmd::Build => args.stoppable = true,
            "--target" if cmd == Cmd::Build => {
                let target = it.next().map(String::as_str);
                web = target == Some("web");
                let known = |t: &str| Target::ALL.iter().find(|(name, _)| *name == t).map(|(_, t)| *t);
                args.target = Some(match target {
                    Some("web") => Target::Wasm,
                    Some(t) => known(t).ok_or_else(|| format!("unknown target `{t}`; expected {TARGETS}"))?,
                    None => return Err("--target needs a value".into()),
                });
            }
            "--target" if argv.iter().any(|a| a == "--stack") => {
                let why = "it is about the program for this machine, and a WebAssembly module runs on the stack of its host";
                return Err(format!("--stack takes no --target: {why}"));
            }
            "--emit" if cmd == Cmd::Build => {
                let name = it.next().ok_or("--emit needs a value")?;
                let unknown = || format!("unknown kind of library `{name}`; expected obj, lib or shared");
                args.emit = Some(library::kind(name).ok_or_else(unknown)?);
            }
            "-o" if cmd == Cmd::Build => match it.next() {
                Some(o) => args.out = Some(o.clone()),
                None => return Err("-o needs a value".into()),
            },
            "--title" | "--lang" | "--style" | "--script" | "--base" if cmd == Cmd::Build => {
                let Some(v) = it.next() else { return Err(format!("{a} needs a value")) };
                let place = match a.as_str() {
                    "--title" => &mut site.title,
                    "--lang" => &mut site.lang,
                    "--style" => &mut site.style,
                    "--script" => &mut site.script,
                    _ => &mut site.base,
                };
                *place = Some(v.clone());
                only_web = Some(a);
            }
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
        args.target = Some(Target::host().ok_or_else(|| format!("{NO_HOST}; --target is one of {TARGETS}"))?);
    }
    if let (Some(_), Some(target)) = (args.emit, args.target) {
        if web || !library::possible(target) {
            let name = if web { "web" } else { target.name() };
            return Err(format!("--emit makes libraries for linux-x86_64, linux-arm64 and macos-arm64, not for {name}"));
        }
    }
    if (args.no_simd || args.no_opt) && args.cpu.is_some() {
        return Err("--cpu chooses vector instructions, and --no-simd and --no-opt use none".into());
    }
    if args.most.is_some() && !args.stack {
        return Err("--most is an option of --stack".into());
    }
    let target = args.target.or(Target::host());
    if args.cpu == Some(Cpu::Avx2) && target != Some(Target::LinuxX86_64) {
        return Err("--cpu avx2 is an option of --target linux-x86_64".into());
    }
    if args.cpu == Some(Cpu::Native) && target != Target::host() {
        return Err("--cpu native is for a program that runs on this machine, and --target names another one".into());
    }
    if args.threads && args.target != Some(Target::Wasm) {
        return Err("--threads is an option of --target wasm and web; a native program uses threads without it".into());
    }
    if args.small && !args.target.is_some_and(Target::is_wasm) {
        return Err("--small is an option of --target wasm, wasi, component and web".into());
    }
    if args.small && args.no_opt {
        return Err("--small asks for a small module, and --no-opt for one that is not optimised".into());
    }
    if args.stoppable && (web || args.target != Some(Target::Wasm)) {
        return Err("--stoppable is an option of --target wasm; a page of --target web can always be stopped".into());
    }
    if args.loader && (web || args.target != Some(Target::Wasm)) {
        return Err("--loader is an option of --target wasm; --target web writes what loads the page itself".into());
    }
    if args.symbols && !matches!(args.target, Some(Target::LinuxX86_64 | Target::LinuxArm64)) {
        return Err("--symbols is an option of the targets linux-x86_64 and linux-arm64".into());
    }
    if args.symbols && args.emit.is_some() {
        return Err("--symbols is for a program, and --emit makes a library".into());
    }
    if args.symbols && args.window {
        return Err("--symbols is for a program without --window".into());
    }
    if args.window && args.emit.is_some() {
        return Err("--window makes a program, and --emit a library".into());
    }
    if web {
        args.site = Some(site);
    } else if let Some(o) = only_web {
        return Err(format!("{o} is an option of --target web"));
    }
    Ok(args)
}

fn main() -> ExitCode {
    // One large stack for the whole run: the kernel then checks every declaration inline
    // instead of starting a thread per call.
    vow_kernel::with_big_stack(run)
}

fn run() -> ExitCode {
    let argv: Vec<OsString> = std::env::args_os().skip(1).collect();
    if let Some(text) = help::asked(argv.iter().map(|a| a.to_str().unwrap_or(""))) {
        say!("{text}");
        return ExitCode::SUCCESS;
    }
    if argv.first().is_some_and(|a| a == "--version" || a == "-V" || a == "version") {
        say!("vow {}", env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }
    let text: Vec<String> = argv.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    if commands::watch::asked(&text) || text.first().is_some_and(|c| commands::NAMES.contains(&c.as_str())) {
        let Ok(argv) = argv.into_iter().map(OsString::into_string).collect::<Result<Vec<String>, _>>() else {
            complain!("error: an argument is not valid UTF-8");
            return ExitCode::from(2);
        };
        return commands::run(&argv);
    }
    let command = argv.first().map(|a| a.to_string_lossy().into_owned()).unwrap_or_default();
    let args = match parse_args(argv) {
        Ok(a) => a,
        Err(e) => {
            complain!("vow: {e}\n{}", help::usage(&command));
            return ExitCode::from(2);
        }
    };
    // From the network, a program is a file only while it is loaded.
    let far = if remote::is_url(&args.file) {
        if args.cmd == Cmd::Build {
            complain!("vow: `vow build` takes a file; `vow run` and `vow check` take an address");
            return ExitCode::from(2);
        }
        // A window can do more than `effects` says of the procs of a program, so a stranger gets none.
        if args.window {
            complain!("vow: --window takes a file, not an address");
            return ExitCode::from(2);
        }
        match remote::program(&args.file) {
            Ok(p) => Some(p),
            Err(e) => {
                complain!("vow: {e}");
                return ExitCode::from(if args.cmd == Cmd::Run { RUN_NOT_STARTED } else { 2 });
            }
        }
    } else {
        None
    };
    let loaded = match &far {
        None if args.window => {
            let target = args.target.or(Target::host());
            let Some(host) = target.and_then(vow_cli::window_host) else {
                complain!("vow: --window is for macOS and Linux, not for {}", target.map_or("this machine", |t| t.name()));
                return ExitCode::from(2);
            };
            let name = Path::new(&args.file).file_stem().unwrap_or_default().to_string_lossy().into_owned();
            load::load_window(&args.file, FIRST_USER_FILE, host, &name)
        }
        // Only `check` may read the library's own modules for windows.
        None => match args.cmd {
            Cmd::Check => load::load_to_read(&args.file, None, FIRST_USER_FILE, &|_| None),
            Cmd::Build | Cmd::Run => load::load(&args.file, None, FIRST_USER_FILE),
        },
        Some(p) => String::from_utf8(p.text.clone())
            .map(|text| load::load_far(&p.address, text, FIRST_USER_FILE))
            .map_err(|_| load::RootError::NotUtf8),
    };
    let loaded = match loaded {
        Ok(l) => l,
        Err(e) => {
            match e {
                load::RootError::NotUtf8 => complain!("vow: {} is not valid UTF-8", args.file),
                load::RootError::Io(e) => complain!("vow: cannot read {}: {e}", args.file),
            }
            return ExitCode::from(if args.cmd == Cmd::Run { RUN_NOT_STARTED } else { 2 });
        }
    };
    if let (Cmd::Build, Some(target)) = (args.cmd, args.target) {
        let out = output_path(&args, target);
        // Never overwrite a source: the root or any file it imports.
        let inputs = std::iter::once(Path::new(&args.file)).chain(loaded.files.iter().map(|f| f.canon.as_path()));
        if let Some(input) = inputs.into_iter().find(|i| same_file(i, &out)) {
            complain!(
                "vow: the output {} is the input file {}; choose another -o\n{}",
                out.display(),
                input.display(),
                help::usage("build")
            );
            return ExitCode::from(2);
        }
    }
    // Nothing of it stays here, so its proofs are not kept.
    let args = Args { no_cache: args.no_cache || far.is_some(), ..args };
    let mut checked = check_loaded(checker(&args), &loaded);
    if args.window {
        web::explain_window(&mut checked, &loaded);
    }
    if let Some(remote::Program { address, digest, .. }) = far.filter(|_| checked.ok()) {
        let reached = Effects::new(&checked, &loaded).reach(&["main".into()], &|_, _| false);
        complain!("vow: {address} (SHA-256 {digest}) reaches: {}", reached.kinds().words());
    }
    match args.cmd {
        Cmd::Check if (args.stack || args.waits) && checked.ok() => cmd_lowered(&args, &checked),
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

/// `65536`, `64K`, `8M` or `1G` as a number.
fn bytes(s: &str) -> Option<u64> {
    let (digits, unit) = match s.as_bytes().last()? {
        b'K' => (&s[..s.len() - 1], 1 << 10),
        b'M' => (&s[..s.len() - 1], 1 << 20),
        b'G' => (&s[..s.len() - 1], 1 << 30),
        _ => (s, 1),
    };
    if !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    digits.parse::<u64>().ok()?.checked_mul(unit)
}

/// `vow check --stack` and `--waits` of a program that is right.
fn cmd_lowered(args: &Args, c: &Checked) -> ExitCode {
    // Without a native target here the numbers are those of another machine.
    let target = Target::host().unwrap_or(Target::LinuxX86_64);
    if !args.window && web::is_page(c) {
        complain!("vow: this is a page, which a browser runs; `vow check --window --stack` and `--window --waits` are about its window");
        return ExitCode::from(2);
    }
    let stack = args.stack.then(|| Report::of(c, target, args.window)).transpose();
    let waits = args.waits.then(|| order::Report::of(c, args.window)).transpose();
    let (stack, waits) = match (stack, waits) {
        (Ok(s), Ok(w)) => (s, w),
        (Err(diags), _) | (_, Err(diags)) => {
            report(args, c, &diags);
            return status(false);
        }
    };
    let diags = stack.as_ref().zip(args.most).map_or(Vec::new(), |(s, most)| s.check(most));
    report_with(args, c, &diags, stack.as_ref(), waits.as_ref());
    status(diags.is_empty())
}

fn status(ok: bool) -> ExitCode {
    ExitCode::from(if ok { 0 } else { 1 })
}

fn summary(args: &Args, c: &Checked) -> String {
    let axioms = if c.axioms.is_empty() { "none".to_string() } else { c.axioms.join(", ") };
    let laws = if c.laws.is_empty() { String::new() } else { format!("; library laws used: {}", c.laws.join(", ")) };
    let second = match c.checker.rechecked() {
        Some(n) => format!("{n} re-checked by the second checker"),
        None => "second checker off".to_string(),
    };
    let mut packages = String::new();
    for p in &c.packages {
        for (what, names) in [("axioms", &p.axioms), ("externs", &p.externs)] {
            if !names.is_empty() {
                packages.push_str(&format!("; assumed from package {}: {what} {}", p.name, names.join(", ")));
            }
        }
    }
    format!(
        "ok: {} declarations, {} reused from cache, {second}; axioms used: {axioms}{laws}{packages}{}",
        c.declarations,
        c.checker.reused(),
        vow_cli::foreign::listed(&c.foreign, args.cmd == Cmd::Check)
    )
}

/// A function of C that is assumed to do what its declaration says.
fn assumed(a: &vow_cli::foreign::Assumed) -> Json {
    let text = |s: &str| Json::str(s.to_string());
    let fields = [("package", &a.package), ("name", &a.name), ("library", &a.library), ("prototype", &a.prototype)];
    Json::Obj(fields.map(|(k, v)| (k, text(v))).into())
}

/// The names, each with something about it that is called `key`.
fn pairs(list: &[(String, String)], key: &'static str) -> Json {
    Json::Arr(list.iter().map(|(name, s)| Json::Obj(vec![("name", Json::str(name.clone())), (key, Json::str(s.clone()))])).collect())
}

/// Prints diagnostics and the summary (text) or the JSON document.
fn report(args: &Args, c: &Checked, diags: &[Diag]) {
    report_with(args, c, diags, None, None);
}

/// [`report`], with what `vow check --stack` and `--waits` found.
fn report_with(args: &Args, c: &Checked, diags: &[Diag], stack: Option<&Report>, waits: Option<&order::Report>) {
    if args.json {
        let mut doc = vec![
            ("ok", Json::Bool(diags.is_empty())),
            ("diagnostics", Json::Arr(diags.iter().map(|d| render::json(d, &c.sources, &args.file)).collect())),
            ("declarations", Json::Num(c.declarations as i64)),
            ("reused", Json::Num(c.checker.reused() as i64)),
            ("recheck", Json::Bool(c.checker.rechecked().is_some())),
            ("rechecked", Json::Num(c.checker.rechecked().unwrap_or(0) as i64)),
            ("exports", pairs(&c.said.exports, "says")),
            ("unread", pairs(&c.said.unread, "why")),
            ("axioms", Json::Arr(c.axioms.iter().map(|a| Json::str(a.clone())).collect())),
            ("laws", Json::Arr(c.laws.iter().map(|a| Json::str(a.clone())).collect())),
            (
                "packages",
                Json::Arr(
                    c.packages
                        .iter()
                        .map(|p| {
                            let names = |v: &[String]| Json::Arr(v.iter().map(|a| Json::str(a.clone())).collect());
                            Json::Obj(vec![
                                ("name", Json::str(p.name.clone())),
                                ("axioms", names(&p.axioms)),
                                ("externs", names(&p.externs)),
                            ])
                        })
                        .collect(),
                ),
            ),
            ("foreign", Json::Arr(c.foreign.iter().map(assumed).collect())),
        ];
        if args.ends && c.ok() {
            doc.push(("ends", ends::Report::of(c).json(c)));
        }
        doc.extend(stack.map(|s| ("stack", s.json(c))));
        doc.extend(waits.map(|w| ("waits", w.json(c))));
        say!("{}", Json::Obj(doc).encode());
        return;
    }
    let mut err = std::io::stderr().lock();
    for d in diags {
        let _ = err.write_all(render::human(d, &c.sources, &args.file).as_bytes());
    }
    if diags.is_empty() {
        // Beside what the program prints this would be noise, unless something was assumed.
        if args.cmd != Cmd::Run {
            say!("{}", summary(args, c));
            for (_, says) in &c.said.exports {
                say!("{says}");
            }
            for (name, what) in &c.said.unread {
                say!("not compared with its file: `{name}` ({what})");
            }
            if args.ends {
                say!("{}", ends::Report::of(c).text(c).trim_end());
            }
            if let Some(s) = stack {
                say!("{}", s.text(c).trim_end());
            }
            if let Some(w) = waits {
                say!("{}", w.text(c).trim_end());
            }
        } else if !c.axioms.is_empty() || c.packages.iter().any(|p| !p.axioms.is_empty()) {
            let _ = writeln!(err, "{}", summary(args, c));
        }
    } else {
        let _ = write!(err, "{} error(s)\n{}", diags.len(), guide::more(diags));
    }
}

fn default_output(file: &str, target: Target) -> PathBuf {
    let p = Path::new(file);
    let stem = p.file_stem().map(|s| s.to_os_string()).unwrap_or_else(|| "out".into());
    let mut out = p.with_file_name(stem);
    if target.is_wasm() {
        out.set_extension("wasm");
    }
    out
}

fn output_path(args: &Args, target: Target) -> PathBuf {
    if args.site.is_some() && args.out.is_none() {
        let mut dir = default_output(&args.file, Target::LinuxX86_64).into_os_string();
        dir.push("-web");
        return dir.into();
    }
    let default = || match args.emit {
        Some(kind) => Path::new(&args.file).with_file_name(library::file_name(&library_name(args), kind, target)),
        None => default_output(&args.file, target),
    };
    args.out.clone().map_or_else(default, PathBuf::from)
}

/// The name of the library that the program is to be.
fn library_name(args: &Args) -> String {
    library::name_of(&Path::new(&args.file).file_stem().unwrap_or_default().to_string_lossy())
}

/// Whether `a` and `b` name the same file, through any path, symlink or hard link.
fn same_file(a: &Path, b: &Path) -> bool {
    use std::os::unix::fs::MetadataExt;
    match (std::fs::metadata(a), std::fs::metadata(b)) {
        (Ok(x), Ok(y)) => x.dev() == y.dev() && x.ino() == y.ino(),
        _ => false,
    }
}

#[cfg(target_arch = "x86_64")]
fn this_has_avx2() -> bool {
    std::arch::is_x86_feature_detected!("avx2")
}

#[cfg(not(target_arch = "x86_64"))]
fn this_has_avx2() -> bool {
    false
}

fn options(args: &Args) -> vow_backend::Options {
    let vectors = match args.cpu {
        _ if args.no_simd => vow_backend::Vectors::Off,
        Some(Cpu::Avx2) => vow_backend::Vectors::Avx2,
        Some(Cpu::Native) if this_has_avx2() => vow_backend::Vectors::Avx2,
        _ => vow_backend::Vectors::Auto,
    };
    let (threads, small, stoppable) = (args.threads, args.small, args.stoppable);
    vow_backend::Options { optimize: !args.no_opt, vectors, threads, small, stoppable, ..Default::default() }
}

fn compile(args: &Args, c: &Checked, target: Target, options: &vow_backend::Options) -> Result<Vec<u8>, Vec<Diag>> {
    if !c.ok() {
        return Err(c.diags.clone());
    }
    if args.window {
        return vow_cli::build_window(c, target, options);
    }
    build(c, target, options)
}

fn cmd_build(args: &Args, c: &Checked) -> ExitCode {
    let Some(target) = args.target else { return ExitCode::from(2) };
    if let Some(site) = &args.site {
        return cmd_build_site(args, c, site, &output_path(args, target));
    }
    let out = output_path(args, target);
    if let Some(kind) = args.emit {
        return cmd_build_library(args, c, (target, kind), &out);
    }
    let stem = out.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    // The module and the files that belong beside it.
    let built = if target == Target::Component {
        vow_cli::component::build(c, &stem, &options(args)).map(|c| (c.bytes, vec![(format!("{stem}.wit"), c.wit)]))
    } else if args.symbols {
        build_with_symbols(c, target, &options(args), false).map(|b| (b.file(), Vec::new()))
    } else {
        compile(args, c, target, &options(args)).map(|bytes| {
            let loader = args.loader.then(|| web::loader(&bytes, &stem, &vow_lower::interface(c.checker.env())));
            (bytes, loader.unwrap_or_default())
        })
    };
    let (bytes, beside) = match built {
        Ok(b) => b,
        Err(diags) => {
            report(args, c, &diags);
            return ExitCode::from(1);
        }
    };
    for (i, (name, text)) in beside.iter().enumerate() {
        // Some file systems take `VOW.d.ts` for `vow.d.ts`.
        if beside[..i].iter().any(|(other, _)| other.eq_ignore_ascii_case(name)) {
            complain!(
                "vow: the types of the exports would be in {name}, which has those of vow.js; choose another name than {}",
                out.display()
            );
            return ExitCode::from(2);
        }
        // A file of this name that is not one of ours is somebody's work.
        let path = out.with_file_name(name);
        if path == out {
            complain!("vow: {} is the name of the file that is written beside it; choose another one", out.display());
            return ExitCode::from(2);
        }
        let ours = |old: &[u8]| String::from_utf8_lossy(old).lines().nth(1) == text.lines().nth(1);
        if path.symlink_metadata().is_ok() && !std::fs::read(&path).is_ok_and(|old| ours(&old)) {
            complain!("vow: {} is there already and is not from `vow build`; move it, or write the module elsewhere", path.display());
            return ExitCode::from(2);
        }
    }
    let mode = if target.is_wasm() { 0o644 } else { 0o755 };
    if let Err(e) = write_file(&out, &bytes, mode) {
        complain!("vow: cannot write {}: {e}", out.display());
        return ExitCode::from(2);
    }
    for (name, text) in &beside {
        let path = out.with_file_name(name);
        if let Err(e) = write_file(&path, text.as_bytes(), 0o644) {
            complain!("vow: cannot write {}: {e}", path.display());
            return ExitCode::from(2);
        }
    }
    report(args, c, &[]);
    if !args.json {
        let beside: String = beside.iter().map(|(name, _)| format!(", and {name} beside it")).collect();
        say!("wrote {} ({} bytes){beside}", out.display(), bytes.len());
    }
    ExitCode::from(0)
}

/// Writes a library, and its header beside it.
fn cmd_build_library(args: &Args, c: &Checked, (target, kind): (Target, library::Kind), out: &Path) -> ExitCode {
    let name = library_name(args);
    let file = out.file_name().unwrap_or_default().to_string_lossy();
    let built = match library::build(c, target, kind, (&name, &file), &options(args)) {
        Ok(b) => b,
        Err(diags) => {
            report(args, c, &diags);
            return ExitCode::from(1);
        }
    };
    let header = out.with_file_name(format!("{name}.h"));
    let ours = |old: &[u8]| old.starts_with(library::MARK.as_bytes());
    if header == out {
        complain!("vow: {} is where the header goes; choose another -o", out.display());
        return ExitCode::from(2);
    }
    if header.symlink_metadata().is_ok() && !std::fs::read(&header).is_ok_and(|old| ours(&old)) {
        complain!("vow: {} is there already and is not from `vow build`; move it, or write the library elsewhere", header.display());
        return ExitCode::from(2);
    }
    let mode = if kind == library::Kind::Shared { 0o755 } else { 0o644 };
    for (path, bytes, mode) in [(out, &built.bytes[..], mode), (&header, built.header.as_bytes(), 0o644)] {
        if let Err(e) = write_file(path, bytes, mode) {
            complain!("vow: cannot write {}: {e}", path.display());
            return ExitCode::from(2);
        }
    }
    report(args, c, &[]);
    if !args.json {
        say!("wrote {} ({} bytes), and {name}.h beside it", out.display(), built.bytes.len());
    }
    ExitCode::from(0)
}

fn cmd_build_site(args: &Args, c: &Checked, site: &SiteArgs, dir: &Path) -> ExitCode {
    let mut read = Vec::new();
    for path in [&site.style, &site.script] {
        match path.as_ref().map(std::fs::read).transpose() {
            Ok(b) => read.push(b),
            Err(e) => {
                complain!("vow: cannot read {}: {e}", path.as_deref().unwrap_or_default());
                return ExitCode::from(2);
            }
        }
    }
    let script = read.pop().flatten();
    let style = read.pop().flatten();
    let stem = Path::new(&args.file).file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let site = web::Site {
        title: site.title.clone().unwrap_or(stem),
        lang: site.lang.clone().unwrap_or_else(|| "en".into()),
        base: site.base.clone().unwrap_or_default(),
        style,
        script,
    };
    let options = options(args);
    let files = match web::bundle(c, &options, &site) {
        Ok(f) => f,
        Err(diags) => {
            report(args, c, &diags);
            return ExitCode::from(1);
        }
    };
    if let Err(e) = web::write_site(dir, &files) {
        complain!("vow: cannot write {}: {e}", dir.display());
        return ExitCode::from(2);
    }
    report(args, c, &[]);
    if !args.json {
        for (name, bytes) in &files {
            say!("wrote {} ({} bytes)", dir.join(name).display(), bytes.len());
        }
    }
    ExitCode::from(0)
}

fn cmd_run(args: &Args, c: &Checked) -> ExitCode {
    let Some(target) = Target::host() else {
        complain!("vow: {NO_HOST}");
        return ExitCode::from(RUN_NOT_STARTED);
    };
    let options = vow_backend::Options { deletes_itself: true, ..options(args) };
    let bytes = match compile(args, c, target, &options) {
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
        complain!("vow: cannot write {}: {e}", exe.display());
        return ExitCode::from(RUN_NOT_STARTED);
    }
    let e = host::become_program(&exe, &args.program_args);
    complain!("vow: cannot run {}: {e}", exe.display());
    ExitCode::from(RUN_NOT_STARTED)
}
