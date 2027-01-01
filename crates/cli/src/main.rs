//! `vow check | build | run`. Exit status: 0 success, 1 diagnostics, 2 usage or IO error;
//! `vow run` exits with the program's own status, or 125 when the program does not check
//! or build and 126 when its input cannot be read or its executable cannot be written or
//! started.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use vow_cli::again::{Again, Ran};
use vow_cli::commands::{guide, help, remote};
use vow_cli::effects::Effects;
use vow_cli::ends;
use vow_cli::files::{own_place, same_file, write_file};
use vow_cli::json::Json;
use vow_cli::order;
use vow_cli::stack::Report;
use vow_cli::{
    build, build_window, build_with_symbols, cache_dir, check_loaded, commands, complain, component, disk, host, library, load,
    new_checker, new_checker_with, render, say, web, Checked, DeclChecker, Target, FIRST_USER_FILE, NO_HOST,
};
use vow_core::sha256::sha256;
use vow_core::Diag;

#[global_allocator]
static MEMORY: vow_cli::pool::Pools = vow_cli::pool::Pools;

const TARGETS: &str =
    "wasm, wasi, wasi2, component, linux-x86_64, linux-arm64, macos-arm64, macos-x86_64, windows-x86_64, windows-arm64, freebsd-x86_64 or web";

/// `vow run` statuses that are not the program's own.
const RUN_NOT_BUILT: u8 = 125;
const RUN_NOT_STARTED: u8 = 126;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Cmd {
    Check,
    Build,
    Run,
}

impl Cmd {
    fn name(self) -> &'static str {
        match self {
            Cmd::Check => "check",
            Cmd::Build => "build",
            Cmd::Run => "run",
        }
    }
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
    no_validate: bool,
    counts: bool,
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
        no_validate: false,
        counts: false,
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
            "--no-validate" => args.no_validate = true,
            "--cpu" if cmd != Cmd::Check => {
                args.cpu = Some(match it.next().map(String::as_str) {
                    Some("native") => Cpu::Native,
                    Some("avx2") => Cpu::Avx2,
                    Some(c) => return Err(format!("unknown processor `{c}`; expected native or avx2")),
                    None => return Err("--cpu needs a value: native or avx2".into()),
                });
            }
            "--counts" if cmd == Cmd::Build => args.counts = true,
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
            return Err(format!(
                "--emit makes libraries for linux-x86_64, linux-arm64, macos-arm64, windows-x86_64 and windows-arm64, not for {name}"
            ));
        }
    }
    if (args.no_simd || args.no_opt) && args.cpu.is_some() {
        return Err("--cpu chooses vector instructions, and --no-simd and --no-opt use none".into());
    }
    if args.most.is_some() && !args.stack {
        return Err("--most is an option of --stack".into());
    }
    if args.no_validate && args.cmd == Cmd::Check && !args.stack {
        return Err("--no-validate is an option of --stack: `vow check` makes machine code for nothing else".into());
    }
    let target = args.target.or(Target::host());
    if args.cpu == Some(Cpu::Avx2) && !matches!(target, Some(Target::LinuxX86_64 | Target::WindowsX86_64 | Target::FreebsdX86_64)) {
        return Err("--cpu avx2 is an option of --target linux-x86_64, --target windows-x86_64 and --target freebsd-x86_64".into());
    }
    if args.cpu == Some(Cpu::Native) && target != Target::host() {
        return Err("--cpu native is for a program that runs on this machine, and --target names another one".into());
    }
    if args.threads && args.target != Some(Target::Wasm) {
        return Err("--threads is an option of --target wasm and web; a native program uses threads without it".into());
    }
    if args.small && !args.target.is_some_and(Target::is_wasm) {
        return Err("--small is an option of --target wasm, wasi, wasi2, component and web".into());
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
    vow_core::stack::run_program(run)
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
    if let Err(e) = vow_cli::processors::choose() {
        complain!("vow: {e}");
        return ExitCode::from(2);
    }
    let text: Vec<String> = argv.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    if commands::watch::asked(&text) || text.first().is_some_and(|c| commands::NAMES.contains(&c.as_str())) {
        let Ok(argv) = argv.into_iter().map(OsString::into_string).collect::<Result<Vec<String>, _>>() else {
            complain!("error: an argument is not valid UTF-8");
            return ExitCode::from(2);
        };
        let status = commands::run(&argv);
        vow_cache::tidy(&cache_dir(), vow_cache::MOST);
        return status;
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
    // Nothing of a program from the network stays here.
    let args = Args { no_cache: args.no_cache || far.is_some(), ..args };
    // What a page is made of is read once, so that what is kept is what was used.
    let page = args.site.as_ref().map(|s| (read_part(&s.style), read_part(&s.script)));
    let again = again(&args, page.as_ref());
    if let Some(status) = again.as_ref().and_then(|a| repeat(&args, a)) {
        return status;
    }
    if again.is_some() {
        disk::record();
    }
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
    let asked = again.as_ref().and_then(|_| disk::recorded());
    let inputs: Vec<PathBuf> = loaded.files.iter().map(|f| f.canon.clone()).collect();
    if replaces_an_input(&args, &inputs) {
        return ExitCode::from(2);
    }
    let make = |mut checked: Checked| {
        if args.window {
            web::explain_window(&mut checked, &loaded);
        }
        checked.code = again.as_ref().and_then(|_| vow_cli::code::Code::open(&cache_dir()));
        let around = |diags| commands::help::ways_around(args.cmd.name(), diags);
        let mut made = make(&args, &mut checked, page.as_ref())?.map_err(around);
        let mut found = Found::default();
        if (args.stack || args.waits) && checked.ok() {
            let (diags, all) = find(&args, &checked)?;
            found = all;
            if !diags.is_empty() {
                made = Err(around(diags));
            }
        }
        Ok((checked, made, found))
    };
    let whole = || make(check_loaded(checker(&args), &loaded));
    let made = match in_units(&args, &loaded).map(make) {
        // Lowering reads more declarations than checking does.
        Some(Ok((checked, ..))) if vow_cli::units::damaged(&cache_dir(), &checked) => whole(),
        Some(made) => made,
        None => whole(),
    };
    let (checked, made, found) = match made {
        Ok(all) => all,
        Err(status) => return status,
    };
    if let Some(remote::Program { address, digest, .. }) = far.filter(|_| checked.ok()) {
        let reached = Effects::new(&checked, &loaded).reach(&["main".into()], &|_, _| false);
        complain!("vow: {address} (SHA-256 {digest}) reaches: {}", reached.kinds().words());
    }
    let diags = made.as_ref().err().unwrap_or(&checked.diags);
    let c = &checked.checker;
    let (out, err) = report(&args, &checked, diags, (c.reused(), c.rechecked()), &found);
    let mut ran = Ran { ok: diags.is_empty(), out, err, inputs, files: Vec::new() };
    if let (Some(again), Some(asked)) = (&again, &asked) {
        // The next run finds in the cache what this one put there, and says so.
        let left = (c.reused() + c.rechecked().unwrap_or(0)).saturating_sub(c.kept());
        let (out, err) = report(&args, &checked, diags, (c.kept(), c.rechecked().map(|_| left)), &found);
        let kept = Ran { out, err, files: made.unwrap_or_default(), ..ran.clone() };
        again.keep(asked, &kept);
        ran.files = kept.files;
    } else {
        ran.files = made.unwrap_or_default();
    }
    if !args.no_cache {
        vow_cache::tidy(&cache_dir(), vow_cache::MOST);
    }
    let status = deliver(&args, &ran, None);
    // The process ends now, and freeing every term first takes a tenth of the time.
    std::mem::forget((checked, loaded));
    status
}

type Part = std::io::Result<Option<Vec<u8>>>;

fn read_part(path: &Option<String>) -> Part {
    path.as_ref().map(std::fs::read).transpose()
}

/// Where runs like this one are kept: with the same file, command and options.
fn again(args: &Args, page: Option<&(Part, Part)>) -> Option<Again> {
    let testing = cfg!(debug_assertions) && std::env::var_os(vow_cli::testing::REJECT_VAR).is_some();
    // What is counted is counted while the code is made.
    if args.no_cache || args.counts || testing {
        return None;
    }
    let target = args.target.or(if args.cmd == Cmd::Run { Target::host() } else { None });
    let command = args.cmd.name();
    let options = format!("{command} {:?} {} {} {:?}", target, args.json, args.no_recheck, options(args));
    let checks = (args.stack, args.most, args.ends, args.waits);
    let more = format!("{} {} {} {checks:?} {:?}", args.window, args.symbols, args.loader, Target::host());
    let mut conditions = vec![args.file.clone().into_bytes(), options.into_bytes(), more.into_bytes()];
    if let Some(target) = target.filter(|t| args.loader || matches!(t, Target::Component | Target::Wasi2)) {
        conditions.push(output_stem(args, target).into_bytes());
    }
    if let (Some(kind), Some(target)) = (args.emit, target) {
        conditions.push(format!("{kind:?} {}", library_file(args, target)).into_bytes());
    }
    if let Some((site, (style, script))) = args.site.as_ref().zip(page) {
        for text in [&site.title, &site.lang, &site.base] {
            conditions.push(format!("{text:?}").into_bytes());
        }
        for part in [style, script] {
            conditions.push(match part.as_ref().ok()? {
                Some(bytes) => sha256(bytes).to_vec(),
                None => Vec::new(),
            });
        }
    }
    Again::open(&cache_dir(), &conditions.iter().map(Vec::as_slice).collect::<Vec<_>>())
}

/// Does what the last run did, if nothing has changed since.
fn repeat(args: &Args, again: &Again) -> Option<ExitCode> {
    let found = again.find()?;
    if replaces_an_input(args, &found.inputs) {
        return Some(ExitCode::from(2));
    }
    let single = args.cmd == Cmd::Build && args.site.is_none() && found.files.len() == 1 && found.ok;
    let there = args.target.filter(|_| single).zip(found.files.first()).filter(|(t, f)| f.is_at(&output_path(args, *t), mode(*t)));
    let files = match there {
        Some(_) => Vec::new(),
        None => (0..found.files.len()).map(|i| Some((found.files[i].name.clone(), again.contents(&found, i)?))).collect::<Option<_>>()?,
    };
    let there = there.map(|(_, f)| f.size);
    Some(deliver(args, &Ran { ok: found.ok, out: found.out, err: found.err, inputs: found.inputs, files }, there))
}

/// Whether `vow build` would write over the root or a file that it imports. Then it says so.
fn replaces_an_input(args: &Args, inputs: &[PathBuf]) -> bool {
    let (Cmd::Build, Some(target)) = (args.cmd, args.target) else { return false };
    replaces(args, inputs, &output_path(args, target))
}

fn replaces(args: &Args, inputs: &[PathBuf], out: &Path) -> bool {
    let input = std::iter::once(Path::new(&args.file)).chain(inputs.iter().map(PathBuf::as_path)).find(|i| same_file(i, out));
    if let Some(input) = input {
        complain!("vow: the output {} is the input file {}; choose another -o\n{}", out.display(), input.display(), help::usage("build"));
    }
    input.is_some()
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

/// The program as [`check_loaded`] checks it, without a look at the files that were checked before. `None` where that does not go.
fn in_units(args: &Args, loaded: &load::Loaded) -> Option<Checked> {
    let testing = cfg!(debug_assertions) && std::env::var_os(vow_cli::testing::REJECT_VAR).is_some();
    // What a page is made of is looked for among all declarations.
    if args.no_cache || args.site.is_some() || testing {
        return None;
    }
    vow_cli::units::check(&cache_dir(), loaded, !args.no_recheck).ok()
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

/// What `vow check --stack` and `--waits` find in a program that is right.
#[derive(Default)]
struct Found {
    stack: Option<Report>,
    waits: Option<order::Report>,
}

/// [`Found`], and what is wrong with the program. An error of another kind has been said.
fn find(args: &Args, c: &Checked) -> Result<(Vec<Diag>, Found), ExitCode> {
    // Without a native target here the numbers are those of another machine.
    let target = Target::host().unwrap_or(Target::LinuxX86_64);
    if !args.window && web::is_page(c) {
        complain!("vow: this is a page, which a browser runs; `vow check --window --stack` and `--window --waits` are about its window");
        return Err(ExitCode::from(2));
    }
    let stack = args.stack.then(|| Report::of(c, target, args.window, !args.no_validate)).transpose();
    let waits = args.waits.then(|| order::Report::of(c, args.window)).transpose();
    // What one of them finds is right, whatever is wrong for the other.
    let mut diags = Vec::new();
    let stack = stack.unwrap_or_else(|wrong| {
        diags.extend(wrong);
        None
    });
    let waits = waits.unwrap_or_else(|wrong| {
        diags.extend(wrong);
        None
    });
    diags.extend(stack.as_ref().zip(args.most).map_or(Vec::new(), |(s, most)| s.check(most)));
    Ok((diags, Found { stack, waits }))
}

/// How many declarations were taken from the cache and how many the second checker checked, if it runs.
type Counts = (usize, Option<usize>);

fn summary(args: &Args, c: &Checked, (reused, rechecked): Counts) -> String {
    let axioms = if c.axioms.is_empty() { "none".to_string() } else { c.axioms.join(", ") };
    let laws = if c.laws.is_empty() { String::new() } else { format!("; library laws used: {}", c.laws.join(", ")) };
    let second = match rechecked {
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
    let foreign = vow_cli::foreign::listed(&c.foreign, args.cmd == Cmd::Check);
    format!(
        "ok: {} declarations, {reused} reused from cache, {second}; axioms used: {axioms}{laws}{packages}{foreign}{}",
        c.declarations,
        replaced(&c.replaced, args.cmd == Cmd::Check)
    )
}

/// The lines about what runs instead of what: each function, or how many. Those of the library only `--json` has.
fn replaced(all: &[vow_lower::Replacement], each: bool) -> String {
    let mut out = String::new();
    for of in all.chunk_by(|a, b| a.package == b.package) {
        let Some(package) = &of[0].package else { continue };
        let by = if package.is_empty() { "the program".to_string() } else { format!("package {package}") };
        out.push_str(&format!("\nreplaced by `compile fn` of {by}: {} function{}", of.len(), if of.len() == 1 { "" } else { "s" }));
        if each {
            out.extend(of.iter().map(|r| format!("\n  {} runs as {} ({})", r.function, r.by, r.lemma)));
        } else {
            out.push_str(", which `vow check` lists");
        }
    }
    out
}

/// A function that runs as another one. The library counts as a package `std`, which no other can be called.
fn replacement(r: &vow_lower::Replacement, sources: &[vow_cli::Source]) -> Json {
    let source = sources.get(r.at.file as usize);
    let package = r.package.as_deref().unwrap_or(vow_cli::STD_PREFIX);
    let text = |s: &str| Json::str(s.to_string());
    Json::Obj(vec![
        ("package", text(package)),
        ("name", text(&r.function)),
        ("runs", text(&r.by)),
        ("lemma", text(&r.lemma)),
        ("file", text(source.map_or("", |s| &s.path))),
        ("line", Json::Num(source.map_or(0, |s| render::position(&s.text, r.at.start as usize).line as i64))),
    ])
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

/// The diagnostics and the summary (text) or the JSON document, for standard output and standard error.
fn report(args: &Args, c: &Checked, diags: &[Diag], counts: Counts, found: &Found) -> (String, String) {
    if args.json {
        let mut doc = vec![
            ("ok", Json::Bool(diags.is_empty())),
            ("diagnostics", Json::Arr(diags.iter().map(|d| render::json(d, &c.sources, &args.file)).collect())),
            ("declarations", Json::Num(c.declarations as i64)),
            ("reused", Json::Num(counts.0 as i64)),
            ("recheck", Json::Bool(counts.1.is_some())),
            ("rechecked", Json::Num(counts.1.unwrap_or(0) as i64)),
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
            ("replaced", Json::Arr(c.replaced.iter().map(|r| replacement(r, &c.sources)).collect())),
        ];
        if args.ends && c.ok() {
            doc.push(("ends", ends::Report::of(c).json(c)));
        }
        doc.extend(not_compared().map(|(n, _)| ("not_compared", Json::Num(n as i64))));
        doc.extend(found.stack.as_ref().map(|s| ("stack", s.json(c))));
        doc.extend(found.waits.as_ref().map(|w| ("waits", w.json(c))));
        return (Json::Obj(doc).encode(), String::new());
    }
    let mut err = String::new();
    for d in diags {
        err.push_str(&render::human(d, &c.sources, &args.file));
    }
    if diags.is_empty() {
        if let Some((_, says)) = not_compared() {
            err.push_str(&format!("{says}\n"));
        }
        // Beside what the program prints this would be noise, unless something was assumed.
        if args.cmd != Cmd::Run {
            let mut out = summary(args, c, counts);
            for (_, says) in &c.said.exports {
                out.push_str(&format!("\n{says}"));
            }
            for (name, what) in &c.said.unread {
                out.push_str(&format!("\nnot compared with its file: `{name}` ({what})"));
            }
            if args.ends {
                out.push_str(&format!("\n{}", ends::Report::of(c).text(c).trim_end()));
            }
            if let Some(s) = &found.stack {
                out.push_str(&format!("\n{}", s.text(c).trim_end()));
            }
            if let Some(w) = &found.waits {
                out.push_str(&format!("\n{}", w.text(c).trim_end()));
            }
            return (out, err);
        }
        if !c.axioms.is_empty() || c.packages.iter().any(|p| !p.axioms.is_empty()) {
            err.push_str(&format!("{}\n", summary(args, c, counts)));
        }
    } else {
        err.push_str(&format!("{} error(s)\n{}", diags.len(), guide::more(diags)));
        if let Some(w) = &found.waits {
            return (w.text(c).trim_end().to_string(), err);
        }
    }
    (String::new(), err)
}

/// Prints what [`report`] made.
fn show(ran: &Ran) {
    if !ran.err.is_empty() {
        complain!("{}", ran.err.strip_suffix('\n').unwrap_or(&ran.err));
    }
    if !ran.out.is_empty() {
        say!("{}", ran.out);
    }
}

fn default_output(file: &str, target: Target) -> PathBuf {
    let p = Path::new(file);
    let stem = p.file_stem().map(|s| s.to_os_string()).unwrap_or_else(|| "out".into());
    let mut out = p.with_file_name(stem);
    if target.is_wasm() {
        out.set_extension("wasm");
    }
    if target.is_windows() {
        out.set_extension("exe");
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

/// What its file will be called, which a shared library says of itself.
fn library_file(args: &Args, target: Target) -> String {
    output_path(args, target).file_name().unwrap_or_default().to_string_lossy().into_owned()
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
    vow_backend::Options {
        optimize: !args.no_opt,
        vectors,
        threads,
        small,
        stoppable,
        validate: !args.no_validate,
        counts: Some(&COUNTS),
        ..Default::default()
    }
}

/// What the check of the machine code has compared.
static COUNTS: vow_backend::Counts = vow_backend::Counts::new(vow_backend::Compared::NOTHING);

/// How many functions were too large for the comparison with what they were before the optimiser, and the sentence that says so.
fn not_compared() -> Option<(usize, String)> {
    let n = COUNTS.lock().ok().map(|c| c.passes.unknown).filter(|n| *n > 0)?;
    let what = if n == 1 { "1 function was" } else { &format!("{n} functions were") };
    Some((n, format!("note: {what} not compared with what the program says, since that takes too long; the optimiser did little there")))
}

/// Prints it, if there is a check of what was built.
fn say_counts(args: &Args) {
    let Some(c) = COUNTS.lock().ok().filter(|_| args.counts && !args.json) else { return };
    if c.functions == 0 {
        let why = match args.target {
            _ if args.no_validate => "--no-validate leaves that out",
            Some(target) if target.is_wasm() => "WebAssembly has no registers, which is what the check is for",
            _ if args.no_opt => "with --no-opt the values of a program for x86-64 are on the stack only",
            _ => "a function is too large for the optimising code generator, so all of it is made as with --no-opt",
        };
        return say!("the machine code was not compared with the program: {why}");
    }
    let constants = c.constants + c.unseen;
    say!("compared {} instructions in {} functions with {} of the machine", c.instructions, c.functions, c.steps);
    say!("of {constants} constants in them {} are in the code, and {} were not compared", c.constants, c.unseen);
    let p = &c.passes;
    say!(
        "the passes made {} instructions of {} in {} functions, and {} of these have fewer passes",
        p.after,
        p.before,
        p.functions,
        p.fewer.len()
    );
    for f in &p.fewer {
        say!("fewer passes for {}, as the check did not follow all of them", f.name);
        f.why.iter().for_each(|why| say!("  {why}"));
    }
}

fn mode(target: Target) -> u32 {
    if target.is_wasm() {
        0o644
    } else {
        0o755
    }
}

type Files = Vec<(String, Vec<u8>)>;

/// The name of the output without its ending, which is in some of what is made.
fn output_stem(args: &Args, target: Target) -> String {
    output_path(args, target).file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()
}

/// The program, and the files that belong beside it.
fn program(args: &Args, c: &mut Checked, target: Target) -> Result<Files, Vec<Diag>> {
    let options = vow_backend::Options { deletes_itself: args.cmd == Cmd::Run, ..options(args) };
    let mut beside = Vec::new();
    let bytes = if matches!(target, Target::Component | Target::Wasi2) {
        let stem = output_stem(args, target);
        let made = match target {
            Target::Component => component::build(c, &stem, &options)?,
            _ => component::build_program(c, &stem, &options)?,
        };
        beside.push((format!("{stem}.wit"), made.wit));
        made.bytes
    } else if args.symbols {
        build_with_symbols(c, target, &options, false)?.file()
    } else if args.window {
        build_window(c, target, &options)?
    } else {
        build(c, target, &options)?
    };
    if args.loader {
        beside = web::loader(&bytes, &output_stem(args, target), &vow_lower::interface(c.checker.env()));
    }
    let beside = beside.into_iter().map(|(name, text)| (name, text.into_bytes()));
    Ok(std::iter::once((String::new(), bytes)).chain(beside).collect())
}

/// What `vow build` and `vow run` make of a program, or what is wrong with it. An error of another kind has been said.
fn make(args: &Args, c: &mut Checked, page: Option<&(Part, Part)>) -> Result<Result<Files, Vec<Diag>>, ExitCode> {
    let Some(target) = args.target.or(if args.cmd == Cmd::Run { Target::host() } else { None }).filter(|_| args.cmd != Cmd::Check) else {
        if args.cmd == Cmd::Run {
            complain!("vow: {NO_HOST}");
            return Err(ExitCode::from(RUN_NOT_STARTED));
        }
        return Ok(if c.ok() { Ok(Vec::new()) } else { Err(c.diags.clone()) });
    };
    if let Some(kind) = args.emit {
        let name = library_name(args);
        let built = library::build(c, target, kind, (&name, &library_file(args, target)), &options(args));
        // The import library stands beside the DLL as `NAME.dll.lib`, since `NAME.lib` is the static one.
        let import = format!("{}.lib", library_file(args, target));
        return Ok(built.map(|b| {
            let import = b.import.map(|bytes| (import, bytes));
            [(String::new(), b.bytes), (format!("{name}.h"), b.header.into_bytes())].into_iter().chain(import).collect()
        }));
    }
    let Some((site, (style, script))) = args.site.as_ref().zip(page) else {
        return Ok(program(args, c, target));
    };
    let mut parts = Vec::new();
    for (path, part) in [(&site.style, style), (&site.script, script)] {
        match part {
            Ok(b) => parts.push(b.clone()),
            Err(e) => {
                complain!("vow: cannot read {}: {e}", path.as_deref().unwrap_or_default());
                return Err(ExitCode::from(2));
            }
        }
    }
    let script = parts.pop().flatten();
    let style = parts.pop().flatten();
    let stem = Path::new(&args.file).file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let site = web::Site {
        title: site.title.clone().unwrap_or(stem),
        lang: site.lang.clone().unwrap_or_else(|| "en".into()),
        base: site.base.clone().unwrap_or_default(),
        style,
        script,
    };
    Ok(web::bundle(c, &options(args), &site))
}

/// Writes or starts what was made, and prints what is to be said. `there`: the size of the file to write if it is in its
/// place already.
fn deliver(args: &Args, ran: &Ran, there: Option<usize>) -> ExitCode {
    if !ran.ok {
        show(ran);
        return ExitCode::from(if args.cmd == Cmd::Run { RUN_NOT_BUILT } else { 1 });
    }
    if let (Cmd::Build, Some(target), None) = (args.cmd, args.target, &args.out) {
        if let Err(why) = own_place(&output_path(args, target)) {
            complain!("vow: {why}");
            return ExitCode::from(2);
        }
    }
    // What is written beside the output has names of its own. The files of `--site` go into a directory that has nothing else in it.
    if let (Cmd::Build, Some(target), None) = (args.cmd, args.target, &args.site) {
        let out = output_path(args, target);
        if ran.files.iter().skip(1).any(|(name, _)| replaces(args, &ran.inputs, &out.with_file_name(name))) {
            return ExitCode::from(2);
        }
    }
    match (args.cmd, args.target) {
        (Cmd::Check, _) => show(ran),
        (Cmd::Run, _) => return start(args, ran),
        (Cmd::Build, None) => return ExitCode::from(2),
        (Cmd::Build, Some(target)) if args.site.is_some() => {
            let dir = output_path(args, target);
            if let Err(e) = web::write_site(&dir, &ran.files) {
                complain!("vow: cannot write {}: {e}", dir.display());
                return ExitCode::from(2);
            }
            show(ran);
            if !args.json {
                for (name, bytes) in &ran.files {
                    say!("wrote {} ({} bytes)", dir.join(name).display(), bytes.len());
                }
            }
            say_counts(args);
        }
        (Cmd::Build, Some(target)) => {
            return match (args.emit, ran.files.as_slice()) {
                (Some(kind), [(_, bytes), (name, header), import @ ..]) => {
                    write_library(args, ran, (kind, bytes), (name, header), import, &output_path(args, target))
                }
                _ => write(args, ran, target, there),
            }
        }
    }
    ExitCode::SUCCESS
}

fn write(args: &Args, ran: &Ran, target: Target, there: Option<usize>) -> ExitCode {
    let (bytes, beside) = ran.files.split_first().map_or((&[][..], &[][..]), |((_, bytes), beside)| (bytes, beside));
    let out = output_path(args, target);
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
        // The second line says who wrote it. Two targets write a `.wit` file, each with its own name in that line.
        let second =
            |text: &[u8]| String::from_utf8_lossy(text).lines().nth(1).map(|l| l.replace(Target::Wasi2.name(), Target::Component.name()));
        let ours = |old: &[u8]| second(old) == second(text);
        if path.symlink_metadata().is_ok_and(|m| !m.is_file() || !std::fs::read(&path).is_ok_and(|old| ours(&old))) {
            complain!("vow: {} is there already and is not from `vow build`; move it, or write the module elsewhere", path.display());
            return ExitCode::from(2);
        }
    }
    if there.is_none() {
        if let Err(e) = write_file(&out, bytes, mode(target)) {
            complain!("vow: cannot write {}: {e}", out.display());
            return ExitCode::from(2);
        }
    }
    for (name, text) in beside {
        let path = out.with_file_name(name);
        if let Err(e) = write_file(&path, text, 0o644) {
            complain!("vow: cannot write {}: {e}", path.display());
            return ExitCode::from(2);
        }
    }
    show(ran);
    if !args.json {
        let beside: String = beside.iter().map(|(name, _)| format!(", and {name} beside it")).collect();
        say!("wrote {} ({} bytes){beside}", out.display(), there.unwrap_or(bytes.len()));
    }
    say_counts(args);
    ExitCode::SUCCESS
}

/// Writes a library, and beside it its header and what else a linker needs, the `import` library of a DLL.
fn write_library(
    args: &Args,
    ran: &Ran,
    (kind, bytes): (library::Kind, &[u8]),
    (name, text): (&str, &[u8]),
    import: &[(String, Vec<u8>)],
    out: &Path,
) -> ExitCode {
    let header = out.with_file_name(name);
    if header == out {
        complain!("vow: {} is where the header goes; choose another -o", out.display());
        return ExitCode::from(2);
    }
    let ours = |old: &[u8]| old.starts_with(library::MARK.as_bytes());
    if header.symlink_metadata().is_ok_and(|m| !m.is_file() || !std::fs::read(&header).is_ok_and(|old| ours(&old))) {
        complain!("vow: {} is there already and is not from `vow build`; move it, or write the library elsewhere", header.display());
        return ExitCode::from(2);
    }
    let mode = if kind == library::Kind::Shared { 0o755 } else { 0o644 };
    let import: Vec<_> = import.iter().map(|(name, bytes)| (out.with_file_name(name), &bytes[..], 0o644)).collect();
    for (path, bytes, mode) in [(out.to_path_buf(), bytes, mode), (header, text, 0o644)].iter().chain(&import) {
        if let Err(e) = write_file(path, bytes, *mode) {
            complain!("vow: cannot write {}: {e}", path.display());
            return ExitCode::from(2);
        }
    }
    show(ran);
    if !args.json {
        let more: String = ran.files.iter().skip(2).map(|(name, _)| format!(" and {name}")).collect();
        say!("wrote {} ({} bytes), and {name}{more} beside it", out.display(), bytes.len());
    }
    say_counts(args);
    ExitCode::SUCCESS
}

fn start(args: &Args, ran: &Ran) -> ExitCode {
    let bytes = ran.files.first().map_or(&[][..], |(_, b)| b);
    show(ran);
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    let exe = std::env::temp_dir().join(format!("vow-run-{}-{nanos}{}", std::process::id(), std::env::consts::EXE_SUFFIX));
    if let Err(e) = write_file(&exe, bytes, 0o700) {
        complain!("vow: cannot write {}: {e}", exe.display());
        return ExitCode::from(RUN_NOT_STARTED);
    }
    let e = host::become_program(&exe, &args.program_args);
    complain!("vow: cannot run {}: {e}", exe.display());
    ExitCode::from(RUN_NOT_STARTED)
}
