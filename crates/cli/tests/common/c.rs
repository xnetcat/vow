//! The C side of the tests of calls between Vow and C: a shared library for every system whose programs run here. Those of Windows run on
//! Linux in `windows_host/host.c`, which has the few functions of the system that they need.

use super::*;

/// Whether programs for Windows run on this Linux: it needs `clang` and `lld-link`.
fn windows_host() -> Option<&'static Path> {
    static HOST: OnceLock<Option<PathBuf>> = OnceLock::new();
    HOST.get_or_init(|| {
        if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            return None;
        }
        if clang().is_none() || lld_link().is_none() {
            println!("skipped: no program for Windows runs here without clang and lld-link");
            return None;
        }
        // Nothing removes a static at the end, so each run removes those of the runs that are over.
        let all = Path::new(env!("CARGO_TARGET_TMPDIR"));
        for old in std::fs::read_dir(all).into_iter().flatten().flatten() {
            let process = old.file_name().to_str().and_then(|n| n.strip_prefix("windows-host-")?.parse::<u32>().ok());
            if process.is_some_and(|p| !Path::new(&format!("/proc/{p}")).exists()) {
                let _ = std::fs::remove_dir_all(old.path());
            }
        }
        let dir = all.join(format!("windows-host-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("directory");
        let (host, source) = (dir.join("host"), root().join("crates/cli/tests/windows_host/host.c"));
        let out = run_cmd(Command::new("cc").args(["-O1", "-w", "-pthread", "-o"]).arg(&host).arg(source), Duration::from_secs(60));
        assert_eq!(out.status, Some(0), "cc: {}", out.stderr);
        Some(host)
    })
    .as_deref()
}

fn first(names: &[&'static str]) -> Option<&'static str> {
    let there = |n: &&&str| {
        let mut c = Command::new(n);
        c.arg("--version").stdout(Stdio::null()).stderr(Stdio::null()).status().is_ok_and(|s| s.success())
    };
    names.iter().find(there).copied()
}

fn clang() -> Option<&'static str> {
    static CLANG: OnceLock<Option<&str>> = OnceLock::new();
    *CLANG.get_or_init(|| first(&["/usr/bin/clang", "clang", "clang-18"]))
}

fn lld_link() -> Option<&'static str> {
    static LINK: OnceLock<Option<&str>> = OnceLock::new();
    *LINK.get_or_init(|| first(&["lld-link", "lld-link-18"]))
}

/// The targets whose programs run here, this machine first.
pub fn targets() -> Vec<&'static str> {
    let mut all = vec![native()];
    all.extend(rosetta().then_some("macos-x86_64"));
    all.extend(windows_host().map(|_| "windows-x86_64"));
    all
}

/// The name of a target in a `link` line.
pub fn system(target: &str) -> &str {
    target.split('-').next().expect("a system")
}

/// The command that runs the program `exe` for `target`.
pub fn command(target: &str, exe: &Path) -> Command {
    match windows_host().filter(|_| system(target) == "windows") {
        Some(host) => {
            let mut c = Command::new(host);
            c.arg(exe);
            c
        }
        None => Command::new(exe),
    }
}

/// The functions that a source of C exports: those that begin at the start of a line and are not `static`.
fn exports(source: &str) -> Vec<String> {
    let line = |l: &str| {
        let (head, _) = l.split_once('(')?;
        let plain = head.chars().all(|c| c.is_alphanumeric() || "_* ".contains(c)) && head.contains(' ') && !head.starts_with(' ');
        let name = head.rsplit([' ', '*']).next()?;
        let other = ["static ", "typedef ", "return "].iter().any(|w| head.starts_with(w));
        (plain && !other && name != "DllMain" && !l.trim_end().ends_with(';')).then(|| name.to_string())
    };
    source.lines().filter_map(|l| line(l.strip_prefix("extern \"C\" ").unwrap_or(l))).collect()
}

/// Makes a shared library `name` of `source` in `dir` for every system whose programs run here, and gives the `link` line for a manifest.
pub fn library(dir: &Path, name: &str, source: &Path, options: &[&str]) -> String {
    let mut line = format!("link {name}");
    for target in targets().into_iter().filter(|t| *t != "macos-x86_64" || *t == native()) {
        line += &format!(" {} \"{}\"", system(target), linked(target, &shared(target, dir, name, source, options)));
    }
    line + "\n"
}

/// How a `link` line names the file. `host.c` has the files of this machine on a disk `Z:`, for a path without a disk is relative there.
pub fn linked(target: &str, file: &Path) -> String {
    let disk = if system(target) == "windows" && !cfg!(windows) { "Z:" } else { "" };
    format!("{disk}{}", s(file).replace('\\', "/"))
}

/// The file of the shared library.
pub fn shared(target: &str, dir: &Path, name: &str, source: &Path, options: &[&str]) -> PathBuf {
    let done = |c: &mut Command| {
        let out = run_cmd(c, Duration::from_secs(60));
        assert_eq!(out.status, Some(0), "{c:?}: {}{}", out.stdout, out.stderr);
    };
    if system(target) != "windows" {
        let file = dir.join(format!("lib{name}.so"));
        let mut cc = Command::new(if source.extension().is_some_and(|e| e == "cpp") { "c++" } else { "cc" });
        if cfg!(target_os = "macos") {
            // One file for both processors.
            cc.args(["-arch", "arm64", "-arch", "x86_64"]);
        }
        done(cc.args(["-shared", "-fPIC", "-pthread"]).args(options).arg("-o").arg(&file).arg(source));
        return file;
    }
    let file = dir.join(format!("{name}.dll"));
    let names = exports(&std::fs::read_to_string(source).expect("read"));
    if cfg!(windows) {
        // Clang takes the headers and the linker of Visual Studio, as `cl` does.
        let mut c = Command::new("clang");
        c.arg("-Wl,/NODEFAULTLIB:libcmt")
            .args(["-shared", "-fms-runtime-lib=dll", "-D_CRT_SECURE_NO_WARNINGS"])
            .args(options)
            .arg("-o")
            .arg(&file)
            .arg(source);
        done(c.args(names.iter().map(|n| format!("-Wl,/EXPORT:{n}"))));
        return file;
    }
    let (object, system) = (dir.join(format!("{name}.obj")), ucrt());
    let include = root().join("crates/cli/tests/windows_host/include");
    let mut c = Command::new(clang().expect("clang"));
    // A stack of Linux grows wherever it is touched: no `__chkstk`.
    c.args(["--target=x86_64-pc-windows-msvc", "-mno-stack-arg-probe", "-c", "-isystem"])
        .arg(include)
        .args(["-include", "stdlib.h"])
        .args(options)
        .arg("-o")
        .arg(&object)
        .arg(source);
    done(&mut c);
    let start = std::fs::read_to_string(source).expect("read").contains("int DllMain(");
    let mut link = Command::new(lld_link().expect("lld-link"));
    link.args(["/dll", if start { "/entry:DllMain" } else { "/noentry" }]).arg(format!("/out:{}", s(&file))).arg(&object).args(system);
    done(link.args(names.iter().map(|n| format!("/export:{n}"))));
    file
}

/// Import libraries for the functions of the system: those that `host.c` has, and all that a library in Vow may name, of which a call of
/// one that is not there ends the program with a message.
pub fn ucrt() -> &'static [PathBuf] {
    static MADE: OnceLock<Vec<PathBuf>> = OnceLock::new();
    MADE.get_or_init(|| {
        let dir = windows_host().expect("a host").parent().expect("directory");
        let host = std::fs::read_to_string(root().join("crates/cli/tests/windows_host/host.c")).expect("read");
        let runtime = std::fs::read_to_string(root().join("crates/backend/src/x86win/system.rt")).expect("read");
        ["kernel32", "ntdll", "ws2_32", "ucrtbase"]
            .iter()
            .map(|library| {
                let names = host.split([' ', '\n']).collect::<Vec<_>>().join(" ");
                let start = format!("(\"{library}\", ");
                let here = names.split(&start).skip(1).map(|n| n.split([',', ')']).next().expect("a name").to_string());
                let part = runtime.split(&format!("dll {library} {{")).nth(1).and_then(|r| r.split('}').next()).unwrap_or("");
                let named = part.lines().filter_map(|l| l.trim().split_once('(')?.0.rsplit(' ').next().map(str::to_string));
                let names: std::collections::BTreeSet<String> = here.chain(named).collect();
                let text = format!("LIBRARY {library}.dll\nEXPORTS\n{}\n", names.into_iter().collect::<Vec<_>>().join("\n"));
                let (def, lib) = (dir.join(format!("{library}.def")), dir.join(format!("{library}.lib")));
                std::fs::write(&def, text).expect("write");
                let mut c = Command::new(lld_link().expect("lld-link"));
                c.args(["/lib", "/machine:x64"]).arg(format!("/def:{}", s(&def))).arg(format!("/out:{}", s(&lib)));
                assert_eq!(run_cmd(&mut c, Duration::from_secs(60)).status, Some(0), "{c:?}");
                lib
            })
            .collect()
    })
}

/// Compiles and links the program `exe` of C in `dir` from `files`: sources, objects and libraries. The headers of `dir` are found, and for
/// Windows those few of POSIX that `windows_host/posix` has. For a DLL its import library is linked.
pub fn program(target: &str, dir: &Path, exe: &str, files: &[&Path], options: &[&str]) -> PathBuf {
    const STRICT: [&str; 3] = ["-Wall", "-Wextra", "-Werror"];
    let done = |c: &mut Command| {
        let out = run_cmd(c, Duration::from_secs(120));
        // The compiler and the linker have nothing to say about the files.
        assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), "", ""), "{c:?}");
    };
    if system(target) != "windows" {
        let exe = dir.join(exe);
        let mut cc = Command::new("cc");
        cc.args(STRICT).args(["-pthread", "-I"]).arg(dir).args(options).args(files);
        if files.iter().any(|f| f.extension().is_some_and(|e| e == "so" || e == "dylib")) {
            cc.arg(format!("-Wl,-rpath,{}", s(dir)));
        }
        done(cc.arg("-o").arg(&exe));
        return exe;
    }
    let host = root().join("crates/cli/tests/windows_host");
    let exe = dir.join(format!("{exe}.exe"));
    let imported = |f: &&Path| match f.extension().is_some_and(|e| e == "dll") {
        true => Some(f.with_extension("dll.lib")).filter(|f| f.exists()).unwrap_or_else(|| f.with_extension("lib")),
        false => f.to_path_buf(),
    };
    let files: Vec<PathBuf> = files.iter().map(imported).collect();
    if cfg!(windows) {
        let mut c = Command::new("clang");
        c.args(STRICT)
            .args(["-fms-runtime-lib=dll", "-D_CRT_SECURE_NO_WARNINGS", "-I"])
            .arg(host.join("posix"))
            .arg("-I")
            .arg(dir)
            .args(options)
            .args(&files);
        // The driver names the static C library to the linker, too.
        done(c.arg(host.join("binary.c")).arg("-Wl,/NODEFAULTLIB:libcmt").arg("-o").arg(&exe));
        return exe;
    }
    let mut link = Command::new(lld_link().expect("lld-link"));
    link.args(["/subsystem:console", "/nodefaultlib", "/noimplib"]).arg(format!("/out:{}", s(&exe))).args(ucrt());
    let start = host.join("start.c");
    for file in files.iter().chain([&start]) {
        if file.extension().is_none_or(|e| e != "c") {
            link.arg(file);
            continue;
        }
        let object = dir.join(format!("{}-c.obj", file.file_stem().and_then(|n| n.to_str()).expect("a name")));
        let mut c = Command::new(clang().expect("clang"));
        c.args(["--target=x86_64-pc-windows-msvc", "-c", "-isystem"]).arg(host.join("include")).args(["-include", "stdlib.h"]).args(STRICT);
        done(c.arg("-I").arg(host.join("posix")).arg("-I").arg(dir).args(options).arg("-o").arg(&object).arg(file));
        link.arg(object);
    }
    done(&mut link);
    exe
}

/// The file that `vow build --emit KIND` writes for the library `name`.
pub fn emitted(target: &str, dir: &Path, name: &str, kind: &str) -> PathBuf {
    dir.join(match (system(target), kind) {
        ("windows", "obj") => format!("{name}.obj"),
        ("windows", "lib") => format!("{name}.lib"),
        ("windows", _) => format!("{name}.dll"),
        (_, "obj") => format!("{name}.o"),
        (_, "lib") => format!("lib{name}.a"),
        ("macos", _) => format!("lib{name}.dylib"),
        _ => format!("lib{name}.so"),
    })
}
