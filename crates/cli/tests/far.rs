//! What `vow` does with the network, from a server on this machine: `vow run URL` and `vow update`. And `vow completions`.

mod common;
use common::*;

use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

const LIMIT: Duration = Duration::from_secs(120);

/// Serves `files`, by path, until the test ends: with status 200, or what a path says that starts with `/to`: the way to another. What
/// starts with `/endless` does not end, and its size is not said.
fn serve(files: Vec<(String, Vec<u8>)>) -> String {
    let listener = TcpListener::bind("127.0.0.1:0").expect("a port");
    let base = format!("http://{}", listener.local_addr().expect("an address"));
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { continue };
            let mut head = Vec::new();
            let mut b = [0; 1];
            while !head.ends_with(b"\r\n\r\n") && stream.read(&mut b).is_ok_and(|n| n == 1) {
                head.push(b[0]);
            }
            let head = String::from_utf8_lossy(&head).into_owned();
            let path = head.split(' ').nth(1).unwrap_or_default().split('?').next().unwrap_or_default();
            let found = files.iter().find(|f| f.0 == path);
            let (status, more) = match found {
                Some((p, to)) if p.starts_with("/to") => ("302 Found", format!("Location: {}\r\n", String::from_utf8_lossy(to))),
                Some(_) => ("200 OK", String::new()),
                None => ("404 Not Found", String::new()),
            };
            let body = found.map_or(&[][..], |f| &f.1);
            if path.starts_with("/endless") {
                let _ = write!(stream, "HTTP/1.1 200 OK\r\nConnection: close\r\n\r\n");
                while stream.write_all(&[b' '; 65536]).is_ok() {}
                continue;
            }
            let _ = write!(stream, "HTTP/1.1 {status}\r\n{more}Content-Length: {}\r\nConnection: close\r\n\r\n", body.len());
            let _ = stream.write_all(body);
        }
    });
    base
}

const PROGRAM: &str = "import \"std/env.vow\";\nimport \"std/text.vow\";\nproc main() -> i64 {\n  io.print_str(\"from afar\\n\");\n  match env.args() { ok(l) => { let n = text.length(l); text.drop_list(l); n }, error(code) => 99 }\n}\n";

#[test]
fn a_program_from_an_address() {
    let digest = |b: &[u8]| vow_kernel::sha256(b).iter().map(|b| format!("{b:02x}")).collect::<String>();
    let base = serve(vec![
        ("/a/prog.vow".into(), PROGRAM.into()),
        ("/two.vow".into(), "import \"prog.vow\";\nproc main() -> i64 { 0 }\n".into()),
        ("/bad.vow".into(), "proc main() -> i64 { true }\n".into()),
        ("/bytes.vow".into(), vec![0xFF, 0xFE]),
        ("/c.vow".into(), "extern \"C\" proc t.pid() -> c.int = \"c\" \"getpid\";\nproc main() { print(t.pid()); }\n".into()),
        ("/to-file".into(), b"file:///etc/hostname".to_vec()),
        ("/to-prog".into(), b"/a/prog.vow".to_vec()),
        ("/to-away".into(), b"http://example.org/x.vow".to_vec()),
        ("/to-itself".into(), b"/to-itself".to_vec()),
        ("/a[1-2]/{x}.vow".into(), PROGRAM.into()),
        ("/up.vow".into(), "import \"../helper.vow\";\nproc main() -> i64 { helper() }\n".into()),
        ("/beside.vow".into(), "import \"helper.vow\";\nproc main() -> i64 { helper() }\n".into()),
        ("/package.vow".into(), "import \"pkg:lib/helper.vow\";\nproc main() -> i64 { helper() }\n".into()),
    ]);
    let run = |path: &str, args: &[&str]| vow(&[&["run", &format!("{base}{path}")], args].concat());
    let out = run("/a/prog.vow", &["--", "x", "y"]);
    // `main` gives the number of arguments, the program's own name among them or not.
    assert!(matches!(out.status, Some(2 | 3)), "{:?} {}{}", out.status, out.stdout, out.stderr);
    assert_eq!(out.stdout, "from afar\n");
    let told = format!("/a/prog.vow (SHA-256 {}) reaches: arguments output", digest(PROGRAM.as_bytes()));
    assert!(out.stderr.contains(&told), "{}", out.stderr);
    assert_eq!(run("/to-prog", &[]).stdout, "from afar\n");
    assert_eq!(run("/a[1-2]/{x}.vow", &[]).stdout, "from afar\n");
    // What is here is not for a program from there, wherever `vow` is started, and nothing is left behind.
    let dir = TempDir::new("far-files");
    let (temp, cache) = (dir.path("in/temp"), dir.path("in/cache"));
    std::fs::create_dir_all(&temp).expect("a directory");
    for file in ["helper.vow", "in/helper.vow", "in/temp/helper.vow"] {
        std::fs::write(dir.path(file), "fn helper() -> i64 { 42 }\n").expect("write");
    }
    std::fs::write(dir.path("in/vow.pkg"), "package in\nversion 0.1.0\nfs none\n").expect("write");
    let at_home = |path: &str| {
        let mut c = Command::new(vow_bin());
        c.args(["run", &format!("{base}{path}")]).current_dir(dir.path("in")).env(vow_cli::CACHE_DIR_VAR, &cache);
        c.envs(["TMPDIR", "TMP", "TEMP"].map(|v| (v, &temp)));
        run_cmd(&mut c, LIMIT)
    };
    for path in ["/up.vow", "/beside.vow", "/package.vow"] {
        let out = at_home(path);
        assert!(
            out.status == Some(125) && out.stderr.contains("E5102") && out.stdout.is_empty(),
            "{path}: {:?} {}",
            out.status,
            out.stderr
        );
    }
    assert_eq!(at_home("/a/prog.vow").stdout, "from afar\n");
    assert!(!cache.exists() && std::fs::read_dir(&temp).expect("it reads").count() == 1);
    // `wget` can be led from https to http. Windows has a `curl` of its own, which is found without `PATH`.
    #[cfg(unix)]
    {
        let tools = dir.path("tools");
        std::fs::create_dir(&tools).expect("a directory");
        write_executable(&tools.join("wget"), format!("#!/bin/sh\n: > '{}'\n", dir.path("called").display()).as_bytes());
        for args in [&["run", "https://example.org/x.vow"][..], &["update", "--check"]] {
            let out = run_cmd(Command::new(vow_bin()).args(args).env("PATH", &tools), LIMIT);
            assert!(out.status != Some(0) && out.stderr.contains("needs `curl`"), "{args:?}: {:?} {}", out.status, out.stderr);
        }
        assert!(!dir.path("called").exists());
    }
    let right = run(&format!("/a/prog.vow#sha256={}", digest(PROGRAM.as_bytes())), &[]);
    assert_eq!(right.stdout, "from afar\n", "{}", right.stderr);
    for (path, status, says) in [
        (format!("/a/prog.vow#sha256={}", "0".repeat(64)), 126, "has the SHA-256"),
        ("/none.vow".to_string(), 126, "cannot download"),
        ("/to-file".into(), 126, "cannot download"),
        ("/two.vow".into(), 125, "E5102"),
        ("/to-away".into(), 126, "leads to http://example.org/x.vow, which is not https://"),
        ("/to-itself".into(), 126, "leads on more than 5 times"),
        ("/endless".into(), 126, "more than 16777216 bytes"),
        ("/bad.vow".into(), 125, "E2002"),
        // Only a package may call C, and this is in none.
        ("/c.vow".into(), 125, "E4040"),
        ("/bytes.vow".into(), 126, "UTF-8"),
    ] {
        let out = run(&path, &[]);
        assert!(
            out.status == Some(status) && out.stderr.contains(says) && out.stdout.is_empty(),
            "{path}: {:?} {}",
            out.status,
            out.stderr
        );
    }
    let out = vow(&["check", &format!("{base}/a/prog.vow")]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let out = vow(&["build", &format!("{base}/a/prog.vow")]);
    assert!(out.status == Some(2) && out.stderr.contains("takes a file"), "{}", out.stderr);
    // A window can do more than the procs that a program calls, and what is said before it starts would not say so.
    for command in ["run", "check"] {
        let out = vow(&[command, "--window", &format!("{base}/a/prog.vow")]);
        assert!(out.status == Some(2) && out.stderr.contains("--window takes a file"), "{}", out.stderr);
    }
    let out = vow(&["run", "http://example.org/x.vow"]);
    assert!(out.status == Some(126) && out.stderr.contains("https://"), "{}", out.stderr);
}

/// An archive with a `vow` that says it has this version.
#[cfg(unix)]
fn archive(dir: &Path, version: &str) -> Vec<u8> {
    archive_of(dir, version, &format!("echo 'vow {version}'"))
}

/// The same for Windows, which starts no scripts.
#[cfg(windows)]
fn archive(dir: &Path, version: &str) -> Vec<u8> {
    let text = format!("proc main() {{ print_line(\"vow {version}\") }}\n");
    let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "p.vow", &text);
    let exe = vow_cli::build(&checked, vow_cli::Target::WindowsX86_64, &vow_backend::Options::default());
    packed(dir, version, &exe.unwrap_or_else(|d| panic!("{d:?}")))
}

/// An archive with a `vow` that does this.
#[cfg(unix)]
fn archive_of(dir: &Path, name: &str, does: &str) -> Vec<u8> {
    packed(dir, name, format!("#!/bin/sh\n{does}\n").as_bytes())
}

/// The name of the program in an archive, and where it is installed.
const VOW: &str = if cfg!(windows) { "vow.exe" } else { "vow" };

/// An archive with this `vow`.
fn packed(dir: &Path, name: &str, vow: &[u8]) -> Vec<u8> {
    let at = dir.join(format!("made-{name}"));
    std::fs::create_dir_all(&at).expect("a directory");
    std::fs::write(at.join(VOW), vow).expect("write");
    // As it may come: who may start it is for the update to say.
    let made = Command::new("tar").args(["-czf", "a.tar.gz", VOW]).current_dir(&at).status().expect("tar");
    assert!(made.success());
    std::fs::read(at.join("a.tar.gz")).expect("the archive")
}

/// The name of the archive for this system.
fn archive_name() -> String {
    match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", arch) => format!("vow-{arch}-unknown-linux-musl.tar.gz"),
        ("windows", arch) => format!("vow-{arch}-pc-windows-msvc.tar.gz"),
        (_, arch) => format!("vow-{arch}-apple-darwin.tar.gz"),
    }
}

/// A release of this archive, with `lines` lines about it in SHA256SUMS.
#[cfg(unix)]
fn release_of(bytes: Vec<u8>, lines: usize) -> String {
    let name = archive_name();
    let sum: String = vow_kernel::sha256(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    serve(vec![("/SHA256SUMS".into(), format!("{sum}  {name}\n").repeat(lines).into_bytes()), (format!("/{name}"), bytes)])
}

#[test]
fn an_update_replaces_the_executable() {
    let name = archive_name();
    let dir = TempDir::new("update");
    let digest = |b: &[u8]| vow_kernel::sha256(b).iter().map(|b| format!("{b:02x}")).collect::<String>();
    let own = env!("CARGO_PKG_VERSION");
    let release = |version: &str, wrong: bool| {
        let bytes = archive(dir.path("").as_path(), version);
        let sum = if wrong { "0".repeat(64) } else { digest(&bytes) };
        serve(vec![("/SHA256SUMS".into(), format!("{sum}  {name}\n").into_bytes()), (format!("/{name}"), bytes)])
    };
    let exe = dir.path("bin").join(VOW);
    std::fs::create_dir_all(exe.parent().expect("a directory")).expect("a directory");
    let update = |base: &str, args: &[&str]| {
        // A copy: the update replaces it.
        copy_executable(Path::new(&vow_bin()), &exe);
        let out = run_cmd(Command::new(&exe).arg("update").args(args).env("VOW_BASE_URL", base), LIMIT);
        let now = run_cmd(Command::new(&exe).arg("--version"), LIMIT).stdout;
        let left = std::fs::read_dir(exe.parent().expect("a directory")).expect("it reads");
        let left: Vec<String> = left.map(|e| e.expect("an entry").file_name().to_string_lossy().into_owned()).collect();
        // Windows does not remove a program that runs: the next update does.
        let old = usize::from(cfg!(windows) && now != format!("vow {own}\n"));
        assert_eq!(left.len(), 1 + old, "something is left beside it: {left:?}");
        assert_eq!(left.iter().filter(|n| n.starts_with(".vow.") && n.ends_with(".old")).count(), old, "{left:?}");
        (out, now)
    };
    let same = format!("vow {own}\n");

    let newer = release("99.0.0", false);
    let (out, now) = update(&newer, &["--check"]);
    assert!(out.status == Some(1) && out.stdout.contains("vow 99.0.0 is there") && now == same, "{}{}", out.stdout, out.stderr);
    let (out, now) = update(&newer, &[]);
    assert!(out.status == Some(0) && now == "vow 99.0.0\n", "{}{}", out.stdout, out.stderr);
    for (version, says) in [(own, "is the newest release"), ("0.0.1", "the newest release is 0.0.1")] {
        let (out, now) = update(&release(version, false), &[]);
        assert!(out.status == Some(0) && out.stdout.contains(says) && now == same, "{}{}", out.stdout, out.stderr);
    }
    // Nothing is changed by what is broken.
    let broken = serve(vec![
        ("/SHA256SUMS".into(), format!("{}  {name}\n", digest(b"no archive")).into_bytes()),
        (format!("/{name}"), b"no archive".to_vec()),
    ]);
    let without = serve(vec![("/SHA256SUMS".into(), b"\n".to_vec())]);
    for (base, says) in [
        (release("99.0.1", true), "the checksum of"),
        (release("no-version", false), "does not run on this system"),
        (broken, "does not hold the file"),
        (without, "has no vow-"),
        (serve(Vec::new()), "cannot download"),
    ] {
        let (out, now) = update(&base, &[]);
        assert!(out.status == Some(2) && out.stderr.contains(says) && now == same, "{says}: {}{}", out.stdout, out.stderr);
    }
    // What cargo made is not touched. Never tried on the one of these tests, which a mistake would replace for all of them.
    for (at, beside, says) in [
        ("new/debug", &["new/debug/.cargo-lock"][..], "built by cargo"),
        ("old/debug", &["old/debug/deps/x", "old/debug/.fingerprint/x"], "built by cargo"),
        ("home/bin", &["home/.crates.toml"], "installed by cargo"),
    ] {
        let exe = dir.path(at).join(VOW);
        for file in beside.iter().map(|f| dir.path(f)).chain([exe.clone()]) {
            std::fs::create_dir_all(file.parent().expect("a directory")).expect("a directory");
            std::fs::write(file, "").expect("it writes");
        }
        copy_executable(Path::new(&vow_bin()), &exe);
        let out = run_cmd(Command::new(&exe).arg("update").env("VOW_BASE_URL", &newer), LIMIT);
        assert!(out.status == Some(2) && out.stderr.contains(says), "{at}: {}{}", out.stdout, out.stderr);
        assert_eq!(run_cmd(Command::new(&exe).arg("--version"), LIMIT).stdout, same, "{at}");
    }
    // And the layout that this cargo has is one of them.
    let real = vow_bin();
    let beside = Path::new(&real).parent().expect("a directory");
    assert!(beside.join(".cargo-lock").is_file(), "{}", beside.display());
}

/// The mode of the executable, what killed updates left, a sum that is there twice, and a `vow` that something else installed.
#[cfg(unix)]
#[test]
fn an_update_leaves_things_in_order() {
    use std::os::unix::fs::PermissionsExt;
    let dir = TempDir::new("update-order");
    let (bin, temp) = (dir.path("bin"), dir.path("temp"));
    for d in [&bin, &temp] {
        std::fs::create_dir(d).expect("a directory");
    }
    let newer = release_of(archive(&dir.0, "99.0.0"), 1);
    let update = |exe: &Path, base: &str, args: &[&str], path: &str| {
        let mut c = Command::new(exe);
        c.arg("update").args(args).env("VOW_BASE_URL", base).env("TMPDIR", &temp);
        if !path.is_empty() {
            c.env("PATH", format!("{path}:{}", std::env::var("PATH").unwrap_or_default()));
        }
        run_cmd(&mut c, LIMIT)
    };
    let own = |exe: &Path| run_cmd(Command::new(exe).arg("--version"), LIMIT).stdout == format!("vow {}\n", env!("CARGO_PKG_VERSION"));

    // Of processes that are gone, and of one that is there: this one. Names that are somebody else's stay.
    let (gone, here, random) = (999_999_999, std::process::id(), "0123456789abcdef".repeat(2));
    let stays = [format!("vow-{here}-{random}"), format!("vow-{gone}-notes"), format!("vow-{random}"), format!("my-vow-{gone}-{random}")];
    for name in stays.iter().chain([&format!("vow-{gone}-{random}")]) {
        std::fs::create_dir(temp.join(name)).expect("a directory");
        std::fs::write(temp.join(name).join("vow"), "").expect("write");
    }
    let beside = [format!(".vow.{here}.new"), ".vow.x.new".into(), format!(".vow.{gone}.new.txt")];
    for name in beside.iter().chain([&format!(".vow.{gone}.new")]) {
        std::fs::write(bin.join(name), "").expect("write");
    }
    let names = |d: &Path| {
        let all = std::fs::read_dir(d).expect("it reads").map(|e| e.expect("an entry").file_name().to_string_lossy().into_owned());
        all.collect::<std::collections::BTreeSet<String>>()
    };
    let exe = bin.join("vow");
    copy_executable(Path::new(&vow_bin()), &exe);
    std::fs::set_permissions(&exe, std::fs::Permissions::from_mode(0o750)).expect("chmod");
    let out = update(&exe, &newer, &[], "");
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    assert_eq!(run_cmd(Command::new(&exe).arg("--version"), LIMIT).stdout, "vow 99.0.0\n");
    assert_eq!(exe.metadata().expect("it is there").permissions().mode() & 0o7777, 0o750);
    assert_eq!(names(&temp), stays.into_iter().collect());
    assert_eq!(names(&bin), beside.into_iter().chain(["vow".to_string()]).collect());

    copy_executable(Path::new(&vow_bin()), &exe);
    // Often nothing may start in there.
    let shm = Path::new("/dev/shm");
    if shm.is_dir() {
        let out = run_cmd(Command::new(&exe).args(["update", "--check"]).env("VOW_BASE_URL", &newer).env("TMPDIR", shm), LIMIT);
        assert!(out.status == Some(1) && out.stdout.contains("vow 99.0.0 is there") && own(&exe), "{}{}", out.stdout, out.stderr);
    }
    let out = update(&exe, &release_of(archive(&dir.0, "99.0.0"), 2), &[], "");
    assert!(out.status == Some(2) && out.stderr.contains(" more than once") && own(&exe), "{}{}", out.stdout, out.stderr);

    // A package manager replaces what it installed. Whether there is a newer one can still be asked.
    let cellar = dir.path("Cellar/vow-lang/0.1.0/bin/vow");
    std::fs::create_dir_all(cellar.parent().expect("a directory")).expect("a directory");
    copy_executable(Path::new(&vow_bin()), &cellar);
    let link = dir.path("vow-link");
    std::os::unix::fs::symlink(&cellar, &link).expect("a link");
    let tools = dir.path("tools");
    std::fs::create_dir(&tools).expect("a directory");
    // `vow` asks for the file itself. The directory for temporary files may be a link, as on macOS.
    let real = exe.canonicalize().expect("it is there");
    write_executable(&tools.join("dpkg-query"), format!("#!/bin/sh\n[ \"$1 $2\" = '-S {}' ]\n", real.display()).as_bytes());
    for (exe, path, says) in
        [(&link, "", "`brew upgrade vow-lang`"), (&exe, tools.to_str().expect("text"), "a package of the system (`dpkg`)")]
    {
        let out = update(exe, &newer, &[], path);
        assert!(out.status == Some(2) && out.stderr.contains(says) && own(exe), "{says}: {}{}", out.stdout, out.stderr);
        let out = update(exe, &newer, &["--check"], path);
        assert!(
            out.status == Some(1) && out.stdout.contains("vow 99.0.0 is there") && out.stdout.contains(says),
            "{}{}",
            out.stdout,
            out.stderr
        );
    }
    // Without an answer somebody may have the file. After a no it is replaced.
    for (text, answers) in [("#!/bin/sh\nkill -9 $$\n", false), ("#!/no/such/interpreter\n", false), ("#!/bin/sh\nexit 1\n", true)] {
        write_executable(&tools.join("dpkg-query"), text.as_bytes());
        let out = update(&exe, &newer, &[], tools.to_str().expect("text"));
        let refused = out.status == Some(2) && out.stderr.contains("dpkg-query did not answer (") && own(&exe);
        assert!(if answers { out.status == Some(0) && !own(&exe) } else { refused }, "{text}: {}{}", out.stdout, out.stderr);
    }
}

/// A new `vow` that does not end is given up, also when it leaves somebody behind who holds its output.
#[cfg(unix)]
#[test]
fn an_update_does_not_wait_for_ever() {
    let dir = TempDir::new("update-hangs");
    let exe = dir.path("bin/vow");
    std::fs::create_dir(dir.path("bin")).expect("a directory");
    copy_executable(Path::new(&vow_bin()), &exe);
    let base = release_of(archive_of(&dir.0, "hangs", "sleep 40 & sleep 40"), 1);
    let start = std::time::Instant::now();
    let out = run_cmd(Command::new(&exe).arg("update").env("VOW_BASE_URL", base), LIMIT);
    assert!(out.status == Some(2) && out.stderr.contains("does not run on this system"), "{}{}", out.stdout, out.stderr);
    assert!(start.elapsed() < Duration::from_secs(35), "{:?}", start.elapsed());
    assert_eq!(std::fs::read_dir(dir.path("bin")).expect("it reads").count(), 1);
}

/// `install.sh` where there is no `curl`: a `wget` that is led to http does not follow, and one that is led to https does.
#[cfg(unix)]
#[test]
fn the_script_follows_only_https() {
    let dir = TempDir::new("install");
    let tools = dir.path("tools");
    std::fs::create_dir(&tools).expect("a directory");
    for tool in [
        "sh",
        "uname",
        "tar",
        "gzip",
        "mktemp",
        "awk",
        "cut",
        "sha256sum",
        "shasum",
        "perl",
        "cp",
        "chmod",
        "mv",
        "rm",
        "mkdir",
        "sed",
        "tr",
        "tail",
        "cat",
    ] {
        let found = std::env::split_paths(&std::env::var_os("PATH").expect("PATH")).map(|p| p.join(tool)).find(|p| p.is_file());
        if let Some(found) = found {
            std::os::unix::fs::symlink(found, tools.join(tool)).expect("a link");
        }
    }
    let bytes = archive(&dir.0, "99.0.0");
    let sum: String = vow_kernel::sha256(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    let served = dir.path("served");
    std::fs::create_dir(&served).expect("a directory");
    std::fs::write(served.join(archive_name()), bytes).expect("write");
    std::fs::write(served.join("SHA256SUMS"), format!("{sum}  {}\n", archive_name())).expect("write");
    // It says what the real one does with `-S`, and follows by itself when nobody forbids it.
    let install = |to: &str| {
        let wget = format!(
            r#"#!/bin/sh
while [ $# -gt 0 ]; do
  case $1 in -O) out=$2; shift ;; --max-redirect=0) stay=1 ;; -*) ;; *) url=$1 ;; esac
  shift
done
echo "$url" >> '{asked}'
case $url in
  https://github.com/*)
    printf '  HTTP/1.1 302 Found\r\n  Location: {to}%s\r\n0 redirections exceeded.\n' "${{url##*/}}" >&2
    [ -n "$stay" ] && exit 8 ;;
esac
cat '{served}'/"${{url##*/}}" > "$out"
"#,
            asked = dir.path("asked").display(),
            served = served.display()
        );
        let _ = std::fs::remove_file(dir.path("asked"));
        write_executable(&tools.join("wget"), wget.as_bytes());
        let mut c = Command::new("sh");
        c.arg(root().join("install.sh")).env("PATH", &tools).env("VOW_INSTALL_DIR", dir.path("installed")).env_remove("VOW_BASE_URL");
        let out = run_cmd(c.env_remove("VOW_VERSION"), LIMIT);
        (out, std::fs::read_to_string(dir.path("asked")).unwrap_or_default())
    };
    let (out, asked) = install("http://mirror.example/");
    assert!(out.status == Some(1) && out.stderr.contains("cannot download"), "{}{}", out.stdout, out.stderr);
    assert!(asked.lines().count() == 1 && !dir.path("installed/vow").exists(), "{asked}");
    let (out, asked) = install("https://mirror.example/");
    assert!(out.status == Some(0) && dir.path("installed/vow").is_file(), "{}{}\n{asked}", out.stdout, out.stderr);
    assert!(asked.contains("https://mirror.example/SHA256SUMS"), "{asked}");
}

/// What bash offers for a line, sorted: files come in the order of the directory, and bash sorts what it shows.
#[cfg(unix)]
fn offered(script: &Path, words: &[&str]) -> Vec<String> {
    let words: Vec<String> = words.iter().map(|w| format!("'{w}'")).collect();
    let line = format!(
        "source '{}'; COMP_WORDS=({}); COMP_CWORD={}; _vow; printf '%s\\n' \"${{COMPREPLY[@]}}\"",
        script.display(),
        words.join(" "),
        words.len() - 1
    );
    let out = run_cmd(Command::new("bash").args(["--norc", "-c", &line]).current_dir(script.parent().expect("a directory")), LIMIT);
    assert_eq!(out.stderr, "");
    let mut all: Vec<String> = out.stdout.lines().filter(|l| !l.is_empty()).map(String::from).collect();
    all.sort();
    all
}

#[cfg(unix)]
#[test]
fn shells_complete_commands_options_and_files() {
    let dir = TempDir::new("completions");
    let script = dir.path("vow.bash");
    for shell in ["bash", "zsh", "fish"] {
        let out = vow(&["completions", shell]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        for command in ["check", "test", "update", "completions"] {
            assert!(out.stdout.contains(command), "{shell}: {command}");
        }
        let file = dir.path(&format!("vow.{shell}"));
        std::fs::write(&file, &out.stdout).expect("write");
        // Whoever has the shell can read it.
        let flag = if shell == "fish" { "--no-execute" } else { "-n" };
        if let Ok(read) = Command::new(shell).arg(flag).arg(&file).output() {
            assert!(read.status.success(), "{shell}: {}", String::from_utf8_lossy(&read.stderr));
        }
    }
    assert_eq!(vow(&["completions", "tcsh"]).status, Some(2));
    assert_eq!(vow(&["completions"]).status, Some(2));

    for name in ["a b.vow", "main.vow", "main.txt"] {
        std::fs::write(dir.path(name), "").expect("write");
    }
    std::fs::create_dir(dir.path("more")).expect("a directory");
    assert_eq!(offered(&script, &["vow", "pro"]), ["profile"]);
    assert_eq!(offered(&script, &["vow", "test", "--fi"]), ["--filter"]);
    assert_eq!(offered(&script, &["vow", "check", "--ta"]), [""; 0]);
    assert_eq!(offered(&script, &["vow", "build", "--target", "li"]), ["linux-arm64", "linux-x86_64"]);
    assert_eq!(offered(&script, &["vow", "build", "--target", "mac"]), ["macos-arm64", "macos-x86_64"]);
    assert_eq!(offered(&script, &["vow", "build", "--emit", ""]), ["lib", "obj", "shared"]);
    assert_eq!(offered(&script, &["vow", "check", "m"]), ["main.vow", "more"]);
    assert_eq!(offered(&script, &["vow", "check", "a"]), ["a b.vow"]);
    assert_eq!(offered(&script, &["vow", "run", "main.vow", "--", "main."]), ["main.txt", "main.vow"]);
    assert_eq!(offered(&script, &["vow", "help", "upd"]), ["update"]);
}
