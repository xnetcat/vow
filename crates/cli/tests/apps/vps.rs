use super::*;

#[test]
fn vps_prints_what_ps_would() {
    let (top, files) = place("vps");
    let exe = top.path("vps");
    build("vps", &exe, &[]);
    compare("vps", &files, false, 1, || Command::new(&exe));
}

/// Processes that sleep look the same to `ps` and to `vps`.
#[test]
#[cfg(target_os = "linux")]
fn vps_and_ps_see_the_same() {
    use std::os::unix::process::CommandExt;
    let version = Command::new("ps").arg("--version").output().map(|o| String::from_utf8_lossy(&o.stdout).into_owned());
    let (top, files) = place("vps_live");
    let exe = top.path("vps");
    build("vps", &exe, &[]);
    let mut children = Vec::new();
    for name in ["plain", "two  blanks ", "a\nline\tand \u{1b}[31m", "é日本", &"long".repeat(200)] {
        children.push(Command::new("sleep").arg0(name).arg("600").spawn().expect("sleep"));
    }
    // One that has ended, and that nobody has asked for yet.
    children.push(Command::new("true").spawn().expect("true"));
    std::thread::sleep(Duration::from_millis(500));
    let list = children.iter().map(|c| c.id().to_string()).collect::<Vec<_>>().join(",");
    let ask = |program: &Path, args: &[&str]| {
        let mut command = Command::new(program);
        command.env("LC_ALL", "C.UTF-8").env_remove("COLUMNS").env("TZ", "UTC0");
        say(&mut command, &[&["-p", list.as_str()], args].concat(), b"", &files)
    };
    let of_ps = version.is_ok_and(|v| v.contains("procps-ng 4."));
    let forms: [&[&str]; 14] = [
        &[],
        &["-f"],
        &["-l"],
        &["-ly"],
        &["-jf"],
        &["u"],
        &["l"],
        &["j"],
        &["-H"],
        &["--cols", "90", "-f"],
        &["-o", "args,pid,comm"],
        &["-o", "pid,user:3,group,uid,rgid,stat,wchan,ni,pri,cls"],
        &["-o", "pid,vsz,sz,start,stime,bsdstart,lstart,time,bsdtime"],
        &["-o", "ppid,pgid,sid,tpgid,tty,nlwp,args:9", "--sort", "-pid"],
    ];
    for form in forms {
        let (out, err, status) = ask(&exe, form);
        assert_eq!((out.lines().count(), err.as_str(), status), (children.len() + 1, "", Some(0)), "{form:?}\n{out}");
        assert!(!out.contains('\u{1b}'), "{form:?}\n{out}");
        if of_ps {
            assert_eq!(out, ask(Path::new("ps"), form).0, "{form:?}");
        }
    }
    for child in &mut children {
        let _ = child.kill();
        child.wait().expect("the end");
    }
}

/// A process can go away between the list and the look at it, and a name can be anything.
#[test]
#[cfg(target_os = "linux")]
fn vps_holds_out() {
    let (top, files) = place("vps_hard");
    let exe = top.path("vps");
    build("vps", &exe, &[]);
    let say = |args: &[&str]| say(&mut Command::new(&exe), args, b"", &files);
    let stop = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            while !stop.load(Ordering::Relaxed) {
                Command::new("true").status().expect("true");
            }
        });
        for _ in 0..20 {
            let (out, err, status) = say(&["-eo", "pid,ppid,stat,args"]);
            assert_eq!((err.as_str(), status), ("", Some(0)));
            assert!(out.lines().skip(1).all(|l| l.trim_start().starts_with(|c: char| c.is_ascii_digit())), "{out}");
        }
        stop.store(true, Ordering::Relaxed);
    });
    // Thousands of processes, each the child of the one before it, and the first that of the last.
    let count = 3000;
    for pid in 1..=count {
        let dir = files.join(format!("p/{pid}"));
        std::fs::create_dir_all(&dir).expect("a directory");
        let parent = if pid == 1 { count } else { pid - 1 };
        std::fs::write(dir.join("stat"), format!("{pid} (x) S {parent} 1 1 0 -1")).expect("a file");
    }
    let (out, _, status) = say(&["--proc", "p", "-e", "-H", "-o", "pid,comm"]);
    assert_eq!((out.lines().count(), status), (count + 1, Some(0)));
    let full = std::fs::OpenOptions::new().write(true).open("/dev/full").expect("a device");
    let out = Command::new(&exe).arg("-e").stdout(full).stderr(Stdio::piped()).output().expect("start");
    assert_eq!(String::from_utf8_lossy(&out.stderr), "vps: standard output: No space left on device\n");
}
