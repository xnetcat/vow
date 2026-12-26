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

/// The status is that of `ps` 4.0.4 for the same options: 1 for a list with something empty in it, and for forms that exclude each other.
#[test]
fn vps_ends_as_ps_does() {
    let (top, files) = place("vps_status");
    let exe = top.path("vps");
    build("vps", &exe, &[]);
    let dir = files.join("p/1");
    std::fs::create_dir_all(&dir).expect("a directory");
    std::fs::write(dir.join("stat"), "1 (a\nb) S 0 1 1 0 -1").expect("a file");
    let good = "-o pid,|-o pid -f|-f -o pid|-f -O pid|-O pid -f|-o pid -o comm|-O pid -o ppid|O pid o ppid|--sort pid,|k pid,|-ly|-y -l|u -y|-F -l|-j u|l -j|-H --forest|-o addr_1,addr|-w -w";
    let bad = "-o|-o ,|-o ,pid|-o pid,,comm|-o pid:0|--sort pid --sort comm|k pid k comm|--sort=|--sort ,pid|--sort pid,,comm|-y|-y -f|-F -y|--forest=1|--no-headers=1|\
        -o pid O pid|-o pid -O pid|-O pid -O pid|-O pid -y|-O pid -j|-O pid u|-F -O pid|-f o pid|O pid -f|-o pid -l|-o pid -F|-o pid -j|-o pid -y|-o pid u|u -f|u l|-p 1,|-p ,1|-p 1,,1|\
        -p 1 -u root,|-";
    for (list, status) in [(good, 0), (bad, 1)] {
        for options in list.split('|') {
            let args: Vec<&str> = ["--proc", "p", "-p", "1"].into_iter().chain(options.split(' ')).collect();
            let (out, err, got) = say(&mut Command::new(&exe), &args, b"", &files);
            assert_eq!((got, out.is_empty(), err.is_empty()), (Some(status), status == 1, status == 0), "{options}\n{out}{err}");
        }
    }
    let empty = [
        vec!["-o", ""],
        vec!["--sort", ""],
        vec!["-p", ""],
        vec![""],
        vec!["-p", "1 "],
        vec!["-p", " 1"],
        vec!["-o", "pid  comm"],
        vec!["1", "-f"],
        vec!["1,1"],
    ];
    for args in empty {
        let (out, _, got) = say(&mut Command::new(&exe), &[&["--proc", "p"], args.as_slice()].concat(), b"", &files);
        assert_eq!((out.as_str(), got), ("", Some(1)), "{args:?}");
    }
    // Without a terminal, an option without a `-` asks for the processes of nobody.
    for args in [&["u"][..], &["r"], &["k", "pid"], &["f", "--forest"], &["-f", "-o", "pid"]] {
        let (out, _, got) = say(&mut Command::new(&exe), &[&["--proc", "p"], args].concat(), b"", &files);
        assert_eq!((out.lines().count(), got), (1, Some(1)), "{args:?}\n{out}");
    }
    // The titles, and a line feed: `?` in the name, a blank in the arguments.
    let (out, _, _) = say(&mut Command::new(&exe), &["--proc", "p", "-p", "1", "-o", "lwp,tid,spid,tgid,pgrp,stat:1,comm"], b"", &files);
    assert_eq!(out, "  LWP   TID  SPID  TGID  PGRP STAT COMMAND\n    1     1     1     1     1 Ss a?b\n");
}

/// A directory that is no `/proc`: names that are the same number, files that never end or never begin, and large ones.
#[test]
#[cfg(target_os = "linux")]
fn vps_reads_a_hostile_directory() {
    let (top, files) = place("vps_hostile");
    let exe = top.path("vps");
    build("vps", &exe, &[]);
    for pid in ["5", "05", "+5", "7", "8", "9"] {
        let dir = files.join("p").join(pid);
        std::fs::create_dir_all(&dir).expect("a directory");
        std::fs::write(dir.join("stat"), format!("{pid} (x) S 1 5 5 0 -1")).expect("a file");
    }
    let link = |to: &str, name: &str| std::os::unix::fs::symlink(to, files.join("p").join(name)).expect("a link");
    link("/dev/zero", "5/cmdline");
    link("/dev/zero", "7/status");
    link("/dev/zero", "uptime");
    let made = Command::new("mkfifo").arg(files.join("p/8/cmdline")).arg(files.join("p/meminfo")).status().expect("mkfifo");
    assert!(made.success());
    std::fs::write(files.join("p/9/cmdline"), "a".repeat(20 << 20)).expect("a file");
    for more in [&["-H"][..], &["f"], &["--sort", "pid"]] {
        let args = [&["10", exe.to_str().expect("a path"), "--proc", "p", "-e", "-o", "pid,user,args"], more].concat();
        let (out, err, status) = say(&mut Command::new("timeout"), &args, b"", &files);
        let mut pids: Vec<&str> = out.lines().skip(1).filter_map(|l| l.split_whitespace().next()).collect();
        pids.sort_unstable();
        assert_eq!((pids, err.as_str(), status), (vec!["5", "7", "8", "9"], "", Some(0)), "{more:?}");
        assert!(out.len() < 5 << 20, "{}", out.len());
    }
}
