use super::*;

/// `vps` or `ps`, whatever the language and the width of the terminal are where the tests run.
fn vps(program: &Path) -> Command {
    let mut command = Command::new(program);
    command.env("LC_ALL", "C.UTF-8").env_remove("COLUMNS").env("TZ", "UTC0");
    command
}

#[test]
fn vps_prints_what_ps_would() {
    let (top, files) = place("vps");
    let exe = top.path("vps");
    build("vps", &exe, &[]);
    compare("vps", &files, true, 1, || vps(&exe));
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
    let ask = |program: &Path, args: &[&str]| say(&mut vps(program), &[&["-p", list.as_str()], args].concat(), b"", &files);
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
    let say = |args: &[&str]| say(&mut vps(&exe), args, b"", &files);
    /// Ends the thread also when an assertion fails: the scope waits for it.
    struct Stop<'a>(&'a std::sync::atomic::AtomicBool);
    impl Drop for Stop<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Relaxed);
        }
    }
    let stop = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            while !stop.load(Ordering::Relaxed) {
                Command::new("true").status().expect("true");
            }
        });
        let _stop = Stop(&stop);
        for _ in 0..20 {
            let (out, err, status) = say(&["-eo", "pid,ppid,stat,args"]);
            assert_eq!((err.as_str(), status), ("", Some(0)));
            assert!(out.lines().skip(1).all(|l| l.trim_start().starts_with(|c: char| c.is_ascii_digit())), "{out}");
        }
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
            let (out, err, got) = say(&mut vps(&exe), &args, b"", &files);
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
        let (out, _, got) = say(&mut vps(&exe), &[&["--proc", "p"], args.as_slice()].concat(), b"", &files);
        assert_eq!((out.as_str(), got), ("", Some(1)), "{args:?}");
    }
    // Without a terminal, an option without a `-` asks for the processes of nobody.
    for args in [&["u"][..], &["r"], &["k", "pid"], &["f", "--forest"], &["-f", "-o", "pid"]] {
        let (out, _, got) = say(&mut vps(&exe), &[&["--proc", "p"], args].concat(), b"", &files);
        assert_eq!((out.lines().count(), got), (1, Some(1)), "{args:?}\n{out}");
    }
    // The titles, and a line feed: `?` in the name, a blank in the arguments.
    let (out, _, _) = say(&mut vps(&exe), &["--proc", "p", "-p", "1", "-o", "lwp,tid,spid,tgid,pgrp,stat:1,comm"], b"", &files);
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

/// Which processes a list means, in a directory that was made up. The answers are those of `ps` 4.0.4 for the processes of a machine.
#[test]
fn vps_finds_the_processes_that_ps_does() {
    let (top, files) = place("vps_lists");
    let exe = top.path("vps");
    build("vps", &exe, &[]);
    // The number, its group, session and terminal, and the numbers of its user and group.
    for (pid, group, session, terminal, user, gid) in [
        (1, 1, 1, 0, 0, 0),
        (31, 31, 30, 1089, 4242, 4242), // ttyS1
        (40, 31, 30, 1025, 4242, 7),    // tty1
        (50, 50, 4242, 34816, 0, 30),   // pts/0
        (60, 60, 60, 0, 4242, 4242),
    ] {
        let dir = files.join(format!("p/{pid}"));
        std::fs::create_dir_all(&dir).expect("a directory");
        std::fs::write(dir.join("stat"), format!("{pid} (n{pid}) S 1 {group} {session} {terminal} -1")).expect("a file");
        let ids = format!("Uid:\t{user}\t{user}\t{user}\t{user}\nGid:\t{gid}\t{gid}\t{gid}\t{gid}\n");
        std::fs::write(dir.join("status"), ids).expect("a file");
    }
    std::fs::create_dir_all(files.join("p/self")).expect("a directory");
    std::fs::write(files.join("p/self/stat"), "40 (n40) S 1 31 30 1025 -1").expect("a file");
    std::fs::write(files.join("p/self/status"), "Uid:\t4242\t4242\t4242\t4242\n").expect("a file");
    let ask = |words: &str| {
        let args: Vec<&str> = ["--proc", "p"].into_iter().chain(words.split(' ')).collect();
        say(&mut vps(&exe), &args, b"", &files)
    };
    // The name of the group 0 of the computer that runs the test.
    let zero = if cfg!(target_os = "macos") { "-g wheel,4242" } else { "-g root,4242" };
    for (words, pids) in [
        ("-t S1", "31"),
        ("-t ttyS1", "31"),
        ("-t /dev/ttyS1", "31"),
        ("-t /dev/S1", ""),
        ("-t S", ""),
        ("-t tty", ""),
        ("-t 1", "40"),
        ("-t 1,S1,pts/0", "31 40 50"),
        ("-t -", "1 60"),
        // Sessions, if every word can be one; else groups.
        ("-g 30", "31 40"),
        ("-g 30,60", "31 40 60"),
        ("-g 0", "1"),
        ("-g 30,0", "1 50"),
        (zero, "1 31 60"),
        ("-g 4242", "50"),
        ("--group 4242", "31 60"),
        ("--group 30", "50"),
        ("-G 7", "40"),
        ("--sid 4242", "50"),
        // Behind the options `-31` is a group of processes.
        ("-o pid -31", "31 40"),
        ("-o pid 1 -31 40", "1 31 40"),
        ("-o pid -40", ""),
        // Whose a process is counts also if no column needs it.
        ("x -p 1", "1 31 40 60"),
        ("x -p 1 -o pid,uid", "1 31 40 60"),
        ("x", "31 40 60"),
        ("g -p 1", "1 31 40"),
        ("a -p 1", "1 31 40 50"),
        ("ax -p 1", "1 31 40 50 60"),
        // `-u` without a name is `u`.
        ("-p 1 -u", "1"),
        ("-u --pid 1", "1"),
        ("-u --pid=1", "1"),
        ("-u -p 1", "1"),
        ("-u root", "1 50"),
    ] {
        // `u` has columns of its own: the number is the second.
        let form = words.ends_with("-u") || words.starts_with("-u -");
        let own = if words.contains("-o") || form { words.to_string() } else { format!("-o pid {words}") };
        let (out, err, status) = ask(&own);
        let got: Vec<&str> = out.lines().skip(1).filter_map(|l| l.split_whitespace().nth(usize::from(form))).collect();
        assert_eq!((got.join(" "), err.as_str(), status), (pids.to_string(), "", Some(i32::from(pids.is_empty()))), "{words}\n{out}");
    }
    for (words, why) in [
        ("-g nosuch_", "there is no group 'nosuch_'"),
        ("-g 1,nosuch_", "there is no group 'nosuch_'"),
        ("-t /dev/", "'/dev/' is no terminal"),
        ("-p 0", "'0' is not a number of a process"),
        ("-0", "'0' is not a number of a process"),
        ("-5x", "'-5x' is not a number of a process"),
        ("-u -f", "there is no user '-f'"),
        ("-31 -e", "'-e' is not a number of a process"),
        ("--proc", "a directory has to follow '--proc'"),
        ("-e --proc=", "a directory has to follow '--proc'"),
        ("-p --help", "'--help' is not a number of a process"),
        ("--sort", "a value has to follow '--sort'"),
    ] {
        let (out, err, status) = ask(words);
        assert_eq!((out.as_str(), err.lines().next(), status), ("", Some(format!("vps: {why}").as_str()), Some(1)), "{words}");
    }
    // What stands behind an option that takes a value is one, whatever it looks like.
    for words in ["-C --help", "-C --version", "-C -V", "-C --proc=q", "-fC --help", "-C --proc", "--tty --help", "t --version"] {
        let (out, err, status) = ask(words);
        assert_eq!((out.lines().count(), err.as_str(), status), (1, "", Some(1)), "{words}\n{out}");
    }
    for (words, first) in [("-C sleep --help", "Usage"), ("-p 1 -u --help", "Usage"), ("-e --version", "vps 0"), ("-V", "vps 0")] {
        let (out, _, status) = ask(words);
        assert!(out.contains(first) && status == Some(0), "{words}\n{out}");
    }
    // The first column begins at the edge, and one or two columns at the end of a line are not used.
    std::fs::write(files.join("p/1/cmdline"), "abcdefghijklmnopqrstuvwxyz").expect("a file");
    for (width, columns, line) in [
        ("5", "args=", "abcde"),
        ("26", "args=", "abcdefghijklmnopqrstuvwxyz"),
        ("2", "args=", "abcd"),
        ("9", "pid=,args=", "    1 abc"),
        ("8", "pid=,args=", "    1 abcdefghij"),
    ] {
        let (out, _, _) = say(&mut vps(&exe), &["--proc", "p", "-p", "1", "--cols", width, "-o", columns], b"", &files);
        assert_eq!(out, format!("{line}\n"), "{width} {columns}");
    }
}

/// The same forms with the `ps` of the machine: which of our own processes and of `init` they show, and the status.
#[test]
#[cfg(target_os = "linux")]
fn vps_and_ps_find_the_same() {
    use std::os::unix::process::CommandExt;
    let version = vps(Path::new("ps")).arg("--version").output().map(|o| String::from_utf8_lossy(&o.stdout).into_owned());
    if !version.is_ok_and(|v| v.contains("procps-ng 4.")) {
        return;
    }
    let (top, files) = place("vps_same");
    let exe = top.path("vps");
    build("vps", &exe, &[]);
    // Two in a group of their own.
    let mut children = vec![Command::new("sleep").arg("600").process_group(0).spawn().expect("sleep")];
    let group = children[0].id();
    children.push(Command::new("sleep").arg("600").process_group(group as i32).spawn().expect("sleep"));
    std::thread::sleep(Duration::from_millis(200));
    let ours: Vec<String> = children.iter().map(|c| c.id().to_string()).chain(["1".into()]).collect();
    let id =
        |what: &str| String::from_utf8(Command::new("id").arg(what).output().expect("id").stdout).expect("a number").trim().to_string();
    let forms = format!(
        "-t S1|-t -|-t ?|-g 0|-g root,4242|-g 1|-g 1,0|-g nosuch_|--group 1|--group 0|--group {gid}|-G {gid}|-o pid -{group}|-o pid 1 -1|-0|0|-5x|-p 0|--ppid 0|\
         x -p 1|a -p 1|g -p 1|ax -p 1|x|ax|-C --help|-C --version|-C -V|-C --sort=pid|-C --proc=p|-fC --help|--sort --help|-p --help|--sort|-C sleep|-C|-u --pid 1|-u --pid=1|--pid 1 -u|-u -p 1|-u -C sleep|-u -f",
        gid = id("-g")
    );
    for form in forms.split('|') {
        let ask = |program: &Path| {
            let form =
                if form.contains("-o") || !form.contains(['x', 'a', 'g', 't']) { form.to_string() } else { format!("{form} -o pid") };
            let (out, _, status) = say(&mut vps(program), &form.split(' ').collect::<Vec<_>>(), b"", &files);
            // `-u` without a name has the number in the second column.
            let column = usize::from(form.starts_with("-u -") || form.ends_with("-u"));
            let mut pids: Vec<String> = out.lines().filter_map(|l| l.split_whitespace().nth(column)).map(String::from).collect();
            pids.retain(|pid| ours.contains(pid));
            (pids, status)
        };
        let (left, right) = (ask(&exe), ask(Path::new("ps")));
        // The status says whether there was any process, and others come and go.
        assert_eq!(left, right, "{form}");
    }
    for width in 1..30 {
        for columns in ["comm=", "pid=,comm=", "args=", "pid=,args=", "pid=,ppid=,args="] {
            let ask = |program: &Path| say(&mut vps(program), &["-p", &ours[0], "--cols", &width.to_string(), "-o", columns], b"", &files);
            assert_eq!(ask(&exe), ask(Path::new("ps")), "{width} {columns}");
        }
    }
    for child in &mut children {
        let _ = child.kill();
        child.wait().expect("the end");
    }
}

/// The name of a user is cut at a character: the proc alone, since the names are those of the machine.
#[test]
fn vps_cuts_a_name_at_a_character() {
    let (top, files) = place("vps_cut");
    let whole = std::fs::read_to_string(root().join("apps/vps/main.vow")).expect("the source");
    let from = whole.find("// `s` in at most `n` columns.").expect("the proc");
    let cut = &whole[from..from + whole[from..].find("\nproc vps.title").expect("the next one")];
    let calls: String = [("éééx", 3), ("日本語", 5), ("日本語", 4), ("abc", 2), ("abc", 1), ("日本", 1), ("abc", 3)]
        .iter()
        .map(|(name, n)| {
            format!("  let s = vps.cut(\"{name}\", {n}, true);\n  io.print_str(s);\n  io.print_str(\"\\n\");\n  Str.drop(s);\n")
        })
        .collect();
    let source = format!(
        "import \"std/io.vow\";\nimport \"std/text.vow\";\nimport \"std/unicode.vow\";\nfn vps.columns(ref s: Str) -> i64 {{ unicode.width(s) }}\n{cut}\nproc main() -> i64 {{\n{calls}  0\n}}\n"
    );
    let path = files.join("cut.vow");
    std::fs::write(&path, source).expect("a program");
    let exe = top.path("cut");
    let out = run_cmd(Command::new(vow_bin()).args(["build", s(&path), "-o", s(&exe)]), Duration::from_secs(300));
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let (out, _, _) = say(&mut Command::new(&exe), &[], b"", &files);
    assert_eq!(out, "éé+\n日本+\n日+\na+\n+\n+\nabc\n");
}

/// A pipe takes the place of a file at any moment, also between the look at it and its opening: `vps` does not wait for it.
#[test]
#[cfg(target_os = "linux")]
fn vps_does_not_wait_for_a_pipe() {
    let (top, files) = place("vps_pipe");
    let exe = top.path("vps");
    build("vps", &exe, &[]);
    let dir = files.join("p/5");
    std::fs::create_dir_all(&dir).expect("a directory");
    std::fs::write(dir.join("stat"), "5 (x) S 1 5 5 0 -1").expect("a file");
    let line = dir.join("cmdline");
    let pipe = files.join("pipe");
    assert!(Command::new("mkfifo").arg(&pipe).status().expect("mkfifo").success());
    let mut seen = [0, 0];
    for n in 0.. {
        assert!(n < 2000, "it does not end");
        let _ = std::fs::remove_file(&line);
        std::fs::write(&line, "whole").expect("a file");
        let said = top.path("said");
        let mut far = false;
        let mut command = vps(&exe);
        command.args(["--proc", "p", "-p", "5", "-o", "args="]).current_dir(&files).stdout(std::fs::File::create(&said).expect("a file"));
        let status = damage::traced(&mut command, |stop, _| {
            if stop == n {
                std::fs::remove_file(&line).expect("to remove it");
                std::fs::hard_link(&pipe, &line).expect("the pipe");
                far = true;
            }
            true
        });
        let out = std::fs::read_to_string(&said).expect("what it said");
        assert!(status == Some(0) && ["whole\n", "[x]\n"].contains(&out.as_str()), "stop {n}: {status:?} {out}");
        seen[usize::from(out == "whole\n")] += 1;
        if !far {
            break;
        }
    }
    assert!(seen[0] > 5 && seen[1] > 5, "{seen:?}");
}
