//! `std/task.vow` with the outside world, as executables: everything that waits for a socket ends with a token, SIGINT and
//! SIGTERM stop one, and `http.serve_until` ends in the way it says. The order of threads is explored in
//! `crates/lower/tests/task.rs`, and with real threads but without sockets in `parallel.rs`.
// What sends signals is not there on Windows.
#![cfg_attr(windows, allow(dead_code, unused_imports))]

mod outside;

use outside::*;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::process::{Child, ChildStdout, Command, Stdio};
use std::time::{Duration, Instant};

const TARGETS: [Target; 3] = [Target::Native, Target::Plain, Target::Loaded];

fn tasks() -> &'static Program {
    program("crates/cli/tests/outside/tasks.vow")
}

/// Every operation with a token that another thread stops, with a deadline, and one whose deadline is its own; and what is sent while tokens
/// are there arrives whole.
#[test]
fn everything_that_waits_for_a_socket() {
    let want = "accept 125 125 125\nread 125 125 125\nwrite 125 125 125\n0\ndatagram 125 125 125\nlookup 125 125 125\n\
        request 125 125 125\nhandshake 125 125 125\n111\n";
    for target in TARGETS {
        let ran = run(tasks().command(target).arg("sockets"), b"");
        assert_eq!((ran.text(), ran.status), (want, Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// On macOS nothing wakes who waits for a listener when it ends, and a listener with a limit of time does not wait by itself.
#[test]
fn the_end_of_listening() {
    for target in TARGETS {
        let ran = run(tasks().command(target).arg("ends"), b"");
        assert_eq!(
            (ran.text(), ran.status),
            ("11\n375020\n66\n22\nin time\n", Some(0)),
            "{target:?}: {}",
            String::from_utf8_lossy(&ran.stderr)
        );
    }
}

/// Linux leaves a connection for which a listener has no room without an answer; others refuse it. The listener is a native program:
/// Node takes connections by itself, as many as come.
#[test]
#[cfg(target_os = "linux")]
fn connecting() {
    let mut full = Running::start(Target::Native, &["full"]);
    assert_eq!(full.line(), "11");
    let port = full.line();
    for target in TARGETS {
        let ran = run(tasks().command(target).args(["connect", port.trim_start_matches("port ")]), b"");
        assert_eq!((ran.text(), ran.status), ("connect 125 125 125\n", Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// Node takes every connection at once. Those that nobody accepts do not become more and more: beyond 1024 they are reset.
#[test]
fn connections_that_nobody_takes() {
    for case in ["flood", "flood-late"] {
        assert_eq!(apps(case).end(), (Some(0), None, "1024\n0\n0 bounded\n".into()), "{case}");
    }
}

/// Datagrams that nobody receives do not become more and more either, also when there is nothing in them. 2048 empty ones wait. A few more than
/// that are received, because some are still in the buffer of the system when the program begins, and those come into the places that become free.
#[test]
fn datagrams_that_nobody_takes() {
    let ran = run(tasks().command(Target::Loaded).arg("empty"), b"");
    let n: i64 = ran.text().trim().parse().expect("a number");
    assert!((1000..3500).contains(&n) && ran.status == Some(0), "{n}");
}

/// `apps.mjs` with the program and this case: several programs in one process of Node, and what is left after one has ended.
fn apps(case: &str) -> Running {
    let program = tasks().command(Target::Loaded);
    let mut c = Command::new(program.get_program());
    let script = root().join("crates/cli/tests/outside/apps.mjs");
    let args: Vec<_> =
        program.get_args().map(|a| if a.to_string_lossy().ends_with("program.mjs") { script.as_os_str() } else { a }).collect();
    Running::of(c.args(args).arg(case))
}

/// A socket that is being opened when the program ends is closed as soon as it is there: nothing keeps the process or the port.
#[test]
fn nothing_is_open_after_the_end() {
    for case in ["server", "datagrams"] {
        let mut p = apps(case);
        assert_eq!(p.line(), "stopped", "{case}");
        assert_eq!(p.end(), (Some(0), None, "free\n".into()), "{case}");
    }
}

/// Every program of a process hears a signal, and when the last one that asked for signals is done with them, the next one ends the process. So does
/// one that comes after the first and before that.
#[test]
#[cfg(unix)]
fn signals_of_several_programs() {
    let mut p = apps("signals");
    assert_eq!((p.line(), p.line()), ("ready".into(), "ready".into()));
    p.signal("INT");
    assert_eq!(p.lines_in_any_order(3), ["no listener", "stopped", "stopped"]);
    p.signal("INT");
    assert_eq!(p.end(), (None, Some(2), String::new()));
    // One program ends without having heard any signal. The other goes on to hear them.
    let mut p = apps("one-ends");
    assert_eq!(p.line(), "one is left");
    p.signal("TERM");
    assert_eq!(p.lines_in_any_order(2), ["no listener", "stopped"]);
    p.signal("TERM");
    assert_eq!(p.end(), (None, Some(15), String::new()));
    let mut p = apps("two-at-once");
    assert_eq!(p.line(), "ready");
    p.signal("INT");
    let (status, signal, rest) = p.end();
    assert_eq!((status, signal), (None, Some(2)), "{rest}");
}

struct Running {
    child: Child,
    out: BufReader<ChildStdout>,
}

impl Running {
    fn start(target: Target, args: &[&str]) -> Running {
        Running::of(tasks().command(target).args(args))
    }

    fn of(command: &mut Command) -> Running {
        let mut child = command.stdout(Stdio::piped()).spawn().expect("start");
        let out = BufReader::new(child.stdout.take().expect("piped"));
        Running { child, out }
    }

    fn line(&mut self) -> String {
        let mut line = String::new();
        self.out.read_line(&mut line).expect("a line");
        line.trim_end().to_string()
    }

    /// The next `n` lines, sorted: several threads print them, so any of them can be the first.
    fn lines_in_any_order(&mut self, n: usize) -> Vec<String> {
        let mut lines: Vec<String> = (0..n).map(|_| self.line()).collect();
        lines.sort();
        lines
    }

    fn signal(&self, name: &str) {
        let sent = Command::new("kill").arg(format!("-{name}")).arg(self.child.id().to_string()).status().expect("kill");
        assert!(sent.success());
    }

    /// The status, the signal that ended it, and the rest of what it printed.
    fn end(mut self) -> (Option<i32>, Option<i32>, String) {
        wait(&mut self.child, Duration::from_secs(60));
        let status = self.child.wait().expect("wait");
        let mut rest = String::new();
        self.out.read_to_string(&mut rest).expect("the rest");
        #[cfg(unix)]
        let signal = std::os::unix::process::ExitStatusExt::signal(&status);
        #[cfg(windows)]
        let signal = None;
        (status.code(), signal, rest)
    }
}

/// A test that fails leaves no server behind.
impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The first signal stops the token, and the second ends the program as if nothing had been asked for.
#[cfg(unix)]
#[test]
fn the_second_signal_ends_the_program() {
    for target in TARGETS {
        for (first, second, number) in [("INT", "INT", 2), ("TERM", "INT", 2), ("INT", "TERM", 15)] {
            let mut p = Running::start(target, &["signal"]);
            assert_eq!(p.line(), "ready");
            p.signal(first);
            assert_eq!(p.line(), "stopped");
            // The thread that heard the first one lets the next through right after.
            std::thread::sleep(Duration::from_millis(100));
            p.signal(second);
            assert_eq!(p.end(), (None, Some(number), String::new()), "{target:?} {first} {second}");
        }
    }
}

/// A shell that starts a program with `&` has it ignore SIGINT. Who asks for signals hears it all the same, and it is ignored again afterwards.
#[cfg(unix)]
#[test]
fn a_signal_that_was_ignored() {
    // Node does not remember that a signal was ignored when it started.
    for target in [Target::Native, Target::Plain] {
        let there = tasks().command(target);
        let mut shell = Command::new("sh");
        shell.args(["-c", "trap '' INT; exec \"$0\" \"$@\""]).arg(there.get_program()).args(there.get_args()).arg("signal");
        let mut p = Running::of(&mut shell);
        assert_eq!(p.line(), "ready");
        p.signal("INT");
        assert_eq!(p.line(), "stopped", "{target:?}");
        std::thread::sleep(Duration::from_millis(100));
        p.signal("INT");
        std::thread::sleep(Duration::from_millis(100));
        p.signal("TERM");
        assert_eq!(p.end(), (None, Some(15), String::new()), "{target:?}");
    }
}

struct Server {
    running: Running,
    port: u16,
}

impl Server {
    fn start(target: Target, grace: &str, identity: &[&str]) -> Server {
        let mut running = Running::start(target, &[&["serve", grace], identity].concat());
        let port = running.line().strip_prefix("port ").expect("a port").parse().expect("a number");
        Server { running, port }
    }

    fn connect(&self) -> TcpStream {
        let c = TcpStream::connect(("127.0.0.1", self.port)).expect("connect");
        c.set_read_timeout(Some(Duration::from_secs(30))).expect("time limit");
        c
    }

    /// A connection on which this was asked and nothing read.
    fn ask(&self, path: &str) -> TcpStream {
        let mut c = self.connect();
        write!(c, "GET {path} HTTP/1.1\r\nhost: here\r\n\r\n").expect("send");
        c
    }
}

/// Everything until the end of the connection; one that is reset has ended.
fn all(mut c: TcpStream) -> String {
    let mut out = Vec::new();
    let _ = c.read_to_end(&mut out);
    String::from_utf8_lossy(&out).into_owned()
}

/// Whether nobody listens there any more, within a few seconds: the thread that ends that is not the one that closes the connections.
fn refused(port: u16) -> bool {
    let start = Instant::now();
    while TcpStream::connect(("127.0.0.1", port)).is_ok() {
        if start.elapsed() > Duration::from_secs(5) {
            return false;
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    true
}

/// An answer that has begun is finished and says that it is the last, an idle connection is closed, no other is accepted, and the server ends as
/// soon as that is done, long before the time for it is over.
#[cfg(unix)]
#[test]
fn a_server_ends_after_what_it_has_begun() {
    for target in TARGETS {
        let mut server = Server::start(target, "30000", &[]);
        let mut idle = server.ask("/");
        let mut first = [0; 128];
        assert!(idle.read(&mut first).expect("an answer") > 0);
        let silent = server.connect();
        let slow = server.ask("/slow");
        assert_eq!(server.running.line(), "begun", "{target:?}");
        let start = Instant::now();
        server.running.signal("TERM");
        assert_eq!(all(idle), "", "{target:?}");
        assert_eq!(all(silent), "", "{target:?}");
        let closed = start.elapsed();
        assert!(refused(server.port), "{target:?}");
        let answer = all(slow);
        assert!(
            answer.starts_with("HTTP/1.1 200 OK\r\n") && answer.contains("\r\nconnection: close\r\n") && answer.ends_with("\r\n\r\n2\n"),
            "{target:?}: {answer}"
        );
        let port = server.port;
        assert_eq!(server.running.end(), (Some(0), None, "ended\n2\n".into()), "{target:?}");
        assert!(
            closed < Duration::from_secs(5) && start.elapsed() < Duration::from_secs(20),
            "{target:?}: {closed:?}, {:?}",
            start.elapsed()
        );
        assert!(refused(port));
        server = Server::start(target, "0", &[]);
        server.running.signal("INT");
        assert_eq!(server.running.end(), (Some(0), None, "ended\n0\n".into()), "{target:?}: nobody was there");
    }
}

/// When the time is over reading and writing ends, and so does the token of an answer: half a request, one who does not take the
/// answer, and one that waits for ever.
#[cfg(unix)]
#[test]
fn a_server_does_not_wait_longer_than_it_says() {
    for target in TARGETS {
        let mut server = Server::start(target, "700", &[]);
        let mut half = server.connect();
        write!(half, "GET / HTTP/1.1\r\nho").expect("send");
        let mut large = server.ask("/large");
        let never = server.ask("/never");
        // Both are being answered. A thread may take its time to begin, above all as WebAssembly.
        assert_eq!(server.running.line(), "waiting");
        large.read_exact(&mut [0]).expect("an answer");
        std::thread::sleep(Duration::from_millis(100));
        let start = Instant::now();
        server.running.signal("INT");
        assert_eq!(server.running.end(), (Some(0), None, "ended\n1\n".into()), "{target:?}");
        let took = start.elapsed();
        assert!(took >= Duration::from_millis(650) && took < Duration::from_secs(15), "{target:?}: {took:?}");
        assert!(all(never).ends_with("\r\n\r\n1\n"), "{target:?}");
        assert!(all(large).len() < 64_000_000, "{target:?}");
        all(half);
    }
}

/// An answer can end the server, too: `http.Step.stop`.
#[test]
fn an_answer_ends_the_server() {
    for target in TARGETS {
        let mut server = Server::start(target, "30000", &[]);
        let idle = server.connect();
        let slow = server.ask("/slow");
        assert_eq!(server.running.line(), "begun", "{target:?}");
        assert!(all(server.ask("/stop")).ends_with("Good bye.\n"));
        assert_eq!(all(idle), "", "{target:?}");
        assert!(all(slow).ends_with("\r\n\r\n1\n"), "{target:?}");
        assert_eq!(server.running.end(), (Some(0), None, "ended\n1\n".into()), "{target:?}");
    }
}

/// The same with TLS, and with somebody who does not finish the handshake.
#[cfg(unix)]
#[test]
fn a_server_with_tls() {
    let dir = Dir::new("identity");
    let (cert, key) = (dir.path("cert.pem"), dir.path("key.pem"));
    let made = Command::new("openssl")
        .args(["req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-days", "2", "-subj", "/CN=localhost"])
        .args(["-addext", "subjectAltName=DNS:localhost", "-keyout"])
        .arg(&key)
        .arg("-out")
        .arg(&cert)
        .output();
    if !made.is_ok_and(|m| m.status.success()) || Command::new("curl").arg("--version").output().is_err() {
        println!("skipped: this needs openssl and curl");
        return;
    }
    let identity = [cert.to_str().expect("a path"), key.to_str().expect("a path")];
    for target in TARGETS {
        let mut server = Server::start(target, "30000", &identity);
        let ask = |path: &str| {
            let url = format!("https://localhost:{}{path}", server.port);
            Command::new("curl")
                .args(["-s", "-i", "--max-time", "30", "--cacert", identity[0], "--resolve"])
                .arg(format!("localhost:{}:127.0.0.1", server.port))
                .arg(url)
                .stdout(Stdio::piped())
                .spawn()
                .expect("curl")
        };
        let text = |c: Child| String::from_utf8(c.wait_with_output().expect("curl").stdout).expect("text");
        let one = text(ask("/"));
        assert!(one.ends_with("\r\n\r\n1\n") && !one.contains("connection: close"), "{target:?}: {one}");
        // Something else than TLS is answered with an alert at once, not when the time of it is over.
        let start = Instant::now();
        all(server.ask("/"));
        assert!(start.elapsed() < Duration::from_secs(5), "{target:?}");
        let silent = server.connect();
        let slow = ask("/slow");
        assert_eq!(server.running.line(), "begun", "{target:?}");
        let start = Instant::now();
        server.running.signal("TERM");
        let slow = text(slow);
        assert!(slow.ends_with("\r\n\r\n2\n") && slow.contains("\r\nconnection: close\r\n"), "{target:?}: {slow}");
        assert_eq!(server.running.end(), (Some(0), None, "ended\n2\n".into()), "{target:?}");
        // Nor is the one waited for who has not said anything yet.
        assert!(start.elapsed() < Duration::from_secs(15), "{target:?}: {:?}", start.elapsed());
        drop(silent);
    }
}

/// A site whose front page links to 12 others, each of which takes a moment, and to `/never` if asked for, which gets no answer. It counts how
/// many are asked for at a time.
fn site(never: bool) -> (u16, std::sync::Arc<std::sync::Mutex<(i64, i64)>>) {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let port = listener.local_addr().expect("address").port();
    let seen = std::sync::Arc::new(std::sync::Mutex::new((0, 0)));
    let count = seen.clone();
    std::thread::spawn(move || {
        for c in listener.incoming() {
            let (mut c, count) = (c.expect("accept"), count.clone());
            std::thread::spawn(move || {
                let mut head = Vec::new();
                let mut byte = [0];
                while !head.ends_with(b"\r\n\r\n") && c.read(&mut byte).is_ok_and(|n| n == 1) {
                    head.push(byte[0]);
                }
                let body = if head.starts_with(b"GET / ") {
                    let more = if never { "<a href='x' href=\"/never\">" } else { "" };
                    (0..12).map(|i| format!("<a href=\"/{i}\">")).collect::<String>() + more
                } else if head.starts_with(b"GET /never ") {
                    let _ = c.read(&mut byte); // until the other side ends it
                    return;
                } else {
                    let mut now = count.lock().unwrap();
                    *now = (now.0 + 1, now.1.max(now.0 + 1));
                    drop(now);
                    std::thread::sleep(Duration::from_millis(100));
                    count.lock().unwrap().0 -= 1;
                    "<a href=\"/\">".to_string()
                };
                let _ = write!(c, "HTTP/1.1 200 OK\r\nconnection: close\r\ncontent-length: {}\r\n\r\n{body}", body.len());
            });
        }
    });
    (port, seen)
}

/// `examples/crawl.vow`: all pages with no more at a time than it was told, and an end at the deadline and at Ctrl-C although a page never comes.
#[cfg(unix)]
#[test]
fn the_crawler() {
    let crawl = program("examples/crawl.vow");
    for target in TARGETS {
        let ran = run(&mut crawl.command(target), b"");
        let text = ran.text();
        let port: String = text.split("127.0.0.1:").nth(1).expect("an address").chars().take_while(char::is_ascii_digit).collect();
        let want =
            "404 http://here/about/map, on http://here/about/\n404 http://here/news/3, on http://here/news/2\n5 pages, broken links: 2\n";
        assert_eq!((text.replace(&format!("127.0.0.1:{port}"), "here").as_str(), ran.status), (want, Some(1)), "{target:?}");

        let (port, seen) = site(false);
        let ran = run(crawl.command(target).args([&format!("http://127.0.0.1:{port}/"), "3"]), b"");
        assert_eq!((ran.text(), ran.status), ("13 pages, broken links: 0\n", Some(0)), "{target:?}");
        assert_eq!(*seen.lock().unwrap(), (0, 3), "{target:?}: three at a time");

        let (port, seen) = site(true);
        let address = format!("http://127.0.0.1:{port}/");
        let start = Instant::now();
        let ran = run(crawl.command(target).args([&address, "13", "2"]), b"");
        let want = ("13 pages, broken links: 0, and not everything was read\n", Some(1));
        assert_eq!((ran.text(), ran.status), want, "{target:?}");
        assert!(
            start.elapsed() >= Duration::from_secs(2) && start.elapsed() < Duration::from_secs(20),
            "{target:?}: {:?}",
            start.elapsed()
        );

        *seen.lock().unwrap() = (0, 0);
        let mut child = crawl.command(target).args([&address, "13"]).stdout(Stdio::piped()).spawn().expect("start");
        // A thread may take its time to begin, above all as WebAssembly.
        let start = Instant::now();
        while seen.lock().unwrap().1 == 0 && start.elapsed() < Duration::from_secs(30) {
            std::thread::sleep(Duration::from_millis(5));
        }
        std::thread::sleep(Duration::from_secs(1));
        assert!(Command::new("kill").arg("-INT").arg(child.id().to_string()).status().expect("kill").success());
        wait(&mut child, Duration::from_secs(20));
        let out = child.wait_with_output().expect("wait");
        assert_eq!((String::from_utf8_lossy(&out.stdout).as_ref(), out.status.code()), want, "{target:?}: Ctrl-C");
    }
}

/// What this machine does not run is built at least: ARM64 for both systems and Windows, with sockets, signals and groups, and WebAssembly.
#[test]
fn the_other_targets() {
    let dir = Dir::new("task-targets");
    for file in ["crates/cli/tests/outside/tasks.vow", "examples/crawl.vow"] {
        for (target, magic) in
            [("linux-arm64", &b"\x7fELF"[..]), ("macos-arm64", b"\xcf\xfa\xed\xfe"), ("windows-x86_64", b"MZ"), ("wasm", b"\0asm")]
        {
            let out = dir.path(target);
            let mut build = Command::new(env!("CARGO_BIN_EXE_vow"));
            let built = run(build.arg("build").arg(root().join(file)).args(["--target", target, "-o"]).arg(&out), b"");
            assert_eq!(built.status, Some(0), "{file} for {target}: {}", String::from_utf8_lossy(&built.stderr));
            assert!(std::fs::read(&out).expect("the program").starts_with(magic), "{file} for {target}");
        }
    }
}
