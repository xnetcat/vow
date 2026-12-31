//! `std/net.vow`: TCP and UDP between the program and itself and between it and Rust, and
//! names: `/etc/hosts`, and name servers that answer, stay silent, or lie.

mod outside;

use outside::*;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, TcpListener, UdpSocket};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::Duration;
use vow_backend::{Event, World};

fn net() -> &'static Program {
    program("crates/cli/tests/outside/net.vow")
}

fn targets() -> Vec<Target> {
    let mut all = vec![Target::Native, Target::Plain, Target::Loaded];
    all.extend(hosts_of_two());
    all
}

fn have_ipv6() -> bool {
    TcpListener::bind("[::1]:0").is_ok()
}

fn versions() -> &'static [&'static str] {
    if have_ipv6() {
        &["4", "6"]
    } else {
        &["4"]
    }
}

/// `recv_from`, again when a signal interrupts it, as `accept` and `read_exact` do by themselves.
fn datagram(u: &UdpSocket, to: &mut [u8]) -> std::io::Result<(usize, std::net::SocketAddr)> {
    loop {
        match u.recv_from(to) {
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            r => return r,
        }
    }
}

/// The address of no machine is this one for whoever connects, on every system.
#[test]
fn the_address_without_a_machine() {
    let dir = Dir::new("nowhere");
    let v4 = TcpListener::bind("127.0.0.1:0").expect("a listener");
    let port = v4.local_addr().expect("an address").port().to_string();
    let mut dials = vec![("0.0.0.0", port.clone(), format!("127.0.0.1:{port}\n"))];
    let v6 = TcpListener::bind("[::1]:0");
    if let Ok(v6) = &v6 {
        let port = v6.local_addr().expect("an address").port().to_string();
        dials.push(("::", port.clone(), format!("[::1]:{port}\n")));
    }
    for target in targets() {
        for (name, port, want) in &dials {
            let ran = net().run(target, &["dial", name, port], b"", &dir.0);
            assert_eq!((ran.status, ran.text()), (Some(0), &want[..]), "{target:?}: {name}");
        }
    }
}

#[test]
fn a_program_talks_to_itself() {
    let dir = Dir::new("talk");
    for target in targets() {
        for version in versions() {
            let ran = net().run(target, &["talk", version], b"", &dir.0);
            let want = "nobody: timed out\nagain: address in use\ntoo late: timed out\nthe addresses match\nwithout an end: timed out\nserver read: hello\n\
                        client read: good bye\nthen the pipe is broken\n";
            assert_eq!((ran.status, ran.text()), (Some(0), want), "{target:?}, IPv{version}");
            let ran = net().run(target, &["datagrams", version], b"", &dir.0);
            let want = "received one datagram\nreceived \nreceived one datagram\nsilence: timed out\nlong: too long\n";
            assert_eq!((ran.status, ran.text()), (Some(0), want), "{target:?}, IPv{version}");
        }
    }
}

/// `web/vow-net.js` in the other engines that are here.
#[test]
fn a_program_talks_to_itself_in_bun_and_deno() {
    let module = net().build(Target::Loaded);
    let script = root().join("crates/cli/tests/program.mjs");
    for (engine, args) in [("bun", &[][..]), ("deno", &["run", "--quiet", "--no-lock", "-A"])] {
        if !Command::new(engine).arg("--version").output().is_ok_and(|o| o.status.success()) {
            println!("skipped: {engine} is not installed");
            continue;
        }
        let ran = |what: &str| outside::run(Command::new(engine).args(args).arg(&script).arg(&module).args([what, "4"]), b"");
        let want = "nobody: timed out\nagain: address in use\ntoo late: timed out\nthe addresses match\nwithout an end: timed out\nserver read: hello\n\
                    client read: good bye\nthen the pipe is broken\n";
        let talk = ran("talk");
        assert_eq!((talk.status, talk.text()), (Some(0), want), "{engine}: {}", String::from_utf8_lossy(&talk.stderr));
        let want = "received one datagram\nreceived \nreceived one datagram\nsilence: timed out\nlong: too long\n";
        assert_eq!(ran("datagrams").text(), want, "{engine}");
    }
}

/// A number that is no port is an error of every operation that takes one, and not another port
/// with the same low bits.
#[test]
fn numbers_that_are_no_ports() {
    let dir = Dir::new("ports");
    // A port that is free, and one more than the last: its low bits are those of the free one.
    let port = i64::from(TcpListener::bind("127.0.0.1:0").and_then(|l| l.local_addr()).expect("address").port());
    for target in targets() {
        for port in [-1, 65536, 65536 + port, port - 65536, i64::MIN, i64::MAX] {
            let ran = net().run(target, &["port", &port.to_string()], b"", &dir.0);
            let error = |what: &str| format!("{what}: invalid argument\n");
            let want = ["listen", "udp", "connect", "send", "lookup", "dial"].map(error).concat() + "parse: none\n";
            assert_eq!(ran.text(), want, "{target:?}, {port}");
        }
        for text in ["65536", "-1", "x", "80x", "", "9223372036854775808"] {
            let ran = program("examples/echo_server.vow").run(target, &[text], b"", &dir.0);
            assert_eq!((ran.status, ran.text(), &ran.stderr[..]), (Some(1), "", &b"invalid argument\n"[..]), "{target:?}, {text:?}");
        }
    }
}

#[test]
fn datagrams_with_rust() {
    for target in targets() {
        for version in versions() {
            let sizes = [0usize, 1, 1000, 65_000];
            let count = sizes.len().to_string();
            let mut child = net().command(target).args(["echo", version, &count]).stdout(Stdio::piped()).spawn().expect("start");
            let mut line = String::new();
            BufReader::new(child.stdout.take().expect("stdout")).read_line(&mut line).expect("line");
            let ip: IpAddr = if *version == "6" { Ipv6Addr::LOCALHOST.into() } else { Ipv4Addr::LOCALHOST.into() };
            let u = UdpSocket::bind((ip, 0)).expect("bind");
            u.set_read_timeout(Some(PATIENCE)).expect("timeout");
            // This side has the limit of the system, which is 9216 bytes on macOS and FreeBSD.
            let sizes = sizes.map(|n: usize| if cfg!(any(target_os = "macos", target_os = "freebsd")) { n.min(9216) } else { n });
            let to = SocketAddr::new(ip, line.trim().parse().expect("port"));
            for size in sizes {
                let bytes: Vec<u8> = (0..size).map(|i| i as u8).collect();
                u.send_to(&bytes, to).expect("send");
                let mut got = vec![0; 70_000];
                let (n, from) = datagram(&u, &mut got).expect("receive");
                assert!(from == to && got[..n] == bytes, "{size} bytes");
            }
            assert_eq!(wait(&mut child, PATIENCE), Some(0));
        }
    }
}

/// The program in `examples/`, which answers by lines.
#[test]
fn the_example_echo_server_works() {
    for target in targets() {
        let mut child = program("examples/echo_server.vow").command(target).stdout(Stdio::piped()).spawn().expect("start");
        let mut line = String::new();
        BufReader::new(child.stdout.take().expect("stdout")).read_line(&mut line).expect("line");
        let address: SocketAddr = line.trim().strip_prefix("listening on ").expect("address").parse().expect("address");
        assert!(address.ip().is_loopback());
        let connect = || {
            let c = std::net::TcpStream::connect(address).expect("connect");
            c.set_read_timeout(Some(PATIENCE)).expect("timeout");
            c
        };
        let mut c = connect();
        c.write_all(b"one\ntwo\r\n\nth").expect("write");
        std::thread::sleep(Duration::from_millis(20));
        c.write_all(b"ree\nno end").expect("write");
        c.shutdown(std::net::Shutdown::Write).expect("shutdown");
        let mut s = String::new();
        c.read_to_string(&mut s).expect("read");
        assert_eq!(s, "one\ntwo\r\n\nthree\nno end\n");
        // A line that is too long ends the connection, not the server.
        let mut c = connect();
        let _ = c.write_all(&vec![b'x'; 200_000]);
        let mut v = Vec::new();
        let _ = c.read_to_end(&mut v);
        assert!(v.is_empty());
        let mut c = connect();
        c.write_all(b"stop\n").expect("write");
        let mut s = String::new();
        c.read_to_string(&mut s).expect("read");
        assert_eq!(s, "stop\n");
        assert_eq!(wait(&mut child, PATIENCE), Some(0));
    }
}

// ----- Names -----

/// A name in the form of a message.
fn wire(name: &str) -> Vec<u8> {
    let mut v = Vec::new();
    for part in name.trim_end_matches('.').split('.') {
        v.push(part.len() as u8);
        v.extend(part.bytes());
    }
    v.push(0);
    v
}

/// One record: the name points to the one in the question.
fn record(kind: u16, data: &[u8]) -> Vec<u8> {
    let mut v = vec![0xC0, 12];
    v.extend(kind.to_be_bytes());
    v.extend([0, 1, 0, 0, 1, 0]);
    v.extend((data.len() as u16).to_be_bytes());
    v.extend(data);
    v
}

/// The answer to a question with these flags and records.
fn reply(question: &[u8], flags: u16, records: &[Vec<u8>]) -> Vec<u8> {
    let mut v = question[..2].to_vec();
    v.extend(flags.to_be_bytes());
    v.extend([0, 1]);
    v.extend((records.len() as u16).to_be_bytes());
    v.extend([0; 4]);
    v.extend(&question[12..]);
    v.extend(records.concat());
    v
}

const OK: u16 = 0x8180;

/// What a well-behaved server says to a question: `host.example` has an alias and three
/// addresses, everything else does not exist.
fn answer(question: &[u8]) -> Vec<u8> {
    assert_eq!(question[2..12], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0], "a question, and recursion desired");
    let name = &question[12..question.len() - 4];
    let kind = question[question.len() - 3];
    assert_eq!(question[question.len() - 2..], [0, 1]);
    if name != wire("host.example") {
        return reply(question, OK | 3, &[]);
    }
    let alias = record(5, &wire("other.example"));
    // The records are of the alias, whose name points into the one before.
    let ends = |kind: u16, data: &[u8]| {
        let mut r = record(kind, data);
        r[1] = (question.len() + 12) as u8;
        r
    };
    let v6: Ipv6Addr = "2001:db8::7".parse().expect("address");
    match kind {
        1 => reply(question, OK, &[alias, ends(1, &[192, 0, 2, 1]), ends(1, &[192, 0, 2, 2])]),
        28 => reply(question, OK, &[alias, ends(28, &v6.octets())]),
        _ => panic!("kind {kind}"),
    }
}

/// Runs `net.vow` in the interpreter with these arguments.
fn run(args: &[&str], setup: impl Fn(&mut World)) -> String {
    let (it, _) = net().interpret(|w| {
        w.set_args(&[&["net"], args].concat());
        setup(w);
    });
    String::from_utf8_lossy(it.output()).into_owned()
}

const HOSTS: &str =
    "# 1.1.1.1 commented\n127.0.0.1 localhost\n10.0.0.1\tServer server.lan # x\n\n::5 server\n10.0.0.2 other#name\nfe80::1%lo zone\n\
                     10.0.0.3 other\nbad server\n10.0.0.4 server";

#[test]
fn names_in_the_hosts_file() {
    let hosts = |w: &mut World| w.add_file("/etc/hosts", HOSTS);
    for (name, want) in [
        ("localhost", "127.0.0.1:80\n"),
        ("LOCALHOST", "127.0.0.1:80\n"),
        ("server", "10.0.0.1:80\n[::5]:80\n10.0.0.4:80\n"),
        ("server.lan", "10.0.0.1:80\n"),
        ("other", "10.0.0.2:80\n10.0.0.3:80\n"),
        ("10.9.8.7", "10.9.8.7:80\n"),
        ("::1", "[::1]:80\n"),
        ("", "error: no such file or directory\n"),
        ("bad name", "error: no such file or directory\n"),
        ("name\nserver", "error: no such file or directory\n"),
        // Without a name server.
        ("commented", "error: timed out\n"),
        ("zone", "error: timed out\n"),
    ] {
        assert_eq!(run(&["lookup", name], hosts), want, "{name:?}");
    }
    assert_eq!(run(&["lookup", "localhost"], |_| {}), "127.0.0.1:80\n");
    // Without the files there are no entries; but what cannot be read may have one.
    for path in ["/etc/hosts", "/etc/resolv.conf"] {
        assert_eq!(run(&["lookup", "server"], |w| w.add_dir(path)), "error: is a directory\n", "{path}");
    }
}

#[test]
fn names_from_name_servers() {
    let conf = "nameserver 10.0.0.53\n# nameserver 1.1.1.1\noptions x\nnameserver bad\nnameserver ::53\nnameserver 10.0.0.54\nnameserver 10.0.0.55\n";
    let servers: Vec<SocketAddr> = ["10.0.0.53:53", "[::53]:53", "10.0.0.54:53"].iter().map(|s| s.parse().expect("address")).collect();
    let elsewhere: SocketAddr = "10.0.0.99:53".parse().expect("address");
    let found = "192.0.2.1:80\n192.0.2.2:80\n[2001:db8::7]:80\n";
    type Serve = fn(usize, &[u8]) -> Vec<(Option<usize>, Vec<u8>)>;
    let ask = |name: &str, serve: Serve| {
        let servers = servers.clone();
        run(&["lookup", name], move |w| {
            w.add_file("/etc/resolv.conf", conf);
            let servers = servers.clone();
            w.set_datagrams(move |to, question| {
                // The fourth server is never asked.
                let i = servers.iter().position(|s| *s == to).expect("a server");
                serve(i, question).into_iter().map(|(from, v)| (from.map_or(elsewhere, |i| servers[i]), v)).collect()
            });
        })
    };
    assert_eq!(ask("host.example", |i, q| vec![(Some(i), answer(q))]), found);
    assert_eq!(ask("host.example.", |i, q| vec![(Some(i), answer(q))]), found);
    assert_eq!(ask("nobody.example", |i, q| vec![(Some(i), answer(q))]), "error: no such file or directory\n");
    // The first servers are silent, or say that they cannot.
    assert_eq!(ask("host.example", |i, q| if i == 2 { vec![(Some(2), answer(q))] } else { vec![] }), found);
    assert_eq!(ask("host.example", |i, q| vec![(Some(i), if i == 1 { answer(q) } else { reply(q, OK | 2, &[]) })]), found);
    assert_eq!(ask("host.example", |_, _| vec![]), "error: timed out\n");
    assert_eq!(ask("host.example", |i, q| vec![(Some(i), reply(q, OK | 5, &[]))]), "error: input or output error\n");
    // The name is there but has no address.
    assert_eq!(ask("host.example", |i, q| vec![(Some(i), reply(q, OK, &[]))]), "error: no such file or directory\n");
    // It has no IPv4 address, and about the others there is no answer: nobody said that there are none.
    fn four(q: &[u8]) -> bool {
        q[q.len() - 3] == 1
    }
    assert_eq!(ask("host.example", |i, q| if four(q) { vec![(Some(i), reply(q, OK, &[]))] } else { vec![] }), "error: timed out\n");
    let refused: Serve = |i, q| vec![(Some(i), if four(q) { reply(q, OK, &[]) } else { reply(q, OK | 5, &[]) })];
    assert_eq!(ask("host.example", refused), "error: input or output error\n");
    // With one it is no matter.
    assert_eq!(ask("host.example", |i, q| if four(q) { vec![(Some(i), answer(q))] } else { vec![] }), "192.0.2.1:80\n192.0.2.2:80\n");

    // Lies come before the truth: from another address, with another number, about another
    // name or kind, questions, and bytes without sense. They are passed over.
    let lies: Serve = |i, q| {
        let lie = |q: &[u8]| reply(q, OK, &[record(1, &[6, 6, 6, 6]), record(28, &[6; 16])]);
        let mut number = q.to_vec();
        number[1] ^= 1;
        let mut name = q.to_vec();
        name[13] ^= 1;
        let mut kind = q.to_vec();
        let at = kind.len() - 3;
        kind[at] ^= 1;
        let mut short = q.to_vec();
        short.truncate(q.len() - 1);
        vec![
            (None, lie(q)),
            (Some((i + 1) % 3), lie(q)),
            (Some(i), lie(&number)),
            (Some(i), lie(&name)),
            (Some(i), lie(&kind)),
            (Some(i), reply(q, 0x0100, &[record(1, &[6, 6, 6, 6])])),
            (Some(i), short),
            (Some(i), vec![]),
            (Some(i), vec![0xff; 600]),
            (Some(i), answer(q)),
        ]
    };
    assert_eq!(ask("host.example", lies), found);

    // Answers to the question that make no sense are the failure of that server.
    for broken in [
        // More records than there are.
        (|q| {
            let mut v = answer(q);
            v[7] = 200;
            v
        }) as fn(&[u8]) -> Vec<u8>,
        // A record that is longer than the message.
        |q| reply(q, OK, &[vec![0xC0, 12, 0, 1, 0, 1, 0, 0, 0, 0, 0, 200, 1, 2, 3, 4]]),
        // A name without an end, and one with a part of a kind that does not exist.
        |q| reply(q, OK, &[vec![63]]),
        |q| reply(q, OK, &[vec![0x80, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 1, 2, 3, 4]]),
    ] {
        let run = run(&["lookup", "host.example"], |w| {
            w.add_file("/etc/resolv.conf", "nameserver 10.0.0.53\nnameserver 10.0.0.54\n");
            w.set_datagrams(move |to, q| vec![(to, if to.ip() == IpAddr::from([10, 0, 0, 53]) { broken(q) } else { answer(q) })]);
        });
        assert_eq!(run, found);
    }
    // An address of the wrong size is none.
    let wrong: Serve = |i, q| vec![(Some(i), reply(q, OK, &[record(1, &[1, 2, 3]), record(28, &[1; 15]), record(1, &[1, 2, 3, 4])]))];
    assert_eq!(ask("host.example", wrong), "1.2.3.4:80\n");
}

/// Damaged answers of the right server never do more than fail.
#[test]
fn random_answers_of_a_name_server() {
    for seed in 0..400 {
        run(&["lookup", "host.example"], |w| {
            w.add_file("/etc/resolv.conf", "nameserver 10.0.0.53\n");
            let mut rng = Rng(seed);
            w.set_datagrams(move |to, q| {
                let mut v = answer(q);
                for _ in 0..1 + rng.below(4) {
                    let at = 2 + rng.below(v.len() - 2);
                    match rng.below(3) {
                        0 => v.truncate(at + 1),
                        _ => v[at] = *rng.pick(&[0, 1, 0x3f, 0x40, 0xc0, 0xff, rng.0 as u8]),
                    }
                    if v.len() < 4 {
                        break;
                    }
                }
                vec![(to, v)]
            });
        });
    }
}

#[test]
fn every_operation_of_a_lookup_can_fail() {
    let setup = |w: &mut World| {
        w.set_args(&["net", "dial", "host.example", "80"]);
        w.add_file("/etc/hosts", HOSTS);
        w.add_file("/etc/resolv.conf", "nameserver 10.0.0.53\nnameserver ::53\n");
        w.set_datagrams(|to, q| vec![(to, answer(q))]);
        // The first address does not answer.
        w.add_server("192.0.2.2:80".parse().expect("address"), vec![Event::Silence]);
        w.add_server("[2001:db8::7]:80".parse().expect("address"), vec![Event::Silence]);
    };
    let good = with_faults(
        net(),
        &[5, 11, 24, 101],
        setup,
        |_| Vec::new(),
        |good, failed, what| {
            let next: &[u8] = b"[2001:db8::7]:80\n";
            assert!(failed.result != 0 || failed.output == good.output || failed.output == next, "{what}: {failed:?}");
        },
    );
    assert_eq!(String::from_utf8_lossy(&good.output), "192.0.2.2:80\n");
    // A name server that cuts its answer is asked over TCP.
    let setup = |w: &mut World| {
        w.set_args(&["net", "lookup", "host.example"]);
        w.add_file("/etc/resolv.conf", "nameserver 10.0.0.53\n");
        w.set_datagrams(|to, q| vec![(to, reply(q, OK | 0x200, &[]))]);
    };
    assert_eq!(run(&["lookup", "host.example"], setup), "error: connection refused\n");
}

/// Asking has one time limit from the question to the last byte of the answer, however that is
/// cut: a server cannot hold a program with a byte now and then.
#[test]
fn a_name_server_that_answers_slowly() {
    let cut = |to: SocketAddr, q: &[u8]| vec![(to, reply(q, OK | 0x200, &[]))];
    // The number in the question is random, and the same each time in the interpreter's world.
    let question = Arc::new(Mutex::new(Vec::new()));
    let seen = question.clone();
    let ask = ["ask", "53", "host.example", "1"];
    let nobody = run(&ask, |w| {
        let seen = seen.clone();
        w.set_datagrams(move |to, q| {
            *seen.lock().unwrap() = q.to_vec();
            cut(to, q)
        });
    });
    assert_eq!(nobody, "error: connection refused\n");
    let answer = answer(&question.lock().unwrap());
    let bytes = [&(answer.len() as u16).to_be_bytes()[..], &answer].concat();
    let slowly = |every: i64| {
        run(&ask, |w| {
            w.set_datagrams(cut);
            let events = bytes.iter().flat_map(|b| [Event::Pause(every), Event::Data(vec![*b])]).collect();
            w.add_server("127.0.0.1:53".parse().expect("address"), events);
        })
    };
    // The program waits half a second.
    assert_eq!(slowly(400_000_000 / bytes.len() as i64), "192.0.2.1:80\n192.0.2.2:80\n");
    assert_eq!(slowly(600_000_000 / bytes.len() as i64), "error: timed out\n");
    assert_eq!(slowly(400_000_000), "error: timed out\n");
}

/// The time over UDP and the time over TCP count together.
#[test]
fn a_real_name_server_that_answers_slowly() {
    let dir = Dir::new("slow-dns");
    let pause = || std::thread::sleep(Duration::from_millis(350));
    for target in targets() {
        let (udp, tcp) = both();
        let port = udp.local_addr().expect("address").port().to_string();
        std::thread::scope(|scope| {
            scope.spawn(|| {
                let mut b = [0; 600];
                let (n, from) = datagram(&udp, &mut b).expect("question");
                pause();
                udp.send_to(&reply(&b[..n], OK | 0x200, &[]), from).expect("send");
                // On a busy machine the time may be over before the program comes here.
                tcp.set_nonblocking(true).expect("nonblocking");
                for _ in 0..200 {
                    if let Ok((mut c, _)) = tcp.accept() {
                        pause();
                        let v = answer(&b[..n]);
                        let _ = c.write_all(&[&(v.len() as u16).to_be_bytes()[..], &v].concat());
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(5));
                }
            });
            let ran = net().run(target, &["ask", &port, "host.example", "1"], b"", &dir.0);
            assert_eq!(ran.text(), "error: timed out\n");
        });
    }
}

/// Sockets for UDP and TCP with the same port.
fn both() -> (UdpSocket, TcpListener) {
    loop {
        let udp = UdpSocket::bind("127.0.0.1:0").expect("bind");
        udp.set_read_timeout(Some(PATIENCE)).expect("timeout");
        if let Ok(tcp) = TcpListener::bind(udp.local_addr().expect("address")) {
            return (udp, tcp);
        }
    }
}

/// A name server over real sockets, with an answer that needs TCP.
#[test]
fn a_real_name_server() {
    let dir = Dir::new("dns");
    for target in targets() {
        let (udp, tcp) = both();
        let port = udp.local_addr().expect("address").port().to_string();
        std::thread::scope(|scope| {
            scope.spawn(|| {
                let mut b = [0; 600];
                for long in [false, true] {
                    let (n, from) = datagram(&udp, &mut b).expect("question");
                    // The answer to another question first.
                    udp.send_to(b"nonsense", from).expect("send");
                    udp.send_to(&if long { reply(&b[..n], OK | 0x200, &[]) } else { answer(&b[..n]) }, from).expect("send");
                    if long {
                        let (mut c, _) = tcp.accept().expect("accept");
                        let mut size = [0; 2];
                        c.read_exact(&mut size).expect("size");
                        let mut q = vec![0; u16::from_be_bytes(size) as usize];
                        c.read_exact(&mut q).expect("question");
                        assert_eq!(q, b[..n]);
                        let all: Vec<Vec<u8>> = (0..200).map(|i| record(1, &[10, 1, 1, i])).collect();
                        let v = reply(&q, OK, &all);
                        c.write_all(&(v.len() as u16).to_be_bytes()).expect("write");
                        c.write_all(&v[..700]).expect("write");
                        std::thread::sleep(Duration::from_millis(20));
                        c.write_all(&v[700..]).expect("write");
                    }
                }
            });
            let ran = net().run(target, &["ask", &port, "host.example", "28"], b"", &dir.0);
            assert_eq!(ran.text(), "[2001:db8::7]:80\n");
            let ran = net().run(target, &["ask", &port, "host.example", "1"], b"", &dir.0);
            assert_eq!(ran.text(), (0..200).map(|i| format!("10.1.1.{i}:80\n")).collect::<String>());
        });
        // Nobody there: the wait is as long as asked for, or the system says it at once.
        drop((udp, tcp));
        let ran = net().run(target, &["ask", &port, "host.example", "1"], b"", &dir.0);
        assert!(["error: connection refused\n", "error: timed out\n"].contains(&ran.text()), "{}", ran.text());
    }
}

/// A signal ends an operation with a time limit, and it goes on with what is left of the time. When it had all of it again, a program with a
/// signal every 50 ms waited for ever. `SIGCONT` ends a wait whether a program looks for it or not.
#[test]
#[cfg(unix)]
fn signals_do_not_make_a_time_limit_longer() {
    let program = program("crates/cli/tests/outside/limits.vow");
    let full = cfg!(target_os = "linux");
    let mut want: String =
        ["accept", "read_all", "read", "stream", "readable", "write_all", "receive"].map(|what| format!("{what} 11 true\n")).concat();
    want.insert_str(0, "long 0 true\n");
    if full {
        want += "connect 11 true\n";
    }
    for target in [Target::Native, Target::Plain] {
        let mut cmd = program.command(target);
        let mut child = cmd.args(full.then_some("full")).stdout(Stdio::piped()).spawn().expect("start");
        let id = child.id().to_string();
        let start = std::time::Instant::now();
        while child.try_wait().expect("wait").is_none() {
            for signal in ["-STOP", "-CONT"] {
                // It may have ended meanwhile; its number is still its own, because nobody waited for it.
                let _ = Command::new("kill").args([signal, &id]).stderr(Stdio::null()).status().expect("kill");
            }
            if start.elapsed() > Duration::from_secs(60) {
                child.kill().expect("kill");
                break;
            }
            std::thread::sleep(Duration::from_millis(50));
        }
        let mut out = String::new();
        child.stdout.take().expect("stdout").read_to_string(&mut out).expect("text");
        child.wait().expect("wait");
        assert_eq!(out, want, "{target:?}");
    }
}

/// A token and a limit end what waits: a listener, reading and writing. A host may say that a new connection can be read before anything came.
#[test]
fn deadlines_in_one_thread() {
    let dir = Dir::new("deadlines");
    for target in targets() {
        let ran = program("crates/cli/tests/outside/deadlines.vow").run::<&str>(target, &[], b"", &dir.0);
        let want = "accept 125 in time\nread 125 in time\nlimit 11 in time\nwritable\nwrite 11 in time\n";
        assert_eq!((ran.status, ran.text()), (Some(0), want), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// Connections that are closed while the other side reads nothing: closing does not wait, all that was written arrives, and then the end.
#[test]
fn closing_loses_nothing() {
    let dir = Dir::new("left");
    for target in targets() {
        let ran = program("crates/cli/tests/outside/left.vow").run::<&str>(target, &[], b"", &dir.0);
        assert_eq!((ran.status, ran.text()), (Some(0), "20 whole\n"), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// The hosts of WASI 0.2, and Linux to compare them with.
fn hosts_and_linux() -> Vec<Target> {
    targets().into_iter().filter(|t| t.is_two() || cfg!(target_os = "linux") && *t == Target::Native).collect()
}

/// `net.watch_once` takes any number, also one that is the address of something the program wrote. Only those of open handles mean anything.
#[test]
fn numbers_that_a_program_made_up() {
    let want = "quiet: 0\nmade up: 0 known, 0 bytes changed\nnegative: 0 0 0\nlarge: 32 32 32\nclosed: 32\nused again: true 0\nwith a connection: 1\n\
                many: 300\nafter many: 1\naccepted: 0 0\nafter a write: 1 1\n3 bytes, 99\n";
    let dir = Dir::new("numbers");
    for target in hosts_and_linux() {
        let ran = program("crates/cli/tests/outside/numbers.vow").run::<&str>(target, &[], b"", &dir.0);
        assert_eq!((ran.text(), ran.status), (want, Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// The library always passes 28 bytes of an address, and a program may pass fewer: nothing behind them is read. Linux wants 16 for one family and 28
/// for the other (it takes 24 to 27, too, which has no scope).
#[test]
fn addresses_of_every_size() {
    let short = "22 22 22";
    let mut want = String::new();
    for (family, sizes) in [(2, [0, 1, 15].as_slice()), (10, &[0, 1, 15, 16, 27])] {
        for n in [0, 1, 15, 16, 27, 28, 40] {
            want += &format!("{family} {family} {n}: {}\n", if sizes.contains(&n) { short } else { "0 0 -4" });
        }
        want += &format!("{family} {} 28: 97 97 97\n{family} 258 28: 97 97 97\n", 12 - family);
        want += &format!("{family} 0 28: 97 97 97\n");
    }
    want += "kind 0: 22\nkind 3: 22\nkind 4097: 22\nkind 2050: 0 11\n";
    let dir = Dir::new("address-sizes");
    for target in targets().into_iter().filter(|t| t.is_two()) {
        let ran = program("crates/cli/tests/outside/address_sizes.vow").run::<&str>(target, &[], b"", &dir.0);
        assert_eq!((ran.text(), ran.status), (&*want, Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// The end of one half of a connection comes behind the last byte, however slowly the other side reads, and nobody waits for that.
#[test]
fn ending_a_half_loses_nothing() {
    let one = "0 0 soon true, more 32, whole true, back";
    let want = format!("1: {one} 6\n1: {one} 6\n2: {one} 0\n2: {one} 0\nother numbers: 22 22\n");
    let dir = Dir::new("half");
    for target in hosts_and_linux() {
        let ran = program("crates/cli/tests/outside/half.vow").run::<&str>(target, &[], b"", &dir.0);
        assert_eq!((ran.text(), ran.status), (&*want, Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// While the other side of a closed connection still has something to read, lines are in a file when the call that wrote them returns, and each
/// handle is behind its own last one.
#[test]
fn files_beside_a_connection_with_a_rest() {
    let dir = Dir::new("behind");
    for target in hosts_and_linux() {
        let _ = std::fs::remove_file(dir.path("log"));
        let ran = program("crates/cli/tests/outside/behind.vow").run::<&str>(target, &[], b"", &dir.0);
        let want = "missing 0, places 5000 5004\nwhole true\n";
        assert_eq!((ran.text(), ran.status), (want, Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// A program that ends, also with `process.end` and an open connection, has sent and printed everything that it wrote.
#[test]
fn the_last_words_of_a_program() {
    let p = program("crates/cli/tests/outside/last_words.vow");
    for target in hosts_and_linux() {
        for how in ["open", "closed", "print"] {
            let dir = Dir::new(&format!("last-{how}-{target:?}"));
            let (port, came) = slow_server();
            let ran = p.run(target, &[&port.to_string(), how], b"", &dir.0);
            let text = if how == "print" { "the last line\n" } else { "" };
            let said = String::from_utf8_lossy(&ran.stderr);
            assert_eq!((ran.text(), ran.status), (text, Some(status_on(target, 3))), "{how} {target:?}: {said}");
            let sent = std::fs::read_to_string(dir.path("sent")).expect("read").parse::<u64>().expect("a number");
            let came = came.recv_timeout(Duration::from_secs(60)).expect("a connection").expect("the end");
            assert!(0 < sent && came == sent, "{how} {target:?}: {came} of {sent}");
        }
    }
}
