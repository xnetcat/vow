//! `std/websocket.vow`: right and wrong frames made by hand, talks with Node and Chromium in both directions, plain and over TLS, and a
//! program that sends on a connection that has said goodbye.

mod outside;

use outside::*;
use std::path::Path;
use std::process::Command;

/// Runs parts of `talk.mjs`.
fn talk(parts: &str, more: &[(&str, &Path)]) {
    let dir = Dir::new("websocket");
    let exe = program("crates/cli/tests/websocket/peer.vow").build(Target::Native);
    let mut cmd = Command::new("node");
    cmd.arg(root().join("crates/cli/tests/websocket/talk.mjs")).arg(exe).arg(&dir.0).env("PARTS", parts);
    cmd.envs(more.iter().copied());
    let ran = node(&mut cmd, 120);
    assert!(ran.status == Some(0), "{parts}: {}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
    eprint!("{}", ran.lossy());
}

#[test]
fn right_and_wrong_frames() {
    talk("plain", &[]);
}

#[test]
fn over_tls() {
    talk("tls", &[]);
}

#[test]
fn noise() {
    talk("noise", &[]);
}

/// `examples/chat.vow`: a page whose messages go through the WebSocket of the browser.
#[test]
fn a_page_that_talks() {
    let dir = Dir::new("chat");
    let (site, server) = (dir.0.join("site"), dir.0.join(format!("server{}", std::env::consts::EXE_SUFFIX)));
    for args in [&["--target", "web", "--base", "/", "-o"][..], &["-o"]] {
        let out = if args.len() == 1 { &server } else { &site };
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_vow"));
        let made = cmd.arg("build").arg(root().join("examples/chat.vow")).args(args).arg(out).output().expect("vow");
        assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
    }
    talk("chat", &[("CHAT", &server), ("SITE", &site)]);
}

/// After `websocket.finish` the connection has another type, with which nothing can be sent.
#[test]
fn nothing_is_sent_after_goodbye() {
    let dir = Dir::new("goodbye");
    let file = dir.0.join("late.vow");
    let check = |sent: &str| {
        let source = format!(
            r#"import "std/websocket.vow";
proc gone(s: websocket.Sent) {{ match s {{ ok(c) => websocket.abandon(c), error(code) => Unit.unit }} }}
proc leave(c: websocket.Conn(true)) {{
  match websocket.finish(c, 1000, "") {{ error(code) => Unit.unit, ok(c) => {sent} }}
}}
"#
        );
        std::fs::write(&file, source).expect("write");
        let out = Command::new(env!("CARGO_BIN_EXE_vow")).arg("check").arg(&file).output().expect("vow");
        (out.status.success(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    assert_eq!(check("websocket.abandon(c)"), (true, String::new()));
    let (ok, said) = check("gone(websocket.send(c, \"late\"))");
    assert!(!ok && said.contains("E2002") && said.contains("websocket.Conn(true)") && said.contains("websocket.Conn(false)"), "{said}");
}

/// A sender sends messages. A goodbye that waited for the end of a message in pieces would let more go out after it.
#[test]
fn a_sender_sends_only_messages() {
    let dir = Dir::new("kinds");
    let file = dir.0.join("kinds.vow");
    for (kind, fine) in [
        ("websocket.text_frame()", true),
        ("websocket.binary_frame()", true),
        ("websocket.close_frame()", false),
        ("9", false),
        ("0", false),
    ] {
        let source = format!(
            "import \"std/websocket.vow\";\nproc say(ref s: websocket.Sender) -> io.Done {{ websocket.post_as(s, {kind}, \"\") }}\n"
        );
        std::fs::write(&file, source).expect("write");
        let out = Command::new(env!("CARGO_BIN_EXE_vow")).arg("check").arg(&file).output().expect("vow");
        assert_eq!(out.status.success(), fine, "{kind}: {}", String::from_utf8_lossy(&out.stderr));
    }
}

/// What another thread has sent while the connection was sending a message in pieces is dropped when the connection ends in the middle, and not
/// only when that thread drops its sender.
#[test]
fn what_waits_ends_with_the_connection() {
    let ran = run(&mut program("crates/cli/tests/websocket/held.vow").command(Target::Native), b"");
    // Two bytes in front of the ten.
    assert_eq!((ran.text(), ran.status), ("0\n12\ntrue\n12\n0\ntrue\n", Some(0)));
}
