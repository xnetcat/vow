//! Names in archives that somebody else wrote, unpacked by `examples/tools/varc` on every system.

mod outside;

use outside::*;
use std::path::Path;
use std::process::Command;

/// All names under `dir`.
fn tree(dir: &Path, name: &str, into: &mut Vec<String>) {
    for e in std::fs::read_dir(dir).expect("a directory") {
        let e = e.expect("an entry");
        let name = format!("{name}/{}", e.file_name().to_string_lossy());
        into.push(name.clone());
        if e.file_type().expect("a kind").is_dir() {
            tree(&e.path(), &name, into);
        }
    }
    into.sort();
}

/// The file `name` with the text `bad`, as it stands in a tar file.
fn tar_entry(name: &str) -> Vec<u8> {
    tar_entry_with(name, 0o644)
}

fn tar_entry_with(name: &str, mode: u32) -> Vec<u8> {
    let mut h = [0u8; 512];
    h[..name.len()].copy_from_slice(name.as_bytes());
    h[100..107].copy_from_slice(format!("{mode:07o}").as_bytes());
    h[124..135].copy_from_slice(b"00000000003");
    h[148..156].copy_from_slice(b"        ");
    h[156] = b'0';
    let sum: u32 = h.iter().map(|x| u32::from(*x)).sum();
    h[148..155].copy_from_slice(format!("{sum:06o}\0").as_bytes());
    [&h[..], b"bad", &[0; 509]].concat()
}

/// The file `name` with the text `bad`, as it stands in a zip file, and what the directory at the end says of it if it begins at `at`.
fn zip_entry(name: &str, at: usize) -> [Vec<u8>; 2] {
    let n = (name.len() as u16).to_le_bytes();
    // Stored, no time, the checksum, 3 bytes twice, the length of the name.
    let about = [&[20, 0, 0, 0, 0, 0, 0, 0, 0, 0][..], &0x822b_39fbu32.to_le_bytes(), &[3, 0, 0, 0, 3, 0, 0, 0], &n, &[0, 0]].concat();
    let file = [b"PK\x03\x04", &about[..], name.as_bytes(), b"bad"].concat();
    let central = [b"PK\x01\x02\x14\x00", &about[..], &[0; 10], &(at as u32).to_le_bytes(), name.as_bytes()].concat();
    [file, central]
}

/// A zip file with a file `bad` for each of the names.
fn zip_of(names: &[&str]) -> Vec<u8> {
    let (mut files, mut central) = (Vec::new(), Vec::new());
    for name in names {
        let [file, about] = zip_entry(name, files.len());
        files.extend(file);
        central.extend(about);
    }
    let n = (names.len() as u16).to_le_bytes();
    let (size, at) = ((central.len() as u32).to_le_bytes(), (files.len() as u32).to_le_bytes());
    [&files[..], &central, b"PK\x05\x06\0\0\0\0", &n, &n, &size, &at, &[0, 0]].concat()
}

/// What Windows takes for a way out of the directory is left out on every system.
#[test]
fn an_archive_leads_out_of_no_directory() {
    let top = Dir::new("varc-names");
    let exe = program("examples/tools/varc/varc.vow").build(Target::Native);
    std::fs::create_dir_all(top.path("deep/er/in")).expect("directories");
    let bad = [
        r"..\evil",
        r"..\..\evil",
        r"sub/..\..\..\evil",
        r"in\evil",
        r"\evil",
        r"\\localhost\C$\evil",
        "C:/evil",
        "C:evil",
        "a/../C:/evil",
    ];
    let names: Vec<&str> = bad.into_iter().chain(["12-30/fine"]).collect();
    let tar: Vec<u8> = names.iter().flat_map(|n| tar_entry(n)).chain([0; 1024]).collect();
    std::fs::write(top.path("deep/er/x.tar"), tar).expect("a file");
    std::fs::write(top.path("deep/er/x.zip"), zip_of(&names)).expect("a file");
    let left: String = bad.iter().map(|n| format!("varc: {n}: leads out of the directory, left out\n")).collect();
    for (file, to) in [("x.tar", "in"), ("x.zip", "in2"), ("x.zip", "in")] {
        let r = Command::new(&exe).args(["unpack", file, to]).current_dir(top.path("deep/er")).output().expect("start");
        assert_eq!((r.status.code(), &*String::from_utf8_lossy(&r.stderr)), (Some(1), &left[..]), "{file}");
    }
    let mut got = Vec::new();
    tree(&top.path("deep"), "", &mut got);
    let fine = ["/er/in", "/er/in/12-30", "/er/in/12-30/fine", "/er/in2", "/er/in2/12-30", "/er/in2/12-30/fine"];
    assert_eq!(got, [&["/er"], &fine[..], &["/er/x.tar", "/er/x.zip"]].concat());
    assert!(!top.path("evil").exists() && !Path::new("C:/evil").exists());
    // A junction needs no rights on Windows. A name goes neither through it nor in its place.
    #[cfg(windows)]
    {
        std::fs::create_dir(top.path("j")).expect("a directory");
        std::fs::create_dir(top.path("victim")).expect("a directory");
        let made = Command::new("cmd").args(["/c", "mklink", "/J", r"j\there", "victim"]).current_dir(&top.0).output().expect("start");
        assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
        for (name, said) in [
            (r"there\through", "varc: there\\through: leads out of the directory, left out\n"),
            ("there/through", "varc: there/through: not a directory\n"),
            // Whether Windows replaces the junction itself or refuses that.
            ("there", ""),
        ] {
            std::fs::write(top.path("j.tar"), [&tar_entry(name)[..], &[0; 1024]].concat()).expect("a file");
            std::fs::write(top.path("j.zip"), zip_of(&[name])).expect("a file");
            for file in ["j.tar", "j.zip"] {
                let r = Command::new(&exe).args(["unpack", file, "j"]).current_dir(&top.0).output().expect("start");
                let error = String::from_utf8_lossy(&r.stderr);
                assert!(if said.is_empty() { error.lines().count() <= 1 } else { error == said }, "{file}: {name}: {error}");
                assert_eq!(std::fs::read_dir(top.path("victim")).expect("a list").count(), 0, "{file}: {name}");
            }
        }
        // The archive itself has a path of the system.
        let to = top.path("victim").join("x.tar");
        for file in [r"victim\x.tar", to.to_str().expect("a path")] {
            let r = Command::new(&exe).args(["pack", "deep", file]).current_dir(&top.0).output().expect("start");
            assert_eq!((r.status.code(), &*String::from_utf8_lossy(&r.stderr)), (Some(0), ""), "{file}");
            std::fs::remove_file(&to).expect("the archive");
        }
    }
}

/// Files that are there already, with more and with fewer permissions: afterwards they have those of the archive, less the mask of the user.
#[cfg(unix)]
#[test]
fn unpacked_files_have_the_permissions_of_the_archive() {
    use std::os::unix::fs::PermissionsExt;
    let top = Dir::new("varc-modes");
    let exe = program("examples/tools/varc/varc.vow").build(Target::Native);
    std::fs::create_dir(top.path("to")).expect("a directory");
    let entries = [("key", 0o600), ("run", 0o755), ("text", 0o644)];
    let tar: Vec<u8> = entries.iter().flat_map(|(n, mode)| tar_entry_with(n, *mode)).chain([0; 1024]).collect();
    std::fs::write(top.path("x.tar"), tar).expect("a file");
    for old in [0o600, 0o644, 0o666, 0o777] {
        for (name, _) in entries {
            let f = top.path("to").join(name);
            let _ = std::fs::remove_file(&f);
            std::fs::write(&f, "old").expect("a file");
            std::fs::set_permissions(&f, std::fs::Permissions::from_mode(old)).expect("permissions");
        }
        let r = Command::new("sh")
            .args(["-c", "umask 022; exec \"$0\" unpack x.tar to"])
            .arg(&exe)
            .current_dir(&top.0)
            .output()
            .expect("start");
        assert_eq!((r.status.code(), &*String::from_utf8_lossy(&r.stderr)), (Some(0), ""));
        for (name, mode) in entries {
            let f = top.path("to").join(name);
            assert_eq!(f.metadata().expect("metadata").permissions().mode() & 0o7777, mode, "{name} over {old:o}");
            assert_eq!(std::fs::read(&f).expect("a file"), b"bad");
        }
    }
}
