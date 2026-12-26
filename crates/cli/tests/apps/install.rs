use super::*;
use std::os::unix::fs::PermissionsExt;

/// A release with programs that are scripts, and a directory to install them in.
struct Release {
    top: TempDir,
    target: String,
}

impl Release {
    fn new(tag: &str) -> Release {
        // As the script calls the systems.
        let system = if cfg!(target_os = "macos") { "apple-darwin" } else { "unknown-linux-musl" };
        let release = Release { top: TempDir::new(tag), target: format!("{}-{system}", std::env::consts::ARCH) };
        release.pack("vow", &[("vow", "echo vow 1")]);
        release.pack("vow-tools", &[("vfd", "echo vfd 1"), ("vgrep", "echo vgrep 1"), ("vsort", "echo vsort 1")]);
        release
    }

    /// Writes an archive with these programs, and the sums of all archives.
    fn pack(&self, name: &str, programs: &[(&str, &str)]) {
        let from = self.top.path(&format!("from-{name}"));
        let _ = std::fs::remove_dir_all(&from);
        std::fs::create_dir_all(&from).expect("a directory");
        std::fs::write(from.join("LICENSE"), "MIT\n").expect("a file");
        for (program, script) in programs {
            write_script(&from.join(program), script);
        }
        std::fs::create_dir_all(self.top.path("release")).expect("a directory");
        let sums = "cd \"$1\" && tar -czf \"../release/$2\" * && cd ../release && \
                    { sha256sum *.gz 2>/dev/null || shasum -a 256 *.gz; } > SHA256SUMS";
        let archive = format!("{name}-{}.tar.gz", self.target);
        let ran = Command::new("sh").args(["-c", sums, "sh", s(&from), &archive]).status().expect("start");
        assert!(ran.success());
    }

    fn dir(&self) -> PathBuf {
        self.top.path("bin")
    }

    /// What the script says, and whether it went well. Nothing of its own stays behind.
    fn install(&self, args: &[&str]) -> (String, bool) {
        let ran = Command::new("sh")
            .arg(root().join("install.sh"))
            .args(args)
            .env("VOW_BASE_URL", format!("file://{}", self.top.path("release").display()))
            .env("VOW_INSTALL_DIR", self.dir())
            .stdin(Stdio::null())
            .output()
            .expect("start");
        for (name, _) in self.there() {
            assert!(name == ".vow-tools" || !name.starts_with('.'), "{name} is still there");
        }
        ([ran.stdout, ran.stderr].map(|b| String::from_utf8(b).expect("a text")).concat(), ran.status.success())
    }

    /// The files in the directory, and the last line of each.
    fn there(&self) -> Vec<(String, String)> {
        let Ok(entries) = std::fs::read_dir(self.dir()) else { return Vec::new() };
        let mut v: Vec<_> = entries
            .map(|e| {
                let path = e.expect("an entry").path();
                let text = std::fs::read_to_string(&path).unwrap_or_default();
                let name = path.file_name().expect("a name").to_str().expect("a text").to_string();
                (name, text.lines().last().unwrap_or("").to_string())
            })
            .collect();
        v.sort();
        v
    }

    fn programs(&self) -> Vec<String> {
        self.there().into_iter().filter(|(name, _)| name != ".vow-tools").map(|(_, text)| text).collect()
    }
}

fn write_script(path: &Path, script: &str) {
    std::fs::write(path, format!("#!/bin/sh\n{script}\n")).expect("a file");
    std::fs::set_permissions(path, PermissionsExt::from_mode(0o755)).expect("its mode");
}

/// All programs are tried before the first one is replaced.
#[test]
fn install_replaces_everything_or_nothing() {
    let release = Release::new("install");
    let (said, good) = release.install(&["--tools"]);
    assert!(good && said.contains("installed vfd vgrep vsort in "), "{said}");
    let first = ["echo vfd 1", "echo vgrep 1", "echo vow 1", "echo vsort 1"];
    assert_eq!(release.programs(), first);

    release.pack("vow", &[("vow", "echo vow 2")]);
    // The last tool does not start here.
    release.pack("vow-tools", &[("vfd", "echo vfd 2"), ("vgrep", "echo vgrep 2"), ("vsort", "exit 1")]);
    let (said, good) = release.install(&["--tools"]);
    assert!(!good && said.contains("the downloaded `vsort` does not run on this system; nothing was installed"), "{said}");
    assert_eq!(release.programs(), first);

    // A directory is in the place of the last one.
    release.pack("vow-tools", &[("vfd", "echo vfd 2"), ("vgrep", "echo vgrep 2"), ("vsort", "echo vsort 2"), ("vwc", "echo vwc 2")]);
    std::fs::create_dir(release.dir().join("vwc")).expect("a directory");
    for args in [&["--tools"][..], &["--tools", "--force"]] {
        let (said, good) = release.install(args);
        assert!(!good && said.contains("/vwc is a directory; nothing was installed"), "{said}");
    }
    std::fs::remove_dir(release.dir().join("vwc")).expect("removed");
    assert_eq!(release.programs(), first);

    // Nothing is in the way: all are replaced, and once more.
    for _ in 0..2 {
        let (said, good) = release.install(&["--tools"]);
        assert!(good && said.contains("installed vfd vgrep vsort vwc in "), "{said}");
        assert_eq!(release.programs(), ["echo vfd 2", "echo vgrep 2", "echo vow 2", "echo vsort 2", "echo vwc 2"]);
    }
    // Without `--tools` they stay.
    release.pack("vow", &[("vow", "echo vow 3")]);
    assert!(release.install(&[]).1);
    assert_eq!(release.programs(), ["echo vfd 2", "echo vgrep 2", "echo vow 3", "echo vsort 2", "echo vwc 2"]);
}

/// A program of another origin with the name of a tool stays until somebody insists.
#[test]
fn install_leaves_the_programs_of_others() {
    let release = Release::new("install-others");
    std::fs::create_dir_all(release.dir()).expect("a directory");
    write_script(&release.dir().join("vgrep"), "echo of somebody else");
    std::os::unix::fs::symlink("nowhere", release.dir().join("vsort")).expect("a link");
    let left = |said: &str| {
        for name in ["vgrep", "vsort"] {
            let line = format!("/{name} as it is: this script did not install it; --tools --force replaces it\n");
            assert!(said.contains(&line), "{said}");
        }
    };
    let (said, good) = release.install(&["--tools"]);
    assert!(good && said.contains("installed vfd in "), "{said}");
    left(&said);
    assert_eq!(release.programs(), ["echo vfd 1", "echo of somebody else", "echo vow 1", ""]);

    // The next release replaces its own, and still nothing else.
    release.pack("vow-tools", &[("vfd", "echo vfd 2"), ("vgrep", "echo vgrep 2"), ("vsort", "echo vsort 2")]);
    let (said, good) = release.install(&["--tools"]);
    assert!(good, "{said}");
    left(&said);
    assert_eq!(release.programs(), ["echo vfd 2", "echo of somebody else", "echo vow 1", ""]);

    let (said, good) = release.install(&["--tools", "--force"]);
    assert!(good && said.contains("installed vfd vgrep vsort in ") && !said.contains("as it is"), "{said}");
    assert_eq!(release.programs(), ["echo vfd 2", "echo vgrep 2", "echo vow 1", "echo vsort 2"]);
    // What somebody put there afterwards is of another origin again; the others are not.
    write_script(&release.dir().join("vfd"), "echo of somebody else");
    let (said, good) = release.install(&["--tools"]);
    assert!(good && said.contains("installed vgrep vsort in ") && said.contains("/vfd as it is"), "{said}");
    assert_eq!(release.programs(), ["echo of somebody else", "echo vgrep 2", "echo vow 1", "echo vsort 2"]);

    let (said, good) = release.install(&["--all"]);
    assert_eq!((said.as_str(), good), ("vow install: there is no option --all, only --tools and --force\n", false));
}
