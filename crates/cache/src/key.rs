//! Who wrote an entry. Each has a code that only a holder of the user's key can make (HMAC-SHA256, RFC 2104) in the place of a checksum,
//! so that a cache that came with somebody else's files counts for nothing: it was not written with this key.
//!
//! The key is 32 random bytes in a file outside of every project, which is made when it is needed first and which only the
//! user can read ([`file`]). One that could have come with the program is refused ([`not_of_the_program`]). [`KEY_VAR`] can hold one instead, for machines that begin with an empty home each time.
//! Without a key there is no cache. Whoever can read the key can write entries.

use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, PoisonError};

use vow_core::sha256::{hex, sha256, Sha256};

use crate::shelf;
#[cfg(unix)]
use crate::shelf::user;
#[cfg(windows)]
use crate::windows::{self, home, identity};

/// The environment variable with a key as text, in the place of the file.
pub const KEY_VAR: &str = "VOW_CACHE_KEY";
/// The fewest characters of it.
const FEWEST: usize = 32;
const SIZE: usize = 32;

/// A key, as far as it is hashed already.
#[derive(Clone)]
pub struct Key {
    inner: Sha256,
    outer: Sha256,
}

impl std::fmt::Debug for Key {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("Key(..)")
    }
}

impl Key {
    fn new(secret: &[u8; SIZE]) -> Key {
        let padded = |with: u8| {
            let mut block = [with; 64];
            block.iter_mut().zip(secret).for_each(|(b, s)| *b ^= s);
            let mut h = Sha256::new();
            h.update(&block);
            h
        };
        Key { inner: padded(0x36), outer: padded(0x5c) }
    }

    /// The code of `parts`, one behind the other.
    pub(crate) fn code(&self, parts: &[&[u8]]) -> [u8; 32] {
        let (mut inner, mut outer) = (self.inner.clone(), self.outer.clone());
        parts.iter().for_each(|p| inner.update(p));
        outer.update(&inner.finish());
        outer.finish()
    }

    /// Whether `code` is that of `parts`. It takes as long wherever the first difference is.
    pub(crate) fn fits(&self, code: &[u8], parts: &[&[u8]]) -> bool {
        let right = self.code(parts);
        code.len() == right.len() && right.iter().zip(code).fold(0, |d, (a, b)| d | (a ^ b)) == 0
    }

    /// The key of this user for a cache in the directory `holder`, the same as long as the process runs. An error says why there is none.
    pub fn mine(holder: &Path) -> io::Result<Key> {
        static KNOWN: Mutex<Vec<(PathBuf, Result<Key, String>)>> = Mutex::new(Vec::new());
        let mut known = KNOWN.lock().unwrap_or_else(PoisonError::into_inner);
        let found = match known.iter().find(|(h, _)| h == holder) {
            Some((_, found)) => found.clone(),
            None => {
                let found = match std::env::var_os(KEY_VAR).filter(|v| !v.is_empty()) {
                    Some(text) => of_text(text.as_encoded_bytes()),
                    None => file().and_then(|f| of_file(&f, holder)),
                };
                known.push((holder.to_path_buf(), found.clone()));
                found
            }
        };
        found.map_err(io::Error::other)
    }
}

fn of_text(text: &[u8]) -> Result<Key, String> {
    if text.len() < FEWEST {
        return Err(format!("{KEY_VAR} has {} characters; a key has {FEWEST} or more, as `openssl rand -hex 32` makes them", text.len()));
    }
    Ok(Key::new(&sha256(text)))
}

/// Where programs keep what they remember, below a home.
const STATE: &str = if cfg!(target_os = "macos") {
    "Library/Application Support"
} else if cfg!(windows) {
    "AppData/Local"
} else {
    ".local/state"
};
/// The directory for the key there. On Windows `vow` has the programs of the installer, which others may read.
const NAME: &str = if cfg!(windows) { "vow-key" } else { "vow" };

/// Where the key of this user is, in the place for what programs remember on this system.
fn file() -> Result<PathBuf, String> {
    if !cfg!(any(unix, windows)) {
        return Err(format!("vow keeps no key in a file on this system; {KEY_VAR} can have one"));
    }
    let named = |var: &str| std::env::var_os(var).map(PathBuf::from).filter(|p| p.is_absolute());
    let usual = || if cfg!(windows) { named("LOCALAPPDATA") } else { Some(named("HOME")?.join(STATE)) };
    let state = named("XDG_STATE_HOME").or_else(usual);
    state.map(|s| s.join(NAME).join("key")).ok_or_else(|| format!("no home directory is set to keep a key in, and no {KEY_VAR}"))
}

fn of_file(path: &Path, holder: &Path) -> Result<Key, String> {
    let about = |e: io::Error| format!("no key at {}: {e}; {KEY_VAR} can have one", path.display());
    let (dir, there) = real(path.parent().unwrap_or(path)).map_err(about)?;
    can_be_told(holder)?;
    not_of_the_program(&dir, &there, holder, home).map_err(about)?;
    let path = dir.join("key");
    if let Some(secret) = private(&dir, &there).and_then(|()| read(&path)).map_err(about)? {
        return Ok(Key::new(&secret));
    }
    make(&dir, &path).map_err(about)?;
    // It may be the one of another process that was here first.
    read(&path).map_err(about)?.map(|secret| Key::new(&secret)).ok_or_else(|| about(io::ErrorKind::NotFound.into()))
}

/// The directory `path` without links, and the part of it that is there.
fn real(path: &Path) -> io::Result<(PathBuf, PathBuf)> {
    let (mut at, mut missing) = (path, Vec::new());
    loop {
        match fs::canonicalize(at) {
            Ok(there) => return Ok((missing.iter().rev().fold(there.clone(), |p, name| p.join(name)), there)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                // `..` behind something that is not there has no name.
                let (Some(name), Some(above)) = (at.file_name(), at.parent()) else { return Err(e) };
                missing.push(name);
                at = above;
            }
            Err(e) => return Err(e),
        }
    }
}

/// An error that is not about the key: the directories of the program have no numbers by which the system knows them.
fn can_be_told(holder: &Path) -> Result<(), String> {
    for dir in [holder, Path::new(".")] {
        if let Err(e) = identity(dir) {
            let dir = std::path::absolute(dir).unwrap_or_else(|_| dir.to_path_buf());
            return Err(format!("nobody can say whether a key came with the program in {}: {e}; {KEY_VAR} can have one", dir.display()));
        }
    }
    Ok(())
}

/// An error when the directory `dir` of a key could have come with a program: when it is below the one that holds the cache, below the one
/// that `vow` runs in, or in a package. Files that were unpacked belong to who unpacked them, so their owner and mode say nothing. The
/// place in the user's `home` counts always, so a program can be in the home itself, and a container can work in `/`. This is not
/// about `$HOME`, which may be set to where the program is.
fn not_of_the_program(dir: &Path, there: &Path, holder: &Path, home: impl FnOnce() -> Option<PathBuf>) -> io::Result<()> {
    let program = [identity(holder)?, identity(Path::new("."))?];
    let with =
        there.ancestors().find(|at| fs::symlink_metadata(at.join("vow.pkg")).is_ok() || identity(at).is_ok_and(|i| program.contains(&i)));
    let Some(with) = with else { return Ok(()) };
    if home().and_then(|h| real(&h.join(STATE).join(NAME)).ok()).is_some_and(|(usual, _)| usual == dir) {
        return Ok(());
    }
    Err(io::Error::other(format!("it is in {}, so it can have come with the program", with.display())))
}

/// What names a file on this computer: its disk and its number there.
#[cfg(unix)]
fn identity(path: &Path) -> io::Result<(u64, u64)> {
    let m = fs::metadata(path)?;
    Ok((std::os::unix::fs::MetadataExt::dev(&m), std::os::unix::fs::MetadataExt::ino(&m)))
}

/// Nobody can say, so no key in a file is believed.
#[cfg(not(any(unix, windows)))]
fn identity(_: &Path) -> io::Result<(u64, u64)> {
    Err(io::ErrorKind::Unsupported.into())
}

/// The home of the user that this process acts for, as the system has it in its list of users. `None` if it is not there.
#[cfg(any(target_os = "linux", target_os = "macos", target_os = "freebsd"))]
fn home() -> Option<PathBuf> {
    use std::ffi::{c_char, c_int, CStr, OsStr};
    use std::os::unix::ffi::OsStrExt;
    /// `struct passwd` of glibc, musl, macOS and FreeBSD.
    #[repr(C)]
    struct Passwd {
        name: *const c_char,
        password: *const c_char,
        uid: u32,
        gid: u32,
        #[cfg(any(target_os = "macos", target_os = "freebsd"))]
        change: i64,
        #[cfg(any(target_os = "macos", target_os = "freebsd"))]
        class: *const c_char,
        gecos: *const c_char,
        dir: *const c_char,
        shell: *const c_char,
        #[cfg(any(target_os = "macos", target_os = "freebsd"))]
        expire: i64,
        #[cfg(target_os = "freebsd")]
        fields: c_int,
    }
    extern "C" {
        fn getpwuid_r(uid: u32, to: *mut Passwd, texts: *mut c_char, size: usize, found: *mut *mut Passwd) -> c_int;
    }
    let mut texts: Vec<c_char> = vec![0; 1 << 10];
    while texts.len() <= 1 << 20 {
        let mut to = std::mem::MaybeUninit::<Passwd>::uninit();
        let mut found = std::ptr::null_mut();
        // SAFETY: `to` has the layout of these systems, `texts` has the size that is said, and both live as long as `found` is used.
        let error = unsafe { getpwuid_r(user(), to.as_mut_ptr(), texts.as_mut_ptr(), texts.len(), &mut found) };
        if error == 0 {
            // SAFETY: `found` is null or `to`, which is filled then, and `dir` is null or a text in `texts`.
            let dir = unsafe { found.as_ref().filter(|p| !p.dir.is_null()).map(|p| CStr::from_ptr(p.dir)) }?;
            return Some(PathBuf::from(OsStr::from_bytes(dir.to_bytes()))).filter(|d| d.is_absolute());
        }
        // `ERANGE`: there is not enough room for the texts.
        if error != 34 {
            return None;
        }
        texts.resize(texts.len() * 4, 0);
    }
    None
}

#[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "freebsd", windows)))]
fn home() -> Option<PathBuf> {
    None
}

/// Makes the directory `dir` for the key, of which `there` is there already, for the user alone. Not in one of another user: with
/// `sudo` and the home of who called it, root would own the key of that user, who had none then.
fn private(dir: &Path, there: &Path) -> io::Result<()> {
    #[cfg(unix)]
    if std::os::unix::fs::MetadataExt::uid(&fs::metadata(there)?) != user() {
        return Err(io::Error::other(format!("{} belongs to another user", there.display())));
    }
    #[cfg(windows)]
    if windows::is_of_another(there)? {
        return Err(io::Error::other(format!("{} belongs to another user", there.display())));
    }
    #[cfg(not(any(unix, windows)))]
    let _ = there;
    fs::create_dir_all(dir.parent().unwrap_or(dir))?;
    #[cfg(windows)]
    {
        match windows::create_dir(dir) {
            Err(e) if e.kind() != io::ErrorKind::AlreadyExists => return Err(e),
            _ => {}
        }
        if !windows::is_mine_alone(&windows::directory(dir)?)? {
            return Err(io::Error::other(format!("{} is not for its user alone", dir.display())));
        }
    }
    shelf::private(dir)
}

/// The key in the file `path`, if it is there. An error when it is no key, or not of this user alone.
fn read(path: &Path) -> io::Result<Option<[u8; SIZE]>> {
    let refuse = |why: &str| Err(io::Error::other(format!("{why}; when it is deleted, the next run makes another")));
    let (file, found) = match shelf::regular(path, File::options().read(true)) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(_) if fs::symlink_metadata(path).is_ok_and(|m| !m.is_file()) => return refuse("this is no key"),
        opened => opened?,
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if found.uid() != user() || found.mode() & 0o077 != 0 {
            return refuse("it is not for its user alone");
        }
    }
    #[cfg(windows)]
    if !windows::is_mine_alone(&file)? {
        return refuse("it is not for its user alone");
    }
    let mut secret = Vec::with_capacity(SIZE + 1);
    file.take(SIZE as u64 + 1).read_to_end(&mut secret)?;
    match secret.try_into() {
        Ok(secret) if found.len() == SIZE as u64 => Ok(Some(secret)),
        _ => refuse("this is no key"),
    }
}

/// Makes a key as `path` in `dir`, unless there is one by now.
fn make(dir: &Path, path: &Path) -> io::Result<()> {
    let secret = random()?;
    // Not the number of the process: two containers with one home can have the same.
    let new = dir.join(format!(".new-{}", hex(&random()?)));
    #[cfg(unix)]
    let file = std::os::unix::fs::OpenOptionsExt::mode(File::options().write(true).create_new(true), 0o600).open(&new);
    #[cfg(windows)]
    let file = windows::create(&new);
    #[cfg(not(any(unix, windows)))]
    let file = File::options().write(true).create_new(true).open(&new);
    let written = file.and_then(|mut f| f.write_all(&secret).and_then(|()| f.sync_all()));
    // Not `rename`: that would replace the key of a process that was faster, which has written entries with it.
    let made = written.and_then(|()| match fs::hard_link(&new, path) {
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => Ok(()),
        // Some file systems have no links. There, two processes that both make the first key can replace each other's: what one of them
        // wrote then counts for nothing later, and is written again.
        Err(_) => fs::rename(&new, path),
        Ok(()) => Ok(()),
    });
    let _ = fs::remove_file(&new);
    made
}

/// Numbers of the system that nobody can guess.
fn random() -> io::Result<[u8; SIZE]> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileTypeExt;
        let mut source = File::open("/dev/urandom")?;
        if !source.metadata()?.file_type().is_char_device() {
            return Err(io::Error::other("/dev/urandom is a file"));
        }
        let mut secret = [0; SIZE];
        source.read_exact(&mut secret)?;
        Ok(secret)
    }
    #[cfg(windows)]
    {
        let mut secret = [0; SIZE];
        windows::random(&mut secret)?;
        Ok(secret)
    }
    #[cfg(not(any(unix, windows)))]
    Err(io::Error::other("vow makes none on this system"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The first test cases of RFC 4231, whose keys are shorter: behind them are zeros.
    #[test]
    fn the_codes_are_those_of_the_standard() {
        let cases: [(&[u8], &[u8], &str); 3] = [
            (&[0x0b; 20], b"Hi There", "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"),
            (b"Jefe", b"what do ya want for nothing?", "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"),
            (&[0xaa; 20], &[0xdd; 50], "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"),
        ];
        for (key, data, code) in cases {
            let mut secret = [0; SIZE];
            secret[..key.len()].copy_from_slice(key);
            let key = Key::new(&secret);
            assert_eq!(hex(&key.code(&[data])), code);
            assert_eq!(hex(&key.code(&[&data[..3], &[], &data[3..]])), code);
            let right = key.code(&[data]);
            assert!(key.fits(&right, &[data]) && !key.fits(&right[1..], &[data]) && !key.fits(&[], &[data]));
            for i in 0..right.len() {
                let mut other = right;
                other[i] ^= 0x80;
                assert!(!key.fits(&other, &[data]), "{i}");
            }
        }
        assert_eq!(format!("{:?}", Key::new(&[7; SIZE])), "Key(..)");
    }

    struct Dir(PathBuf);

    impl Dir {
        fn new(tag: &str) -> Dir {
            let d = std::env::temp_dir().join(format!("vow-key-{tag}-{}", std::process::id()));
            let _ = fs::remove_dir_all(&d);
            fs::create_dir(&d).expect("mkdir");
            Dir(fs::canonicalize(&d).expect("is there"))
        }
    }

    impl Drop for Dir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    /// The home that counts is the one that the system says, and only the usual place in it.
    #[test]
    fn a_key_with_the_program_counts_only_in_the_home_of_the_system() {
        let d = Dir::new("home");
        let (home, usual) = (d.0.clone(), d.0.join(STATE).join(NAME));
        let refused = |state: &Path, holder: &Path, system: Option<&Path>| {
            let (dir, there) = real(state).expect("a place");
            not_of_the_program(&dir, &there, holder, || system.map(Path::to_path_buf)).map_err(|e| e.to_string()).err()
        };
        let says = Some(format!("it is in {}, so it can have come with the program", home.display()));
        for made in [false, true] {
            if made {
                fs::create_dir_all(&usual).expect("mkdir");
            }
            // A program in the home itself, and one in `/`.
            assert_eq!(refused(&usual, &home, Some(&home)), None);
            assert_eq!(refused(&usual, Path::new("/"), Some(&home)), None);
            // `$HOME` is the directory of the program, and the system does not say so.
            assert_eq!(refused(&usual, &home, None), says);
            assert_eq!(refused(&usual, &home, Some(Path::new("/nowhere"))), says);
            // Another place in the home, for one of `XDG_STATE_HOME`.
            assert_eq!(refused(&home.join(".state/vow"), &home, Some(&home)), says);
        }
        // The program is beside it: nobody asks where the home is.
        fs::create_dir(home.join("program")).expect("mkdir");
        let (dir, there) = real(&home.join(".state/vow")).expect("a place");
        assert!(not_of_the_program(&dir, &there, &home.join("program"), || panic!("asked")).is_ok());
        // A link into the program.
        #[cfg(unix)]
        std::os::unix::fs::symlink(home.join("program"), home.join("state")).expect("link");
        #[cfg(windows)]
        assert!(std::process::Command::new("cmd")
            .args(["/c", "mklink", "/J", "state", "program"])
            .current_dir(std::env::temp_dir().join(home.file_name().expect("a name")))
            .status()
            .expect("cmd")
            .success());
        assert!(refused(&home.join("state/vow"), &home.join("program"), Some(&home)).is_some());
        // In a package, wherever the cache is.
        fs::write(home.join("program/vow.pkg"), "").expect("write");
        assert!(refused(&home.join("program/deep/state/vow"), Path::new("/"), Some(&home)).is_some());
    }

    #[cfg(any(target_os = "linux", target_os = "macos", target_os = "freebsd"))]
    #[test]
    fn the_home_is_that_of_the_list_of_users() {
        // A shell asks the list for `~name`.
        let out = std::process::Command::new("sh").args(["-c", "eval echo ~$(id -un)"]).output().expect("a shell");
        let said = String::from_utf8(out.stdout).expect("a path");
        assert_eq!(home().as_deref(), Some(Path::new(said.trim_end())));
    }

    #[test]
    fn no_key_is_made_in_a_directory_of_another_user() {
        #[cfg(unix)]
        if user() == 0 {
            return;
        }
        let of = if cfg!(windows) { "C:\\Windows" } else { "/" };
        let e = private(&Path::new(of).join("vow-none/state/vow"), Path::new(of)).expect_err("not of this user");
        assert_eq!(e.to_string(), format!("{of} belongs to another user"));
    }
}
