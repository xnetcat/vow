//! Writing output files.

#[cfg(not(target_arch = "wasm32"))]
use std::io::Write;
use std::path::Path;

/// There is nowhere to write to in a browser.
#[cfg(target_arch = "wasm32")]
pub fn write_file(_path: &Path, _bytes: &[u8], _mode: u32) -> std::io::Result<()> {
    Err(std::io::ErrorKind::Unsupported.into())
}

/// Writes `bytes` to a temporary file next to `path` and renames it into place, so that
/// a failed write never leaves a partial output. When `path` exists and is not a
/// regular file (a device such as `/dev/null`, or a pipe), writes to it directly.
///
/// For what a command makes, whose permissions are `mode`. A file that a user wrote gets its new text by [`rewrite`](crate::replace::rewrite).
#[cfg(not(target_arch = "wasm32"))]
pub fn write_file(path: &Path, bytes: &[u8], mode: u32) -> std::io::Result<()> {
    if std::fs::metadata(path).is_ok_and(|m| !m.is_file() && !m.is_dir()) {
        let mut f = std::fs::OpenOptions::new().write(true).truncate(true).open(path)?;
        return f.write_all(bytes);
    }
    let tmp = beside(path)?;
    let r = (|| {
        let mut f = with_mode(std::fs::OpenOptions::new().write(true).create_new(true), mode).open(&tmp)?;
        without_signal(|| f.write_all(bytes))?;
        f.sync_all()?;
        drop(f);
        set_mode(&tmp, mode)?;
        std::fs::rename(&tmp, path)
    })();
    if r.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    r
}

/// Whether [`write_file`] may put a file in the place of `path`, which is one.
#[cfg(not(target_arch = "wasm32"))]
pub fn can_replace(path: &Path) -> bool {
    beside(path).and_then(|tmp| std::fs::File::create_new(&tmp).and_then(|_| std::fs::remove_file(tmp))).is_ok()
}

/// The file, without links in its path, that a command may write for the source `path`, as the user named it: this user has the right to. A link may lead to another file of
/// the project, and not out of it: what is there belongs to somebody else.
///
/// The project is the package of `path`, by the directories in its name. One that is itself in a package, or reached through a link in
/// one, has to be in all of them. Without a package it is the directory of the file, which is in the working directory when its name says so.
///
/// `link/../a.vow` is next to what the link leads to for the system, and next to the link for a reader. The file has to be in the projects of
/// both.
#[cfg(not(target_arch = "wasm32"))]
pub fn to_rewrite(path: &Path) -> std::io::Result<std::path::PathBuf> {
    use crate::disk::canonicalize;
    use std::path::Component;
    let whole = canonicalize(path)?;
    let here = canonicalize(std::env::current_dir()?)?;
    let (mut found, mut read) = (here.clone(), here.clone());
    for c in path.components() {
        match c {
            Component::ParentDir => {
                found = canonicalize(&found)?;
                found.pop();
                read.pop();
            }
            Component::CurDir => {}
            c => {
                found.push(c);
                read.push(c);
            }
        }
    }
    let mut homes: Vec<&Path> = Vec::new();
    for named in [&found, &read] {
        let before = homes.len();
        homes.extend(named.ancestors().skip(1).filter(|d| crate::load::is_package(d)));
        if homes.len() == before {
            homes.extend(named.parent());
            // The directory of the file can be a link, too.
            homes.extend(named.starts_with(&here).then_some(&*here));
        }
    }
    for home in homes {
        // One that is only in the name has no file in it.
        let home = canonicalize(home).unwrap_or_else(|_| home.to_path_buf());
        if !whole.starts_with(&home) {
            let why = format!("it leads to {}, which is not in {}; name that file to change it", whole.display(), home.display());
            return Err(std::io::Error::new(std::io::ErrorKind::PermissionDenied, why));
        }
    }
    // One that is read-only is meant to stay as it is, though its directory would let it be replaced.
    std::fs::OpenOptions::new().append(true).open(&whole)?;
    Ok(whole)
}

/// Whether a command may write to `path`, which nobody named: it is what the command writes to without `-o`. A link there is one that the
/// project can have, and leads wherever that wants.
#[cfg(not(target_arch = "wasm32"))]
pub fn own_place(path: &Path) -> Result<(), String> {
    match path.symlink_metadata() {
        Ok(m) if m.is_symlink() => Err(format!("{} is a link; choose where to write with -o", path.display())),
        _ => Ok(()),
    }
}

/// The name of the temporary file for `path`.
#[cfg(not(target_arch = "wasm32"))]
fn beside(path: &Path) -> std::io::Result<std::path::PathBuf> {
    let dir = path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let name = path.file_name().ok_or_else(|| std::io::Error::other("output path has no file name"))?;
    Ok(dir.join(format!(".{}.{}.tmp", name.to_string_lossy(), std::process::id())))
}

/// The permissions of a file, as [`write_file`] takes them. Windows has other ones, which a new file gets from its
/// directory. There a mode says only whether the owner may write a file, and nothing about a directory.
#[cfg(unix)]
mod modes {
    use std::fs::{DirBuilder, Metadata, OpenOptions, Permissions};
    use std::io::{Read, Result};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};
    use std::path::{Path, PathBuf};
    use std::sync::{Mutex, PoisonError};

    /// Does `run`, in which a file that would get larger than the user allows (`ulimit -f`) is an error of the call that writes it. The signal
    /// for that, `SIGXFSZ`, would end the program, and what it has not finished would stay. It is what it was afterwards, also for programs
    /// that this one starts.
    pub fn without_signal<T>(run: impl FnOnce() -> T) -> T {
        extern "C" {
            fn signal(number: i32, action: usize) -> usize;
        }
        const SIGXFSZ: i32 = 25;
        const IGNORE: usize = 1;
        const NO_SUCH: usize = usize::MAX;
        /// How many threads are in here, and what the signal did before the first.
        static INSIDE: Mutex<(usize, usize)> = Mutex::new((0, 0));
        struct Inside;
        impl Drop for Inside {
            fn drop(&mut self) {
                let mut inside = INSIDE.lock().unwrap_or_else(PoisonError::into_inner);
                inside.0 -= 1;
                if inside.0 == 0 && inside.1 != NO_SUCH {
                    // SAFETY: the action is the one that the signal had.
                    unsafe { signal(SIGXFSZ, inside.1) };
                }
            }
        }
        let mut inside = INSIDE.lock().unwrap_or_else(PoisonError::into_inner);
        if inside.0 == 0 {
            // SAFETY: ignoring a signal runs no code.
            inside.1 = unsafe { signal(SIGXFSZ, IGNORE) };
        }
        inside.0 += 1;
        drop(inside);
        let _inside = Inside;
        run()
    }

    /// All of a path, for a file that [`path_of`] reads on the same system.
    pub fn bytes_of(path: &Path) -> Vec<u8> {
        path.as_os_str().as_bytes().to_vec()
    }

    pub fn path_of(bytes: &[u8]) -> PathBuf {
        std::ffi::OsStr::from_bytes(bytes).into()
    }

    /// Whether [`write_file`](super::write_file) with this mode leaves such a file.
    pub fn has_mode(m: &Metadata, mode: u32) -> bool {
        m.permissions().mode() & 0o7777 == mode
    }

    /// The file `path` counts as written now.
    pub fn renew(path: &Path) -> Result<()> {
        std::fs::File::open(path)?.set_modified(std::time::SystemTime::now())
    }

    pub fn with_mode(options: &mut OpenOptions, mode: u32) -> &mut OpenOptions {
        options.mode(mode)
    }

    pub fn set_mode(path: &Path, mode: u32) -> Result<()> {
        std::fs::set_permissions(path, Permissions::from_mode(mode))
    }

    pub fn mode_of(path: &Path) -> Result<u32> {
        Ok(std::fs::metadata(path)?.permissions().mode() & 0o7777)
    }

    /// Bytes that nobody can know before.
    pub fn random() -> Result<[u8; 16]> {
        let mut out = [0; 16];
        std::fs::File::open("/dev/urandom")?.read_exact(&mut out)?;
        Ok(out)
    }

    /// The number that tells a file from another one that was moved to its place.
    pub fn number_of(m: &Metadata) -> u64 {
        m.ino()
    }

    /// Makes a directory that nobody else can look into.
    pub fn private_dir(path: &Path) -> Result<()> {
        DirBuilder::new().mode(0o700).create(path)
    }

    /// Whether `a` and `b` name the same file, through any path, symlink or hard link.
    pub fn same_file(a: &Path, b: &Path) -> bool {
        match (std::fs::metadata(a), std::fs::metadata(b)) {
            (Ok(x), Ok(y)) => x.dev() == y.dev() && x.ino() == y.ino(),
            _ => false,
        }
    }
}

#[cfg(windows)]
mod modes {
    use std::fs::{File, Metadata, OpenOptions};
    use std::hash::{BuildHasher, RandomState};
    use std::io::Result;
    use std::os::windows::ffi::{OsStrExt, OsStringExt};
    use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
    use std::os::windows::io::AsRawHandle;
    use std::path::{Path, PathBuf};

    /// Nothing here ends a program that writes too much.
    pub fn without_signal<T>(run: impl FnOnce() -> T) -> T {
        run()
    }

    /// All of a path, for a file that [`path_of`] reads on the same system.
    pub fn bytes_of(path: &Path) -> Vec<u8> {
        path.as_os_str().encode_wide().flat_map(u16::to_le_bytes).collect()
    }

    pub fn path_of(bytes: &[u8]) -> PathBuf {
        let units: Vec<u16> = bytes.as_chunks().0.iter().map(|b| u16::from_le_bytes(*b)).collect();
        std::ffi::OsString::from_wide(&units).into()
    }

    /// Whether [`write_file`](super::write_file) with this mode leaves such a file.
    pub fn has_mode(m: &Metadata, mode: u32) -> bool {
        m.permissions().readonly() == (mode & 0o200 == 0)
    }

    /// The file `path` counts as written now. Only its attributes are written: FILE_WRITE_ATTRIBUTES.
    pub fn renew(path: &Path) -> Result<()> {
        OpenOptions::new().access_mode(0x100).open(path)?.set_modified(std::time::SystemTime::now())
    }

    pub fn with_mode(options: &mut OpenOptions, mode: u32) -> &mut OpenOptions {
        // FILE_ATTRIBUTE_READONLY: whoever makes such a file can write it as long as it is open.
        options.attributes(u32::from(mode & 0o200 == 0))
    }

    pub fn set_mode(path: &Path, mode: u32) -> Result<()> {
        let m = std::fs::metadata(path)?;
        let mut permissions = m.permissions();
        if m.is_dir() || permissions.readonly() == (mode & 0o200 == 0) {
            return Ok(());
        }
        permissions.set_readonly(mode & 0o200 == 0);
        std::fs::set_permissions(path, permissions)
    }

    pub fn mode_of(path: &Path) -> Result<u32> {
        std::fs::metadata(path).map(|m| if m.permissions().readonly() { 0o444 } else { 0o644 })
    }

    /// Bytes that nobody can know before: the system chooses the keys of a `RandomState`.
    pub fn random() -> Result<[u8; 16]> {
        let keys = RandomState::new();
        let [a, b] = [0u8, 1].map(|n| keys.hash_one(n).to_le_bytes());
        Ok(std::array::from_fn(|i| if i < 8 { a[i] } else { b[i - 8] }))
    }

    /// The number of a file is known only for one that is open. When it was made tells it from others well enough.
    pub fn number_of(m: &Metadata) -> u64 {
        m.creation_time()
    }

    /// The directory for temporary files is the user's own, and what is made there is, too.
    pub fn private_dir(path: &Path) -> Result<()> {
        std::fs::create_dir(path)
    }

    /// Whether `a` and `b` name the same file, through any path, symlink or hard link.
    pub fn same_file(a: &Path, b: &Path) -> bool {
        /// `BY_HANDLE_FILE_INFORMATION`: the volume is word 7, the number of the file words 11 and 12.
        type Information = [u32; 13];
        #[link(name = "kernel32")]
        extern "system" {
            fn GetFileInformationByHandle(file: *mut std::ffi::c_void, information: *mut Information) -> i32;
        }
        let identity = |path: &Path| {
            let file = File::open(path).ok()?;
            let mut i: Information = [0; 13];
            // SAFETY: the handle is open, and the call writes 52 bytes, which `i` has.
            let known = unsafe { GetFileInformationByHandle(file.as_raw_handle(), &mut i) };
            // The file stays open until both are known, so that its number is not given to another one.
            (known != 0).then_some((file, [i[7], i[11], i[12]]))
        };
        match (identity(a), identity(b)) {
            (Some((_x, x)), Some((_y, y))) => x == y,
            _ => false,
        }
    }
}

#[cfg(any(unix, windows))]
pub use modes::{
    bytes_of, has_mode, mode_of, number_of, path_of, private_dir, random, renew, same_file, set_mode, with_mode, without_signal,
};
