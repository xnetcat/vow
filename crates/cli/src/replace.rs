//! A new content for a file that a user has. Who may read and write the file stays the same, and an interruption at any time loses nothing.
//!
//! The content goes into a new file beside the old one, which then takes the name in one step. Before anything is in it, it has the owner, the group,
//! the access list, the attributes and the permissions of the old one. If this user cannot give it one of them, the old file is written over instead,
//! and if that would lose something, too, the file stays as it is. `apps/posix/replace.vow` does the same for the tools in Vow.

use std::io::{Error, Result};
use std::path::{Path, PathBuf};

/// The new content of the file `path`, complete and on the disk, but not in its place yet. Dropped, it goes away.
pub struct Ready {
    path: PathBuf,
    temp: Temp,
    #[cfg(unix)]
    old: rights::Stamp,
    /// The content again, when the old file has to be written over.
    #[cfg(unix)]
    over: Option<Vec<u8>>,
}

/// A temporary file, or the place for one.
struct Temp {
    path: PathBuf,
    /// The directory that was made for it.
    dir: Option<PathBuf>,
    /// Whether it stays.
    stays: bool,
}

impl Drop for Temp {
    fn drop(&mut self) {
        if !self.stays {
            let _ = std::fs::remove_file(&self.path);
        }
        if let Some(dir) = &self.dir {
            let _ = std::fs::remove_dir(dir);
        }
    }
}

/// Puts `bytes` in the place of what is in the file `path`, which is there and is no link. `before`: what was read from it; if something else is in
/// it now, somebody changed it, and nothing is done.
pub fn rewrite(path: &Path, before: &[u8], bytes: &[u8]) -> Result<()> {
    Ready::new(path, before, bytes)?.place().map_err(|e| e.error)
}

/// Why a new content did not get to its place.
#[derive(Debug)]
pub struct Unplaced {
    pub error: Error,
    /// The old file was being written over, and is incomplete now. The error says so, and where the whole new content is.
    pub begun: bool,
}

impl From<Error> for Unplaced {
    fn from(error: Error) -> Unplaced {
        Unplaced { error, begun: false }
    }
}

/// Makes the file `path`, which is not there, with these bytes and the permissions 0644. It takes its name when it is complete.
pub fn create(path: &Path, bytes: &[u8]) -> Result<()> {
    if !path.symlink_metadata().is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound) {
        return Err(changed());
    }
    let mut temp = Temp { path: name_in(dir_of(path))?, dir: None, stays: false };
    fill(&temp.path, bytes, 0o644)?;
    // A second name does not take the place of a file that came to be there in the meantime, as a rename would.
    match std::fs::hard_link(&temp.path, path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => Err(changed()),
        Err(e) if has_no_links(&e) => {
            std::fs::rename(&temp.path, path)?;
            temp.stays = true;
            Ok(())
        }
        Err(e) => Err(e),
    }
}

/// Whether this error of `hard_link` says that the file system has none. Linux says 1 or 95 then, macOS 45 or 102, Windows 1 or 50.
fn has_no_links(e: &Error) -> bool {
    use std::io::ErrorKind::{PermissionDenied, Unsupported};
    matches!(e.kind(), PermissionDenied | Unsupported) || matches!(e.raw_os_error(), Some(1 | 45 | 50 | 95 | 102))
}

/// Makes the file `path` with these bytes and permissions. Nothing has this name.
fn fill(path: &Path, bytes: &[u8], mode: u32) -> Result<()> {
    use crate::files::{set_mode, with_mode, without_signal};
    use std::io::Write;
    let mut file = with_mode(std::fs::OpenOptions::new().write(true).create_new(true), mode).open(path)?;
    without_signal(|| file.write_all(bytes))?;
    file.sync_all()?;
    drop(file);
    set_mode(path, mode)
}

fn changed() -> Error {
    Error::other("it changed while it was looked at")
}

/// A name in `dir` that nobody can know before. After a kill the file is still there, so it says from whom it is.
fn name_in(dir: &Path) -> Result<PathBuf> {
    let name: String = crate::files::random()?[..8].iter().map(|b| format!("{b:02x}")).collect();
    Ok(dir.join(format!(".vow-{name}.tmp")))
}

fn dir_of(path: &Path) -> &Path {
    path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."))
}

#[cfg(not(unix))]
impl Ready {
    /// See [`rewrite`]. A new file gets the rights of its directory here, and those of one alone do not stay.
    pub fn new(path: &Path, before: &[u8], bytes: &[u8]) -> Result<Ready> {
        if std::fs::read(path)? != before {
            return Err(changed());
        }
        let temp = Temp { path: name_in(dir_of(path))?, dir: None, stays: false };
        fill(&temp.path, bytes, crate::files::mode_of(path)?)?;
        Ok(Ready { path: path.into(), temp })
    }

    pub fn place(mut self) -> std::result::Result<(), Unplaced> {
        std::fs::rename(&self.temp.path, &self.path)?;
        self.temp.stays = true;
        Ok(())
    }
}

#[cfg(unix)]
impl Ready {
    /// See [`rewrite`].
    pub fn new(path: &Path, before: &[u8], bytes: &[u8]) -> Result<Ready> {
        use rights::Stamp;
        use std::io::{Read, Write};
        let old = rights::open(path, false)?;
        let mut stamp = Stamp::of(&old.metadata()?);
        let mut now = Vec::with_capacity(before.len() + 1);
        (&old).take(before.len() as u64 + 1).read_to_end(&mut now)?;
        if now != before || !stamp.is_still(&Stamp::of(&path.symlink_metadata()?)) {
            return Err(changed());
        }
        drop(now);
        let (mut file, mut temp) = rights::fresh(dir_of(path))?;
        let over = !rights::take(&old, &file);
        if over {
            // What it got of them already is not for the content that it has for a while.
            drop(temp);
            (file, temp) = rights::fresh(dir_of(path))?;
            stamp = rights::may_write_over(path, &old, &stamp, &file)?;
        }
        crate::files::without_signal(|| {
            file.write_all(bytes)?;
            // Writing takes the bits for setuid and setgid away.
            if !over && !rights::take(&old, &file) {
                return Err(rights::not_kept());
            }
            file.sync_all()
        })?;
        if !stamp.is_still(&Stamp::of(&old.metadata()?)) {
            return Err(changed());
        }
        Ok(Ready { path: path.into(), temp, old: stamp, over: over.then(|| bytes.to_vec()) })
    }

    /// Puts it in its place, unless the file there is another one now or was changed.
    pub fn place(mut self) -> std::result::Result<(), Unplaced> {
        use std::io::Write;
        let same = |now: std::fs::Metadata| self.old.is_still(&rights::Stamp::of(&now));
        let Some(bytes) = &self.over else {
            if !self.path.symlink_metadata().is_ok_and(same) {
                return Err(changed().into());
            }
            std::fs::rename(&self.temp.path, &self.path)?;
            self.temp.stays = true;
            return Ok(());
        };
        let mut file = rights::open(&self.path, true)?;
        if !same(file.metadata()?) {
            return Err(changed().into());
        }
        let r = crate::files::without_signal(|| {
            file.set_len(0)?;
            file.write_all(bytes)?;
            rights::give_back(&file, &self.old)?;
            file.sync_all()
        });
        r.map_err(|e| {
            self.temp.stays = true;
            let whole = self.temp.path.display();
            Unplaced { error: Error::other(format!("{e}; it is incomplete now, and the whole new content is in {whole}")), begun: true }
        })
    }
}

/// What a new file has to have of an old one.
#[cfg(unix)]
mod rights {
    use super::{system, Error, Path, Result, Temp};
    use std::fs::{File, Metadata, OpenOptions, Permissions};
    use std::io::ErrorKind;
    use std::os::unix::fs::{fchown, MetadataExt, OpenOptionsExt, PermissionsExt};

    pub fn not_kept() -> Error {
        let why = "a new file could not have its owner, access rights and attributes, and it would lose them if it was written over";
        Error::new(ErrorKind::PermissionDenied, why)
    }

    /// Which file it is, and what it was when this was asked.
    #[derive(PartialEq)]
    pub struct Stamp {
        file: (u64, u64),
        mode: u32,
        owner: (u32, u32),
        size: u64,
        written: (i64, i64),
        names: u64,
        changed: (i64, i64),
    }

    impl Stamp {
        pub fn of(m: &Metadata) -> Stamp {
            Stamp {
                file: (m.dev(), m.ino()),
                mode: m.mode(),
                owner: (m.uid(), m.gid()),
                size: m.size(),
                written: (m.mtime(), m.mtime_nsec()),
                names: m.nlink(),
                changed: (m.ctime(), m.ctime_nsec()),
            }
        }

        fn is_unwritten(&self, now: &Stamp) -> bool {
            let part = |s: &Stamp| (s.file, s.mode, s.owner, s.size, s.written);
            part(self) == part(now)
        }

        /// Whether nobody changed the file until `now`. Of one with several names the last two do not count: they change when another of its names
        /// gets a new file.
        pub fn is_still(&self, now: &Stamp) -> bool {
            self == now || self.names > 1 && self.is_unwritten(now)
        }
    }

    /// Opens a regular file to read or to write it. A pipe is not waited for.
    pub fn open(path: &Path, write: bool) -> Result<File> {
        let file = OpenOptions::new().read(!write).write(write).custom_flags(system::NONBLOCK).open(path)?;
        if !file.metadata()?.is_file() {
            return Err(Error::other("it is not a regular file"));
        }
        Ok(file)
    }

    /// An empty file in `dir` for this user alone.
    pub fn fresh(dir: &Path) -> Result<(File, Temp)> {
        let make = |path: &Path| OpenOptions::new().write(true).create_new(true).mode(0o600).open(path);
        let path = super::name_in(dir)?;
        let file = make(&path)?;
        let temp = Temp { path, dir: None, stays: false };
        if system::is_private(&file) {
            return Ok((file, temp));
        }
        // The directory lets others read what is made in it. Who has opened the file by now can read it for as long as they like, so it gets no
        // content. One in a directory of its own, without such a list, is for nobody else from the start.
        drop(temp);
        let own = super::name_in(dir)?;
        crate::files::private_dir(&own)?;
        let path = own.join("new");
        let mut temp = Temp { path: path.clone(), dir: Some(own.clone()), stays: true };
        system::take_list(None, &File::open(&own)?)?;
        let file = make(&path)?;
        temp.stays = false;
        if system::is_private(&file) {
            Ok((file, temp))
        } else {
            Err(not_kept())
        }
    }

    /// Gives the file `new`, which is for this user alone, what `old` has. In this order nobody can do more with it at any time than with the old
    /// one. Whether it has all of it.
    pub fn take(old: &File, new: &File) -> bool {
        let all = || -> Result<bool> {
            let (was, now) = (old.metadata()?, new.metadata()?);
            let owner = |m: &Metadata| (m.uid(), m.gid());
            if owner(&was) != owner(&now) {
                fchown(new, Some(was.uid()), Some(was.gid()))?;
            }
            system::take_list(Some(old), new)?;
            if take_attributes(old, new).is_err() {
                // Its list may let nobody write, which is needed for that: then it has none for a while.
                new.set_permissions(Permissions::from_mode(0o600))?;
                take_attributes(old, new)?;
                system::take_list(Some(old), new)?;
            }
            new.set_permissions(Permissions::from_mode(was.mode() & 0o7777))?;
            // Some systems say yes and leave a bit out.
            let now = new.metadata()?;
            Ok(owner(&was) == owner(&now) && was.mode() == now.mode())
        };
        all().unwrap_or(false)
    }

    /// Gives `new` the extended attributes of `old`, such as the label of SELinux.
    fn take_attributes(old: &File, new: &File) -> Result<()> {
        // Checksums that the system makes of the content, which program made the file, and the access list, which `take_list` copies.
        const OWN: [&[u8]; 4] = [b"security.ima", b"security.evm", b"com.apple.provenance", b"system.posix_acl_access"];
        for name in system::attributes(old)? {
            if OWN.contains(&name.as_bytes()) {
                continue;
            }
            let value = system::attribute(old, &name)?;
            if system::attribute(new, &name).ok().as_ref() != Some(&value) {
                system::set_attribute(new, &name, &value)?;
            }
        }
        Ok(())
    }

    /// Whether the open file `old` can be written over at `path` and stays what it is then: its stamp, or an error. `temp` gets the content first.
    pub fn may_write_over(path: &Path, old: &File, stamp: &Stamp, temp: &File) -> Result<Stamp> {
        let file = open(path, true).map_err(|_| not_kept())?;
        if !stamp.is_still(&Stamp::of(&file.metadata()?)) {
            return Err(super::changed());
        }
        // The system takes these rights of a program away when somebody writes to it, and only its owner can give them back.
        let special = stamp.mode & 0o4000 != 0 || stamp.mode & 0o2010 == 0o2010;
        if special && fchown(temp, Some(stamp.owner.0), Some(stamp.owner.1)).is_err()
            || system::attribute(old, c"security.capability").is_ok()
        {
            return Err(not_kept());
        }
        // Some file systems copy a file when it is opened to be written, which changes the time of the last change.
        let now = Stamp::of(&old.metadata()?);
        if stamp.is_unwritten(&now) {
            Ok(now)
        } else {
            Err(super::changed())
        }
    }

    /// The permissions that a file had before it was written over.
    pub fn give_back(file: &File, old: &Stamp) -> Result<()> {
        if file.metadata()?.mode() != old.mode {
            file.set_permissions(Permissions::from_mode(old.mode & 0o7777))?;
        }
        Ok(())
    }
}

#[cfg(target_os = "freebsd")]
#[path = "replace/freebsd.rs"]
mod system;

/// The calls that `std` has not, on Linux. The access list is an extended attribute there.
#[cfg(all(unix, not(any(target_os = "macos", target_os = "freebsd"))))]
mod system {
    use super::{Error, Result};
    use std::ffi::{c_char, c_int, c_void, CStr, CString};
    use std::fs::File;
    use std::os::fd::AsRawFd;

    extern "C" {
        fn flistxattr(file: c_int, names: *mut c_char, size: usize) -> isize;
        fn fgetxattr(file: c_int, name: *const c_char, value: *mut c_void, size: usize) -> isize;
        fn fsetxattr(file: c_int, name: *const c_char, value: *const c_void, size: usize, flags: c_int) -> c_int;
        fn fremovexattr(file: c_int, name: *const c_char) -> c_int;
    }

    pub const NONBLOCK: i32 = 0o4000;
    const NO_ATTRIBUTE: i32 = 61;
    const UNSUPPORTED: i32 = 95;
    /// Linux gives no more than that.
    const MOST: usize = 65536;
    const LIST: &CStr = c"system.posix_acl_access";

    fn is(e: &Error, codes: &[i32]) -> bool {
        e.raw_os_error().is_some_and(|c| codes.contains(&c))
    }

    /// What a call wrote into `buffer`.
    pub fn taken(buffer: Vec<u8>, count: isize) -> Result<Vec<u8>> {
        let count = usize::try_from(count).map_err(|_| Error::last_os_error())?;
        Ok(buffer[..count].to_vec())
    }

    pub fn attributes(file: &File) -> Result<Vec<CString>> {
        let mut b = vec![0u8; MOST];
        // SAFETY: the call writes at most as many bytes as `b` has.
        let n = unsafe { flistxattr(file.as_raw_fd(), b.as_mut_ptr().cast(), b.len()) };
        match taken(b, n) {
            Err(e) if is(&e, &[UNSUPPORTED]) => Ok(Vec::new()),
            names => {
                Ok(names?.split_inclusive(|b| *b == 0).filter_map(|n| CStr::from_bytes_with_nul(n).ok()).map(CStr::to_owned).collect())
            }
        }
    }

    pub fn attribute(file: &File, name: &CStr) -> Result<Vec<u8>> {
        let mut b = vec![0u8; MOST];
        // SAFETY: `name` ends with a zero byte, and the call writes at most as many bytes as `b` has.
        let n = unsafe { fgetxattr(file.as_raw_fd(), name.as_ptr(), b.as_mut_ptr().cast(), b.len()) };
        taken(b, n)
    }

    pub fn set_attribute(file: &File, name: &CStr, value: &[u8]) -> Result<()> {
        // SAFETY: `name` ends with a zero byte, and the call reads the bytes of `value`.
        let r = unsafe { fsetxattr(file.as_raw_fd(), name.as_ptr(), value.as_ptr().cast(), value.len(), 0) };
        if r == 0 {
            Ok(())
        } else {
            Err(Error::last_os_error())
        }
    }

    /// Gives `new` the access list of `old`, or none. The list has the permissions, too.
    pub fn take_list(old: Option<&File>, new: &File) -> Result<()> {
        match old.map(|old| attribute(old, LIST)) {
            Some(Ok(list)) => return set_attribute(new, LIST, &list),
            Some(Err(e)) if !is(&e, &[NO_ATTRIBUTE, UNSUPPORTED]) => return Err(e),
            _ => {}
        }
        // SAFETY: the name ends with a zero byte.
        if unsafe { fremovexattr(new.as_raw_fd(), LIST.as_ptr()) } == 0 {
            return Ok(());
        }
        let e = Error::last_os_error();
        if is(&e, &[NO_ATTRIBUTE, UNSUPPORTED]) {
            Ok(())
        } else {
            Err(e)
        }
    }

    /// Whether nobody else could open the file since it was made with the mode 0600: what a list from its directory says is not more than that.
    pub fn is_private(_: &File) -> bool {
        true
    }
}

/// The same on macOS, where the access list is something of its own, and a new file has that of its directory whatever its mode is.
#[cfg(target_os = "macos")]
mod system {
    use super::{Error, Result};
    use std::ffi::{c_char, c_int, c_void, CStr, CString};
    use std::fs::File;
    use std::os::fd::AsRawFd;

    extern "C" {
        fn flistxattr(file: c_int, names: *mut c_char, size: usize, options: c_int) -> isize;
        fn fgetxattr(file: c_int, name: *const c_char, value: *mut c_void, size: usize, position: u32, options: c_int) -> isize;
        fn fsetxattr(file: c_int, name: *const c_char, value: *const c_void, size: usize, position: u32, options: c_int) -> c_int;
        fn acl_get_fd(file: c_int) -> *mut c_void;
        fn acl_set_fd(file: c_int, list: *mut c_void) -> c_int;
        fn acl_free(list: *mut c_void) -> c_int;
        fn filesec_init() -> *mut c_void;
        fn filesec_free(rights: *mut c_void);
        fn filesec_set_property(rights: *mut c_void, property: c_int, value: *const c_void) -> c_int;
        fn fchmodx_np(file: c_int, rights: *mut c_void) -> c_int;
    }

    pub const NONBLOCK: i32 = 4;
    const NOT_THERE: i32 = 2;
    const UNSUPPORTED: [i32; 2] = [45, 102];

    /// What a call that says how much there is writes into a buffer of that size.
    fn whole(call: impl Fn(*mut u8, usize) -> isize) -> Result<Vec<u8>> {
        let size = usize::try_from(call(std::ptr::null_mut(), 0)).map_err(|_| Error::last_os_error())?;
        let mut b = vec![0u8; size];
        let count = if size == 0 { 0 } else { usize::try_from(call(b.as_mut_ptr(), size)).map_err(|_| Error::last_os_error())? };
        b.truncate(count);
        Ok(b)
    }

    pub fn attributes(file: &File) -> Result<Vec<CString>> {
        // SAFETY: the call writes at most `size` bytes to `to`, which has them, and none to null.
        match whole(|to, size| unsafe { flistxattr(file.as_raw_fd(), to.cast(), size, 0) }) {
            Err(e) if e.raw_os_error().is_some_and(|c| UNSUPPORTED.contains(&c)) => Ok(Vec::new()),
            names => {
                Ok(names?.split_inclusive(|b| *b == 0).filter_map(|n| CStr::from_bytes_with_nul(n).ok()).map(CStr::to_owned).collect())
            }
        }
    }

    pub fn attribute(file: &File, name: &CStr) -> Result<Vec<u8>> {
        // SAFETY: as above, and `name` ends with a zero byte.
        whole(|to, size| unsafe { fgetxattr(file.as_raw_fd(), name.as_ptr(), to.cast(), size, 0, 0) })
    }

    pub fn set_attribute(file: &File, name: &CStr, value: &[u8]) -> Result<()> {
        // SAFETY: `name` ends with a zero byte, and the call reads the bytes of `value`.
        done(unsafe { fsetxattr(file.as_raw_fd(), name.as_ptr(), value.as_ptr().cast(), value.len(), 0, 0) })
    }

    fn done(r: c_int) -> Result<()> {
        if r == 0 {
            Ok(())
        } else {
            Err(Error::last_os_error())
        }
    }

    /// The access list of a file.
    struct List(*mut c_void);

    impl Drop for List {
        fn drop(&mut self) {
            // SAFETY: it is from `acl_get_fd` and is freed once.
            unsafe { acl_free(self.0) };
        }
    }

    fn list_of(file: &File) -> Result<Option<List>> {
        // SAFETY: the file is open.
        let list = unsafe { acl_get_fd(file.as_raw_fd()) };
        if !list.is_null() {
            return Ok(Some(List(list)));
        }
        let e = Error::last_os_error();
        // Not every file system has such lists.
        if e.raw_os_error().is_some_and(|c| c == NOT_THERE || UNSUPPORTED.contains(&c)) {
            Ok(None)
        } else {
            Err(e)
        }
    }

    /// Gives `new` the access list of `old`, or none.
    pub fn take_list(old: Option<&File>, new: &File) -> Result<()> {
        /// `FILESEC_ACL` and `_FILESEC_REMOVE_ACL`: what `chmod -N` does.
        const LIST: c_int = 5;
        const REMOVE: usize = 1;
        if let Some(list) = old.map(list_of).transpose()?.flatten() {
            // SAFETY: the file is open and the list is there.
            return done(unsafe { acl_set_fd(new.as_raw_fd(), list.0) });
        }
        if list_of(new)?.is_none() {
            return Ok(());
        }
        // SAFETY: the calls get what `filesec_init` gave, which is freed once. This value of the property is a number and is not followed.
        unsafe {
            let rights = filesec_init();
            if rights.is_null() {
                return Err(Error::last_os_error());
            }
            let r = done(filesec_set_property(rights, LIST, std::ptr::without_provenance(REMOVE)))
                .and_then(|()| done(fchmodx_np(new.as_raw_fd(), rights)));
            filesec_free(rights);
            r
        }
    }

    /// Whether nobody else could open the file since it was made with the mode 0600.
    pub fn is_private(file: &File) -> bool {
        list_of(file).is_ok_and(|list| list.is_none())
    }
}
