//! Who made a file and who can use it on Windows, for the file with the key ([`crate::key`]). There a file has an owner and a list of who may do what, and no
//! mode. `std` asks for neither.

use std::ffi::{c_void, OsString};
use std::fs::File;
use std::io;
use std::os::windows::ffi::{OsStrExt, OsStringExt};
use std::os::windows::fs::OpenOptionsExt;
use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle, RawHandle};
use std::path::{Path, PathBuf};
use std::ptr::null_mut;

type Pointer = *mut c_void;

#[link(name = "kernel32")]
extern "system" {
    fn GetCurrentProcess() -> RawHandle;
    fn LocalFree(memory: Pointer) -> Pointer;
    fn CreateFileW(
        name: *const u16,
        access: u32,
        share: u32,
        security: *const Security,
        how: u32,
        flags: u32,
        template: RawHandle,
    ) -> RawHandle;
    fn CreateDirectoryW(name: *const u16, security: *const Security) -> i32;
    fn GetFileInformationByHandleEx(file: RawHandle, what: i32, to: Pointer, size: u32) -> i32;
}

#[link(name = "advapi32")]
extern "system" {
    fn OpenProcessToken(process: RawHandle, access: u32, token: *mut RawHandle) -> i32;
    fn GetTokenInformation(token: RawHandle, what: i32, to: Pointer, size: u32, needs: *mut u32) -> i32;
    fn GetLengthSid(sid: *const c_void) -> u32;
    fn IsValidSid(sid: *const c_void) -> i32;
    fn ConvertSidToStringSidW(sid: *const c_void, text: *mut *mut u16) -> i32;
    fn ConvertStringSecurityDescriptorToSecurityDescriptorW(text: *const u16, revision: u32, to: *mut Pointer, size: *mut u32) -> i32;
    fn GetSecurityInfo(
        file: RawHandle,
        kind: i32,
        parts: u32,
        owner: *mut Pointer,
        group: *mut Pointer,
        list: *mut Pointer,
        audit: *mut Pointer,
        all: *mut Pointer,
    ) -> u32;
    fn GetAce(list: Pointer, k: u32, to: *mut Pointer) -> i32;
    /// `RtlGenRandom`
    #[link_name = "SystemFunction036"]
    fn random_bytes(to: *mut u8, count: u32) -> u8;
}

#[link(name = "userenv")]
extern "system" {
    fn GetUserProfileDirectoryW(token: RawHandle, to: *mut u16, size: *mut u32) -> i32;
}

/// `SECURITY_ATTRIBUTES`
#[repr(C)]
struct Security {
    size: u32,
    descriptor: Pointer,
    inherits: i32,
}

/// `ACL`, of which only the number of entries counts here.
#[repr(C)]
struct List {
    revision: u8,
    zero: u8,
    size: u16,
    count: u16,
    zeros: u16,
}

/// `ACCESS_ALLOWED_ACE` up to where the SID begins.
#[repr(C)]
struct Entry {
    kind: u8,
    flags: u8,
    size: u16,
    mask: u32,
}

/// What the system gave with `LocalAlloc`.
struct Local(Pointer);

impl Drop for Local {
    fn drop(&mut self) {
        // SAFETY: the system allocated it for the caller, and this is its only owner.
        unsafe { LocalFree(self.0) };
    }
}

fn good(ok: i32) -> io::Result<()> {
    if ok == 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

fn wide(text: impl AsRef<std::ffi::OsStr>) -> Vec<u16> {
    text.as_ref().encode_wide().chain([0]).collect()
}

/// A user or a group, as the bytes of its SID.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Who(Vec<u8>);

/// `S-1-5-18`, the system itself.
const SYSTEM: [u8; 12] = [1, 1, 0, 0, 0, 0, 0, 5, 18, 0, 0, 0];
/// `S-1-5-32-544`, who can take everything anyway.
const ADMINISTRATORS: [u8; 16] = [1, 2, 0, 0, 0, 0, 0, 5, 32, 0, 0, 0, 32, 2, 0, 0];

impl Who {
    /// # Safety
    ///
    /// `sid` is null or leads to a SID that stays during the call.
    unsafe fn of(sid: *const c_void) -> io::Result<Who> {
        if sid.is_null() || IsValidSid(sid) == 0 {
            return Err(io::Error::other("an owner that is none"));
        }
        Ok(Who(std::slice::from_raw_parts(sid.cast(), GetLengthSid(sid) as usize).to_vec()))
    }

    fn rules(&self) -> bool {
        self.0 == SYSTEM || self.0 == ADMINISTRATORS
    }

    /// As text: `S-1-5-21-..`.
    fn name(&self) -> io::Result<String> {
        let mut text = null_mut();
        // SAFETY: the bytes are a SID, and the text, which ends with a 0, is read before it is given back.
        unsafe {
            good(ConvertSidToStringSidW(self.0.as_ptr().cast(), &mut text))?;
            let _text = Local(text.cast());
            let n = (0..).take_while(|k| *text.add(*k) != 0).count();
            Ok(String::from_utf16_lossy(std::slice::from_raw_parts(text, n)))
        }
    }
}

/// `TOKEN_QUERY` for this process.
fn token() -> io::Result<OwnedHandle> {
    let mut token = null_mut();
    // SAFETY: `token` has room for the handle, which has one owner afterwards.
    unsafe {
        good(OpenProcessToken(GetCurrentProcess(), 8, &mut token))?;
        Ok(OwnedHandle::from_raw_handle(token))
    }
}

/// The user this process acts for.
fn me() -> io::Result<Who> {
    let token = token()?;
    // `TOKEN_USER`: the address of a SID, which is behind it. It has 68 bytes at most.
    let mut user = [0usize; 32];
    let mut needs = 0;
    // SAFETY: `user` has the size that is said and is aligned for an address, and it stays until the SID is copied.
    unsafe {
        good(GetTokenInformation(token.as_raw_handle(), 1, user.as_mut_ptr().cast(), size_of_val(&user) as u32, &mut needs))?;
        Who::of(user[0] as *const c_void)
    }
}

/// The owner of an open file, and everybody who may do anything with it, or `None` if that is everybody. The handle has `READ_CONTROL`.
fn rights(file: &File) -> io::Result<(Who, Option<Vec<Who>>)> {
    let (mut owner, mut list, mut all) = (null_mut(), null_mut(), null_mut());
    // SAFETY: `owner` and `list` lead into `all`, which stays until the end. Each entry has the size that it says; the two kinds that are read have a SID
    // behind the head.
    unsafe {
        // `SE_FILE_OBJECT`; the owner and the list.
        let error = GetSecurityInfo(file.as_raw_handle(), 1, 1 | 4, &mut owner, null_mut(), &mut list, null_mut(), &mut all);
        if error != 0 {
            return Err(io::Error::from_raw_os_error(error as i32));
        }
        let _all = Local(all);
        let owner = Who::of(owner)?;
        // A file without a list, as on a disk that has none, is everybody's.
        if list.is_null() {
            return Ok((owner, None));
        }
        let mut who = Vec::new();
        for k in 0..u32::from((*list.cast::<List>()).count) {
            let mut entry = null_mut();
            good(GetAce(list, k, &mut entry))?;
            match (*entry.cast::<Entry>()).kind {
                0 => who.push(Who::of(entry.cast::<Entry>().add(1).cast())?),
                // It takes rights away.
                1 => {}
                _ => return Ok((owner, None)),
            }
        }
        Ok((owner, Some(who)))
    }
}

/// Whether the open file belongs to this user and nobody else can use it, but for those who can take everything. What an administrator
/// makes belongs to their group.
pub(crate) fn is_mine_alone(file: &File) -> io::Result<bool> {
    let me = me()?;
    let (owner, who) = rights(file)?;
    Ok((owner == me || owner.rules()) && who.is_some_and(|w| w.iter().all(|w| *w == me || w.rules())))
}

/// A directory itself, not where a link leads, to ask about it: `READ_CONTROL`, `FILE_FLAG_BACKUP_SEMANTICS` and `FILE_FLAG_OPEN_REPARSE_POINT`.
pub(crate) fn directory(path: &Path) -> io::Result<File> {
    File::options().access_mode(0x2_0000).custom_flags(0x0220_0000).open(path)
}

/// Whether the directory `path` belongs to another user.
pub(crate) fn is_of_another(path: &Path) -> io::Result<bool> {
    let owner = rights(&directory(path)?)?.0;
    Ok(!owner.rules() && owner != me()?)
}

/// What names a file on this computer: its disk and its number there.
pub(crate) fn identity(path: &Path) -> io::Result<(u64, u128)> {
    /// `FILE_ID_INFO`
    #[repr(C)]
    #[derive(Default)]
    struct Id {
        disk: u64,
        number: [u8; 16],
    }
    let file = File::options().access_mode(0).custom_flags(0x0200_0000).open(path)?;
    let mut id = Id::default();
    // SAFETY: the handle is open, and `id` has the layout and the size of what is asked for (`FileIdInfo`).
    good(unsafe { GetFileInformationByHandleEx(file.as_raw_handle(), 18, (&raw mut id).cast(), size_of::<Id>() as u32) })
        .map_err(no_numbers)?;
    Ok((id.disk, u128::from_le_bytes(id.number)))
}

/// FAT32 and exFAT say `ERROR_INVALID_PARAMETER`. The older `nFileIndex` is the place of the name in its directory there, which another file can get.
fn no_numbers(e: io::Error) -> io::Error {
    match e.raw_os_error() {
        Some(87) => io::Error::new(io::ErrorKind::Unsupported, "its disk does not number its files, as with FAT32 and exFAT"),
        _ => e,
    }
}

/// Calls `make` with rights for this user alone, which the files in a directory get, too.
fn with_rights<T>(make: impl FnOnce(&Security) -> T) -> io::Result<T> {
    let me = me()?.name()?;
    let text = wide(format!("O:{me}D:P(A;OICI;FA;;;{me})"));
    let mut descriptor = null_mut();
    // SAFETY: the text ends with a 0, and `descriptor` has room for the address of what is made.
    good(unsafe { ConvertStringSecurityDescriptorToSecurityDescriptorW(text.as_ptr(), 1, &mut descriptor, null_mut()) })?;
    let descriptor = Local(descriptor);
    Ok(make(&Security { size: size_of::<Security>() as u32, descriptor: descriptor.0, inherits: 0 }))
}

/// Makes a directory for this user alone.
pub(crate) fn create_dir(path: &Path) -> io::Result<()> {
    let name = wide(path);
    // SAFETY: the name ends with a 0, and it and the rights stay during the call.
    with_rights(|security| good(unsafe { CreateDirectoryW(name.as_ptr(), security) }))?
}

/// Makes a file to write for this user alone. An error when there is one.
pub(crate) fn create(path: &Path) -> io::Result<File> {
    let name = wide(path);
    with_rights(|security| {
        // SAFETY: as above. `GENERIC_WRITE`, for this handle alone, `CREATE_NEW`. The handle has one owner afterwards.
        unsafe {
            let file = CreateFileW(name.as_ptr(), 0x4000_0000, 0, security, 1, 0x80, null_mut());
            if file as isize == -1 {
                return Err(io::Error::last_os_error());
            }
            Ok(File::from_raw_handle(file))
        }
    })?
}

/// The home of the user this process acts for, as the system has it and not as a variable says.
pub(crate) fn home() -> Option<PathBuf> {
    let token = token().ok()?;
    let mut text = vec![0u16; 1 << 15];
    let mut size = text.len() as u32;
    // SAFETY: `text` has the size that is said.
    good(unsafe { GetUserProfileDirectoryW(token.as_raw_handle(), text.as_mut_ptr(), &mut size) }).ok()?;
    let n = text.iter().position(|u| *u == 0)?;
    Some(PathBuf::from(OsString::from_wide(&text[..n]))).filter(|d| d.is_absolute())
}

/// Numbers of the system that nobody can guess.
pub(crate) fn random(to: &mut [u8]) -> io::Result<()> {
    // SAFETY: `to` has the size that is said.
    if unsafe { random_bytes(to.as_mut_ptr(), to.len() as u32) } == 0 {
        return Err(io::Error::other("the system has no random numbers"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What is made for this user alone is, and what gets the rights of its directory is not when others have some there.
    #[test]
    fn who_can_use_a_file() {
        let dir = std::env::temp_dir().join(format!("vow-rights-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        create_dir(&dir).expect("a directory");
        assert!(create_dir(&dir).is_err_and(|e| e.kind() == io::ErrorKind::AlreadyExists));
        assert!(is_mine_alone(&directory(&dir).expect("opens")).expect("known"));
        assert!(!is_of_another(&dir).expect("known"));
        let file = dir.join("file");
        drop(create(&file).expect("a file"));
        assert!(create(&file).is_err_and(|e| e.kind() == io::ErrorKind::AlreadyExists));
        let mine = |path: &Path| is_mine_alone(&File::open(path).expect("opens")).expect("known");
        assert!(mine(&file));
        for (change, want) in [
            (["/grant", "*S-1-5-18:R"], true),
            (["/grant", "*S-1-5-32-544:F"], true),
            // Everybody, and all users of this computer.
            (["/grant", "*S-1-1-0:R"], false),
            (["/remove", "*S-1-1-0"], true),
            (["/grant", "*S-1-5-32-545:W"], false),
            (["/remove", "*S-1-5-32-545"], true),
            (["/deny", "*S-1-1-0:(WD)"], true),
        ] {
            let out = std::process::Command::new("icacls").arg(&file).args(change).output().expect("icacls");
            assert!(out.status.success(), "{change:?}: {out:?}");
            assert_eq!(mine(&file), want, "{change:?}");
        }
        assert_ne!(identity(&dir).expect("known"), identity(&file).expect("known"));
        assert_eq!(identity(&dir).expect("known"), identity(&dir.join("..").join(dir.file_name().expect("a name"))).expect("known"));
        assert!(is_of_another(Path::new("C:\\Windows")).is_ok());
        std::fs::remove_dir_all(&dir).expect("removes");
    }

    #[test]
    fn a_disk_without_numbers_is_called_so() {
        let says = |code| no_numbers(io::Error::from_raw_os_error(code)).to_string();
        assert!(says(87).contains("FAT32") && !says(87).contains("os error"), "{}", says(87));
        assert!(says(5).contains("os error 5"), "{}", says(5));
    }

    #[test]
    fn the_home_and_the_name_of_the_user() {
        assert!(home().expect("a home").is_dir());
        assert!(me().expect("a user").name().expect("a name").starts_with("S-1-5-"));
        assert!(
            Who(SYSTEM.to_vec()).name().expect("a name") == "S-1-5-18"
                && Who(ADMINISTRATORS.to_vec()).name().expect("a name") == "S-1-5-32-544"
        );
        let mut two = [[0; 32]; 2];
        two.iter_mut().for_each(|r| random(r).expect("numbers"));
        assert_ne!(two[0], two[1]);
    }
}
