//! The calls that `std` has not, on FreeBSD. Attributes are in two spaces, of which that of the user is copied, and an access list is of one of two
//! kinds: that of POSIX.1e (UFS), and that of NFSv4 (ZFS).

use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::fs::File;
use std::io::{Error, Result};
use std::os::fd::AsRawFd;

extern "C" {
    fn extattr_list_fd(file: c_int, space: c_int, names: *mut c_void, size: usize) -> isize;
    fn extattr_get_fd(file: c_int, space: c_int, name: *const c_char, value: *mut c_void, size: usize) -> isize;
    fn extattr_set_fd(file: c_int, space: c_int, name: *const c_char, value: *const c_void, size: usize) -> isize;
    fn acl_get_fd_np(file: c_int, kind: c_int) -> *mut c_void;
    fn acl_set_fd_np(file: c_int, list: *mut c_void, kind: c_int) -> c_int;
    fn acl_strip_np(list: *mut c_void, recalculate: c_int) -> *mut c_void;
    fn acl_is_trivial_np(list: *mut c_void, trivial: *mut c_int) -> c_int;
    fn acl_free(list: *mut c_void) -> c_int;
}

pub const NONBLOCK: i32 = 4;
const USER: c_int = 1;
/// `ACL_TYPE_NFS4` and `ACL_TYPE_ACCESS`.
const KINDS: [c_int; 2] = [4, 2];
/// `EINVAL` and `EOPNOTSUPP`: the file system has no attributes, or no lists of this kind.
const UNSUPPORTED: [i32; 2] = [22, 45];

fn unsupported(e: &Error) -> bool {
    e.raw_os_error().is_some_and(|c| UNSUPPORTED.contains(&c))
}

/// What a call that says how much there is writes into a buffer of that size.
fn whole(call: impl Fn(*mut c_void, usize) -> isize) -> Result<Vec<u8>> {
    let size = usize::try_from(call(std::ptr::null_mut(), 0)).map_err(|_| Error::last_os_error())?;
    let mut b = vec![0u8; size];
    let count = if size == 0 { 0 } else { usize::try_from(call(b.as_mut_ptr().cast(), size)).map_err(|_| Error::last_os_error())? };
    b.truncate(count);
    Ok(b)
}

pub fn attributes(file: &File) -> Result<Vec<CString>> {
    // SAFETY: the call writes at most `size` bytes to `to`, which has them, and none to null.
    let names = match whole(|to, size| unsafe { extattr_list_fd(file.as_raw_fd(), USER, to, size) }) {
        Err(e) if unsupported(&e) => return Ok(Vec::new()),
        names => names?,
    };
    // Each has its length in front.
    let (mut found, mut rest) = (Vec::new(), &names[..]);
    while let Some((n, after)) = rest.split_first() {
        let (name, next) = after.split_at_checked(usize::from(*n)).ok_or_else(|| Error::other("half of a name"))?;
        found.push(CString::new(name)?);
        rest = next;
    }
    Ok(found)
}

pub fn attribute(file: &File, name: &CStr) -> Result<Vec<u8>> {
    // SAFETY: as above, and `name` ends with a zero byte.
    whole(|to, size| unsafe { extattr_get_fd(file.as_raw_fd(), USER, name.as_ptr(), to, size) })
}

pub fn set_attribute(file: &File, name: &CStr, value: &[u8]) -> Result<()> {
    // SAFETY: `name` ends with a zero byte, and the call reads the bytes of `value`.
    let n = unsafe { extattr_set_fd(file.as_raw_fd(), USER, name.as_ptr(), value.as_ptr().cast(), value.len()) };
    usize::try_from(n).map(|_| ()).map_err(|_| Error::last_os_error())
}

/// An access list and its kind.
struct List(*mut c_void, c_int);

impl Drop for List {
    fn drop(&mut self) {
        // SAFETY: it is from the library, and is freed once.
        unsafe { acl_free(self.0) };
    }
}

/// The list of a file, if its file system has them.
fn list_of(file: &File) -> Result<Option<List>> {
    for kind in KINDS {
        // SAFETY: the file is open.
        let list = unsafe { acl_get_fd_np(file.as_raw_fd(), kind) };
        if !list.is_null() {
            return Ok(Some(List(list, kind)));
        }
        let e = Error::last_os_error();
        if !unsupported(&e) {
            return Err(e);
        }
    }
    Ok(None)
}

fn set_list(file: &File, list: &List) -> Result<()> {
    // SAFETY: the file is open and the list is there.
    if unsafe { acl_set_fd_np(file.as_raw_fd(), list.0, list.1) } == 0 {
        Ok(())
    } else {
        Err(Error::last_os_error())
    }
}

/// Gives `new` the access list of `old`, or one that says no more than the permissions.
pub fn take_list(old: Option<&File>, new: &File) -> Result<()> {
    if let Some(list) = old.map(list_of).transpose()?.flatten() {
        return set_list(new, &list);
    }
    let Some(list) = list_of(new)? else { return Ok(()) };
    // SAFETY: the list is there. The answer is a list of its own, or null.
    let plain = unsafe { acl_strip_np(list.0, 0) };
    if plain.is_null() {
        return Err(Error::last_os_error());
    }
    set_list(new, &List(plain, list.1))
}

/// Whether nobody but its owner can open a file with the mode 0600: its directory may have given it a list.
pub fn is_private(file: &File) -> bool {
    let mut trivial = 0;
    // SAFETY: the list is there, and the call writes one number.
    list_of(file).is_ok_and(|list| list.is_none_or(|l| unsafe { acl_is_trivial_np(l.0, &mut trivial) == 0 && trivial == 1 }))
}
