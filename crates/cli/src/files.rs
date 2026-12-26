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
#[cfg(not(target_arch = "wasm32"))]
pub fn write_file(path: &Path, bytes: &[u8], mode: u32) -> std::io::Result<()> {
    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
    if std::fs::metadata(path).is_ok_and(|m| !m.is_file() && !m.is_dir()) {
        let mut f = std::fs::OpenOptions::new().write(true).truncate(true).open(path)?;
        return f.write_all(bytes);
    }
    let tmp = beside(path)?;
    let r = (|| {
        let mut f = std::fs::OpenOptions::new().write(true).create_new(true).mode(mode).open(&tmp)?;
        f.write_all(bytes)?;
        f.sync_all()?;
        drop(f);
        std::fs::set_permissions(&tmp, std::fs::Permissions::from_mode(mode))?;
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

/// The name of the temporary file for `path`.
#[cfg(not(target_arch = "wasm32"))]
fn beside(path: &Path) -> std::io::Result<std::path::PathBuf> {
    let dir = path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let name = path.file_name().ok_or_else(|| std::io::Error::other("output path has no file name"))?;
    Ok(dir.join(format!(".{}.{}.tmp", name.to_string_lossy(), std::process::id())))
}
