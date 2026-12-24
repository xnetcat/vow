//! `make-proofs OUT`: checks the whole standard library with both checkers, from nothing, and writes the
//! results as the pack that the module of `crates/play` takes. Prints the SHA-256 of the pack, with
//! which the module has to be built (`VOW_PLAY_PROOFS`), so that it takes no other.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use vow_cache::{Cache, CachedEnv};
use vow_cli::{check_loaded, load, FIRST_USER_FILE, STD_MODULES};

/// A directory that is new, and goes at the end.
struct Fresh(PathBuf);

impl Fresh {
    fn beside(out: &Path) -> std::io::Result<Fresh> {
        let dir = out.with_extension(format!("tmp-{}", std::process::id()));
        std::fs::create_dir(&dir)?; // an error when it is there: its entries would be believed
        Ok(Fresh(dir))
    }
}

impl Drop for Fresh {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn make(out: &Path) -> Result<String, String> {
    let dir = Fresh::beside(out).map_err(|e| format!("cannot make a directory beside {}: {e}", out.display()))?;
    let cache = Cache::open(&dir.0).map_err(|e| e.to_string())?;
    // One program that imports everything. Each declaration is checked once.
    let text: String = STD_MODULES.iter().map(|(name, _)| format!("import \"std/{name}\";\n")).collect();
    let loaded = load::load("all.vow", Some(text), FIRST_USER_FILE).map_err(|e| e.to_string())?;
    let checked = check_loaded(Box::new(CachedEnv::with_recheck(Some(cache.clone()))), &loaded);
    if let Some(d) = checked.diags.first() {
        return Err(vow_cli::render::human(d, &checked.sources, "all.vow"));
    }
    if checked.checker.reused() > 0 {
        return Err("something was reused, and not checked".into());
    }
    let pack = cache.pack().map_err(|e| e.to_string())?;
    // It reads back, as the module will read it.
    Cache::packed(pack.clone())?;
    std::fs::write(out, &pack).map_err(|e| format!("cannot write {}: {e}", out.display()))?;
    eprintln!("{} declarations checked by both checkers, {} bytes", checked.declarations, pack.len());
    Ok(vow_core::sha256::hex(&vow_kernel::sha256(&pack)))
}

fn main() -> ExitCode {
    let Some(out) = std::env::args_os().nth(1) else {
        eprintln!("usage: make-proofs OUT");
        return ExitCode::from(2);
    };
    match vow_core::stack::with_big_stack(|| make(Path::new(&out))) {
        Ok(hash) => {
            println!("{hash}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("make-proofs: {}", e.trim_end());
            ExitCode::FAILURE
        }
    }
}
