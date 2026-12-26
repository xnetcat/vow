//! `make-proofs OUT`: checks the whole standard library with both checkers, from nothing, and writes the
//! results into the new directory OUT, a pack for each module that the module of `crates/play` takes. Prints
//! the name and the SHA-256 of each, with which the module has to be built (`VOW_PLAY_PROOFS`), so that it
//! takes no others.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use vow_cache::{Cache, CachedEnv};
use vow_cli::{check_loaded, load, FIRST_USER_FILE, STD_MODULES};
use vow_play::PRELUDE;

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

/// The names of the library's modules, each after those that it imports.
fn modules() -> Result<Vec<String>, String> {
    let all: String = STD_MODULES.iter().map(|(name, _)| format!("import \"std/{name}\";\n")).collect();
    let loaded = load::load("all.vow", Some(all), FIRST_USER_FILE).map_err(|e| e.to_string())?;
    let library = loaded.order.iter().filter_map(|n| loaded.file(*n)).filter(|f| f.library);
    library.map(|f| vow_play::library_name(&f.path).map(String::from).ok_or_else(|| format!("{} is no module", f.path))).collect()
}

fn make(out: &Path) -> Result<String, String> {
    let dir = Fresh::beside(out).map_err(|e| format!("cannot make a directory beside {}: {e}", out.display()))?;
    let cache = Cache::open(&dir.0.join("cache")).map_err(|e| e.to_string())?;
    let (mut packed, mut hashes, mut checked, mut size) = (BTreeSet::new(), String::new(), 0, 0);
    let programs = std::iter::once((PRELUDE.to_string(), String::new()));
    let programs = programs.chain(modules()?.into_iter().map(|m| (m.clone(), format!("import \"std/{m}.vow\";\n"))));
    for (name, text) in programs {
        // A program with the module. What it imports is in the cache, because this process put it there.
        let loaded = load::load("one.vow", Some(text), FIRST_USER_FILE).map_err(|e| e.to_string())?;
        let program = check_loaded(Box::new(CachedEnv::with_recheck(Some(cache.clone()))), &loaded);
        if let Some(d) = program.diags.first() {
            return Err(vow_cli::render::human(d, &program.sources, "one.vow"));
        }
        checked += program.checker.rechecked().unwrap_or(0);
        let pack = cache.pack(&mut packed).map_err(|e| e.to_string())?;
        // It reads back, as the module will read it.
        Cache::packed().add(pack.clone())?;
        size += pack.len();
        let file = out.join(format!("{name}.proofs"));
        let write = || std::fs::create_dir_all(file.parent().unwrap_or(out)).and_then(|()| std::fs::write(&file, &pack));
        write().map_err(|e| format!("cannot write {}: {e}", file.display()))?;
        hashes += &format!("{name} {}\n", vow_core::sha256::hex(&vow_kernel::sha256(&pack)));
    }
    if checked != packed.len() {
        return Err(format!("{checked} declarations were checked by both checkers, and {} are packed", packed.len()));
    }
    eprintln!("{checked} declarations checked by both checkers, {size} bytes");
    Ok(hashes)
}

fn main() -> ExitCode {
    let Some(out) = std::env::args_os().nth(1) else {
        eprintln!("usage: make-proofs OUT");
        return ExitCode::from(2);
    };
    match vow_core::stack::with_big_stack(|| make(Path::new(&out))) {
        Ok(hashes) => {
            print!("{hashes}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("make-proofs: {}", e.trim_end());
            ExitCode::FAILURE
        }
    }
}
