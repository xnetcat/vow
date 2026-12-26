//! The files of the workspace whose programs have a declaration, and those of which that is not
//! known.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use vow_syntax::Tok;

use crate::engine::identity;
use crate::session::{Candidate, Session, Stop, Stopped, MAX_FILES};

/// The start of an import that names a file of another package.
const PACKAGE: &str = "pkg:";
/// The start of an import that names a module of the library.
const LIBRARY: &str = "std/";

/// A file that may use a name, and whose program is not whole: what the name means in it is not
/// known.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Uncovered {
    pub file: PathBuf,
    pub why: String,
}

/// The programs that have a declaration.
pub struct Reached {
    /// That of the open file first. Of each other one only the root is to be looked at.
    pub programs: Vec<Candidate>,
    pub uncovered: Vec<Uncovered>,
}

/// What a file imports, as its text says it.
#[derive(Default)]
struct Imports {
    files: Vec<PathBuf>,
    /// Whether there may be more: the imports have an error, or name a package.
    unsure: bool,
}

/// Whether one of `words` is a name in `text`, or the last part of one.
fn mentions(text: &str, words: &[String]) -> bool {
    words.iter().any(|w| text.contains(w.as_str()))
        && vow_syntax::tokens(text).iter().any(|t| matches!(&t.tok, Tok::Ident(name) if words.contains(name)))
}

impl Session {
    fn imports(&self, path: &Path) -> Imports {
        let Some(text) = self.text(path) else { return Imports { files: Vec::new(), unsure: true } };
        let mut out = Imports::default();
        let section = vow_syntax::import_section(&text);
        out.unsure = vow_syntax::imports(0, section).is_err();
        // One that is unfinished counts too.
        for pair in vow_syntax::tokens(section).windows(2) {
            let (Tok::Import, Tok::Str(import)) = (&pair[0].tok, &pair[1].tok) else { continue };
            let import = String::from_utf8_lossy(import);
            if import.starts_with(PACKAGE) {
                out.unsure = true;
            } else if !import.starts_with(LIBRARY) {
                let file = identity(&path.parent().unwrap_or(Path::new("")).join(&*import));
                out.unsure |= !file.is_file() && !self.engine.is_open(&file);
                out.files.push(file);
            }
        }
        out
    }

    /// The files among `files` whose programs may have one of `declaring`, as far as the imports
    /// say it.
    fn importers(&self, files: &[PathBuf], declaring: &HashSet<PathBuf>, stop: Stop) -> Result<HashSet<PathBuf>, Stopped> {
        let mut open: Vec<PathBuf> = files.to_vec();
        let mut seen: HashSet<PathBuf> = files.iter().cloned().collect();
        // Who imports each file.
        let mut by: HashMap<PathBuf, Vec<PathBuf>> = HashMap::new();
        let mut found: Vec<PathBuf> = declaring.iter().cloned().collect();
        while let Some(path) = open.pop() {
            if stop() {
                return Err(Stopped);
            }
            let imports = self.imports(&path);
            if imports.unsure {
                found.push(path.clone());
            }
            for file in imports.files {
                if seen.insert(file.clone()) {
                    open.push(file.clone());
                }
                by.entry(file).or_default().push(path.clone());
            }
        }
        let mut out: HashSet<PathBuf> = found.iter().cloned().collect();
        while let Some(path) = found.pop() {
            for file in by.get(&path).into_iter().flatten() {
                if out.insert(file.clone()) {
                    found.push(file.clone());
                }
            }
        }
        Ok(out)
    }

    /// The programs that have one of the files `declaring`: `own`, and those of the files of the
    /// workspace, but without `all` only of those that have one of `words`. Not covered are the files
    /// that have one of the words and whose programs do not load.
    pub fn reached(
        &mut self,
        own: Candidate,
        declaring: &HashSet<PathBuf>,
        words: &[String],
        all: bool,
        stop: Stop,
    ) -> Result<Reached, Stopped> {
        let files = self.workspace();
        // The library has no path: every file can have it.
        let library = declaring.iter().any(|p| !p.is_absolute());
        let near = if library { files.iter().cloned().collect() } else { self.importers(&files, declaring, stop)? };
        let own_root = own.root.clone();
        let mut uncovered: Vec<Uncovered> = own.loaded.trouble().map(|why| Uncovered { file: own_root.clone(), why }).into_iter().collect();
        if files.len() >= MAX_FILES {
            uncovered.push(Uncovered {
                file: own_root.clone(),
                why: format!("the workspace has more than {MAX_FILES} files, and the others were not looked at"),
            });
        }
        let mut programs = vec![own];
        for path in files.into_iter().filter(|p| *p != own_root && near.contains(p)) {
            if stop() {
                return Err(Stopped);
            }
            let text = match self.engine.text(&path) {
                Some(t) => t.clone(),
                None => match crate::disk::read(&path).map(String::from_utf8) {
                    Ok(Ok(t)) => Rc::from(t),
                    Ok(Err(e)) => {
                        if mentions(&String::from_utf8_lossy(e.as_bytes()), words) {
                            uncovered.push(Uncovered { why: format!("`{}` is not UTF-8 text", path.display()), file: path });
                        }
                        continue;
                    }
                    // It is gone since the workspace was listed.
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                    Err(e) => {
                        uncovered.push(Uncovered { why: format!("cannot read `{}`: {e}", path.display()), file: path });
                        continue;
                    }
                },
            };
            if !all && words.iter().all(|w| !text.contains(w.as_str())) {
                continue;
            }
            let loaded = self.engine.read(&path.to_string_lossy(), &text, &HashMap::new());
            if let Some(why) = loaded.trouble().filter(|_| mentions(&text, words)) {
                uncovered.push(Uncovered { file: path.clone(), why });
            }
            if loaded.files.iter().any(|f| self.engine.path(f.file).is_some_and(|p| declaring.contains(p))) {
                programs.push(Candidate { view: self.view_alone(&loaded), loaded, root: path });
            }
        }
        Ok(Reached { programs, uncovered })
    }
}
