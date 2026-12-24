//! `vow lsp` and `vow query`: what `vow-lsp` needs of the driver, and their arguments.

use std::path::{Path, PathBuf};
use std::rc::Rc;

use vow_core::{Decl, Diag};
use vow_lsp::host::{Host, NotFormatted, Open, Program, ProgramFile, Rules};

use crate::fmt::FormatError;
use crate::{load, render, FIRST_USER_FILE, STD_FILES, STD_MODULES, STD_PREFIX};

/// The driver, as `vow-lsp` uses it.
pub struct Driver;

struct Loaded(load::Loaded);

impl Rules for Loaded {
    fn explain(&self, d: Diag, file_of: &dyn Fn(&str) -> Option<u32>) -> Diag {
        crate::explain(d, file_of, &self.0)
    }

    fn misplaced(&self, file: u32, decl: &Decl) -> Option<Diag> {
        let package = self.0.file(file)?.package.as_ref().filter(|_| file != self.0.first_file)?;
        crate::outside_package(package, decl)
    }
}

impl Host for Driver {
    fn prelude(&self) -> &'static [(&'static str, &'static str)] {
        STD_FILES
    }

    fn modules(&self) -> &'static [(&'static str, &'static str)] {
        STD_MODULES
    }

    fn reserved(&self) -> &'static str {
        STD_PREFIX
    }

    fn load(&self, root: &str, text: &str, open: Open) -> Program {
        let loaded = load::load_open(root, Some(text.to_string()), FIRST_USER_FILE, open).unwrap_or_else(|_| {
            // Unreachable: the root's text is given.
            load::Loaded { first_file: FIRST_USER_FILE, files: Vec::new(), order: Vec::new(), diags: Vec::new() }
        });
        let numbers = FIRST_USER_FILE..;
        let files = numbers.zip(&loaded.files).map(|(n, f)| ProgramFile {
            path: f.path.clone(),
            canon: f.canon.clone(),
            text: f.text.clone(),
            library: f.library,
            imports: loaded.transitive_imports(n),
        });
        Program {
            first: FIRST_USER_FILE,
            files: files.collect(),
            order: loaded.order.clone(),
            diags: loaded.diags.clone(),
            rules: Rc::new(Loaded(loaded)),
        }
    }

    fn format(&self, path: &str, text: &str, open: Open) -> Result<String, NotFormatted> {
        crate::fmt::format_open(path, text, open).map_err(|e| match e {
            FormatError::Syntax(_) => NotFormatted::Syntax,
            FormatError::Unfaithful(m) => NotFormatted::Refused(m),
        })
    }

    fn shown(&self, d: &Diag, text: Option<&str>) -> (String, Vec<String>) {
        (render::bounded(d.message.clone()), render::notes_in(d, text))
    }

    fn cache_dir(&self, dir: Option<&Path>) -> Option<PathBuf> {
        match std::env::var_os(crate::CACHE_DIR_VAR).filter(|v| !v.is_empty()) {
            Some(d) => Some(PathBuf::from(d)),
            None => dir.map(|d| d.join(crate::DEFAULT_CACHE_DIR)),
        }
    }
}
