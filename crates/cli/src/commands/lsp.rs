//! `vow lsp` and `vow query`: their arguments, and what `vow-lsp` needs of the driver.

use std::path::{Path, PathBuf};
use std::rc::Rc;

use vow_cache::Cache;
use vow_core::{Decl, Diag, Overflow};
use vow_kernel::Env;
use vow_lsp::engine::{identity, Engine};
use vow_lsp::host::{Host, NotFormatted, Open, Program, ProgramFile, Rules};
use vow_lsp::json::Json;
use vow_lsp::session::Session;
use vow_lsp::{query, server};
use vow_syntax::{Budget, DeriveFile, Derived, Derives};

use super::Failure;
use crate::fmt::FormatError;
use crate::{complain, inside, load, render, say, FIRST_USER_FILE, STD_FILES, STD_MODULES, STD_PREFIX, WINDOW_MODULES};

/// `vow lsp`: serves an editor on standard input and output.
pub fn lsp(argv: &[String]) -> Result<u8, Failure> {
    // Clients that know several ways to connect say which one they mean.
    if let Some(a) = argv.iter().find(|a| *a != "--stdio") {
        return Err(Failure::Usage(format!("unknown argument `{a}`: `vow lsp` takes none")));
    }
    let input = std::io::BufReader::new(std::io::stdin());
    let output = std::io::BufWriter::new(std::io::stdout());
    Ok(server::run(Box::new(Driver), input, output))
}

/// `vow query FILE --at LINE:COL [--json]` and `vow query FILE --symbols [--json]`.
pub fn query(argv: &[String]) -> Result<u8, Failure> {
    let usage = |what: String| Err(Failure::Usage(what));
    let (mut file, mut at, mut symbols, mut json) = (None, None, false, false);
    let mut args = argv.iter();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--json" => json = true,
            "--symbols" => symbols = true,
            "--at" => {
                let place = args.next().and_then(|p| p.split_once(':')).and_then(|(l, c)| Some((l.parse().ok()?, c.parse().ok()?)));
                let Some((line @ 1.., column @ 1..)) = place else { return usage("--at expects LINE:COL, both from 1".into()) };
                at = Some((line, column));
            }
            s if s.starts_with('-') => return usage(format!("unknown option `{s}`")),
            _ if file.is_some() => return usage("expected one FILE".into()),
            _ => file = Some(a),
        }
    }
    let Some(file) = file else { return usage("missing FILE".into()) };
    if at.is_some() == symbols {
        return usage("expected either --at LINE:COL or --symbols".into());
    }
    // The library is part of the compiler, so there may be no such file.
    let library = file.strip_prefix(load::LIBRARY).filter(|_| !Path::new(file).exists());
    let module = library.and_then(|name| {
        let all = STD_FILES.iter().map(|(path, text)| (path.strip_prefix("<std>/").unwrap_or(path), *text));
        all.chain(STD_MODULES.iter().chain(WINDOW_MODULES).copied()).find(|m| m.0 == name)
    });
    let text = match module {
        Some((_, text)) => text.to_string(),
        None => {
            let bytes = crate::disk::read_named(file).map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
            String::from_utf8(bytes).map_err(|_| Failure::Io(format!("{file} is not valid UTF-8")))?
        }
    };
    let mut engine = Engine::new(Box::new(Driver), None, true);
    if at.is_some() {
        if let Err(why) = engine.set_cache(Driver.cache_dir(Some(Path::new(""))).as_deref()) {
            complain!("warning: {why}");
        }
    }
    let mut session = Session::new(engine);
    let answer = match at {
        None => Ok(query::symbols(file, &text, &session.derived_in(file, &text))),
        Some((line, column)) => {
            let path = identity(Path::new(file));
            session.engine.set_text(&path, file, text.as_str().into());
            query::at(&mut session, &path, file, line, column)
        }
    };
    match answer {
        Ok(a) if json => say!("{}", a.json.encode()),
        Ok(a) => say!("{}", a.text.trim_end_matches('\n')),
        Err(e) if json => {
            say!("{}", Json::Obj(vec![("file", Json::str(file.as_str())), ("error", Json::Str(e))]).encode());
            return Ok(1);
        }
        Err(e) => {
            complain!("vow: {e}");
            return Ok(1);
        }
    }
    Ok(0)
}

/// What each `derive` in `text`, that of `file`, wrote.
#[cfg(not(target_arch = "wasm32"))]
pub fn derived_in(file: &str, text: &str) -> Vec<vow_syntax::Derived> {
    Session::new(Engine::new(Box::new(Driver), None, true)).derived_in(file, text)
}

/// The driver, as `vow-lsp` uses it.
pub struct Driver;

struct Loaded(load::Loaded);

impl Rules for Loaded {
    fn explain(&self, d: Diag, file_of: &dyn Fn(&str) -> Option<u32>) -> Diag {
        crate::explain(d, file_of, &self.0)
    }

    fn point(&self, mut d: Diag, files: &[(&str, &str)]) -> Diag {
        let all = STD_FILES.iter().chain(files).map(|(path, text)| inside::Source { path, text });
        inside::point(&mut d, &all.collect::<Vec<_>>());
        d
    }

    fn package(&self, file: u32) -> Option<String> {
        self.0.file(file)?.package.as_ref().map(|p| p.name.clone())
    }

    fn misplaced(&self, file: u32, decl: &Decl) -> Vec<Diag> {
        let package = self.0.file(file).filter(|_| file != self.0.first_file).and_then(|f| f.package.as_ref());
        let outside = package.into_iter().flat_map(|p| decl.named().filter_map(|(name, span)| crate::outside_package(p, name, span)));
        let calls_c = self.0.file(file).and_then(|f| {
            let first = crate::foreign::assumed(f, std::slice::from_ref(decl)).pop()?;
            crate::foreign::undeclared(f, &first, &self.0.ffi)
        });
        outside.chain(calls_c).collect()
    }

    fn limits(&self, env: &Env, number: &dyn Fn(u32) -> Option<u32>, derived: &[&Derived]) -> Vec<Diag> {
        let made = crate::effects::made_by(derived.iter().copied());
        crate::effects::check_limits(&crate::effects::Effects::numbered(env, &self.0, number, &made))
    }
}

impl Host for Driver {
    fn prelude(&self) -> &'static [(&'static str, &'static str)] {
        STD_FILES
    }

    fn prelude_overflow(&self, path: &str) -> Overflow {
        crate::library_overflow(path)
    }

    fn modules(&self) -> &'static [(&'static str, &'static str)] {
        STD_MODULES
    }

    fn hidden_modules(&self) -> &'static [(&'static str, &'static str)] {
        WINDOW_MODULES
    }

    fn reserved(&self) -> &'static str {
        STD_PREFIX
    }

    fn library_names(&self) -> vow_syntax::LibraryNames {
        crate::library_names::LIBRARY_NAMES
    }

    fn edited(&self, path: &Path, text: &str) -> Option<&'static str> {
        crate::library_names::edited(path, text)
    }

    fn load(&self, root: &str, text: &str, open: Open) -> Program {
        let loaded = load::load_to_read(root, Some(text.to_string()), FIRST_USER_FILE, open).unwrap_or_else(|_| {
            // Unreachable: the root's text is given.
            load::Loaded {
                first_file: FIRST_USER_FILE,
                files: Vec::new(),
                order: Vec::new(),
                diags: Vec::new(),
                limits: Vec::new(),
                ffi: Default::default(),
            }
        });
        let numbers = FIRST_USER_FILE..;
        let files = numbers.zip(&loaded.files).map(|(n, f)| ProgramFile {
            path: f.path.clone(),
            canon: f.canon.clone(),
            text: f.text.clone(),
            library: f.library,
            fixed: f.library || f.verified,
            overflow: f.overflow(),
            package: f.package_name().to_string(),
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

    fn derives(&self, files: Vec<DeriveFile>, cache: Option<Cache>, budget: Rc<Budget>) -> Rc<dyn Derives> {
        crate::derives::Runner::new(files, cache, budget)
    }

    fn format(&self, path: &str, text: &str, open: Open) -> Result<String, NotFormatted> {
        crate::fmt::format_open(path, text, open).map_err(|e| match e {
            FormatError::Syntax(_) => NotFormatted::Syntax,
            FormatError::Unfaithful(m) => NotFormatted::Refused(m),
        })
    }

    fn shown(&self, d: &Diag, text: Option<&str>) -> (String, Vec<String>) {
        render::readable(d, text)
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn beside(&self, path: &Path) -> Option<Vec<(PathBuf, String)>> {
        super::lint::beside(path)
    }

    /// A page has no files but the open ones.
    #[cfg(target_arch = "wasm32")]
    fn beside(&self, _: &Path) -> Option<Vec<(PathBuf, String)>> {
        Some(Vec::new())
    }

    fn library_dir(&self) -> Option<PathBuf> {
        Some(crate::pkg::tree::cache_dir().ok()?.with_file_name("library"))
    }

    fn cache_dir(&self, dir: Option<&Path>) -> Option<PathBuf> {
        match std::env::var_os(crate::CACHE_DIR_VAR).filter(|v| !v.is_empty()) {
            Some(d) => Some(PathBuf::from(d)),
            None => dir.map(|d| d.join(crate::DEFAULT_CACHE_DIR)),
        }
    }
}
