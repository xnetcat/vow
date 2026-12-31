//! The compiler and both checkers for a page: the module that `site/play/play.js` runs in a Worker.
//!
//! [`Play`] is what it can do; `abi.rs` is the same as functions of a WebAssembly module. It keeps one
//! session of the language server, whose engine checks a changed program from the first declaration
//! that changed, and reports what `vow check` does.
//!
//! **What is trusted.** The library's proofs can come with the module, in a pack for each of its modules
//! that the build made (`src/bin/make-proofs.rs`). Only packs whose SHA-256 this module was built with are
//! taken, and in them an entry counts only for the declaration, the meaning of all that it uses, and the
//! versions of both checkers that are in its key. Without its pack a module of the library is checked
//! here, which takes longer.
//! The user's own declarations are always checked here, by both checkers.

#[cfg(target_arch = "wasm32")]
mod abi;
mod answer;
mod units;

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::rc::Rc;

use vow_cache::Cache;
use vow_cli::commands::expand::Refused;
use vow_cli::commands::lsp::Driver;
use vow_cli::{json::Json, Checked, Source};
use vow_core::{Decl, Diag, Span};
use vow_lsp::engine::{identity, Analysis, Engine, Step};
use vow_lsp::session::Session;

/// The SHA-256, in hex, of the packs of proofs that belong to this module: `NAME=HASH,..`. Empty: none do.
const PROOFS: &str = match option_env!("VOW_PLAY_PROOFS") {
    Some(packs) => packs,
    None => "",
};

/// The name of the pack for what every program starts with.
pub const PRELUDE: &str = "prelude";

/// The names of the packs of proofs that belong to this module, with their hashes.
fn packs() -> impl Iterator<Item = (&'static str, &'static str)> {
    PROOFS.split(',').filter_map(|p| p.split_once('='))
}

/// The name of the library's module that diagnostics call `path`, as an import has it but without `.vow`. It is
/// that of its pack.
pub fn library_name(path: &str) -> Option<&str> {
    path.strip_prefix("<std>/")?.strip_suffix(".vow")
}

/// The files of a program by name, and which of them is the root.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Files {
    pub root: String,
    pub texts: BTreeMap<String, String>,
}

/// Why a declaration cannot be checked here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// The stack of the engine was too small.
    TooDeep,
    /// It took longer than the page wants to wait.
    TooLong,
    /// The compiler has a bug.
    Panicked,
}

impl Reason {
    /// By the name that `site/play/worker.js` uses.
    pub fn of(name: &str) -> Reason {
        match name {
            "deep" => Reason::TooDeep,
            "long" => Reason::TooLong,
            _ => Reason::Panicked,
        }
    }

    /// The code and the message of the diagnostic for `what`.
    pub fn says(self, what: &str) -> (&'static str, String) {
        use vow_kernel::codes::{E_GAVE_UP, E_INTERNAL, E_TOO_DEEP};
        match self {
            Reason::TooDeep => {
                (E_TOO_DEEP, format!("{what} is nested too deeply for the stack of this browser; `vow check` has a larger one"))
            }
            Reason::TooLong => {
                (E_GAVE_UP, format!("checking {what} took too long in this browser and was stopped; `vow check` has no such limit"))
            }
            Reason::Panicked => (E_INTERNAL, format!("internal error: checking {what} failed")),
        }
    }
}

pub struct Play {
    session: Session,
    files: Files,
    /// The canonical path of the root.
    root: PathBuf,
    /// The library's proofs, and the names of the packs that they come from.
    proofs: Cache,
    known: BTreeSet<&'static str>,
}

impl Default for Play {
    fn default() -> Play {
        Play::new()
    }
}

impl Play {
    pub fn new() -> Play {
        let (mut engine, proofs) = (Engine::new(Box::new(Driver), None, true), Cache::packed());
        engine.set_results(Some(proofs.clone()));
        Play { session: Session::new(engine), files: Files::default(), root: PathBuf::new(), proofs, known: BTreeSet::new() }
    }

    /// Takes proofs of the library from `pack`. An error when it is none of those that belong to this
    /// module; then that part of the library is checked as it is needed.
    pub fn use_proofs(&mut self, pack: Vec<u8>) -> Result<(), String> {
        let hash = vow_core::sha256::hex(&vow_kernel::sha256(&pack));
        let (name, _) = packs().find(|p| p.1 == hash).ok_or("these proofs do not belong to this build of the compiler")?;
        self.proofs.add(pack)?;
        self.known.insert(name);
        Ok(())
    }

    /// The names of the packs that would save work for the open program, after its first [`Play::step`],
    /// which loads it.
    pub fn wants(&self) -> Vec<&'static str> {
        let loaded = self.session.engine.loaded(&self.root).filter(|_| !PROOFS.is_empty());
        let library = loaded.iter().flat_map(|l| &l.files).filter(|f| f.library).filter_map(|f| library_name(&f.path));
        let used: BTreeSet<&str> = library.chain([PRELUDE]).collect();
        packs().map(|p| p.0).filter(|name| used.contains(name) && !self.known.contains(name)).collect()
    }

    /// Makes `files` the program that everything after this is about.
    pub fn open(&mut self, files: Files) {
        let text = files.texts.get(&files.root).cloned().unwrap_or_default();
        let same_others = {
            let others = |f: &Files| f.texts.iter().filter(|(n, _)| **n != f.root).map(|(n, t)| (n.clone(), t.clone())).collect::<Vec<_>>();
            files.root == self.files.root && others(&files) == others(&self.files)
        };
        #[cfg(target_arch = "wasm32")]
        vow_cli::disk::put(files.texts.iter().map(|(n, t)| (n.clone(), t.clone())));
        let root = identity(std::path::Path::new(&files.root));
        let engine = &mut self.session.engine;
        if root != self.root {
            engine.close(&self.root);
        }
        engine.set_text(&root, &files.root, text.into());
        if !same_others {
            engine.changed(true);
        }
        (self.files, self.root) = (files, root);
    }

    /// Does a small piece of what there is to do for the program: checks at most one declaration.
    /// Whether there is more.
    pub fn step(&mut self) -> bool {
        self.session.engine.step_root(&self.root) == Step::Worked && self.session.engine.is_pending(&self.root)
    }

    /// What identifies the declaration that the next step checks, and its name.
    pub fn next(&self) -> Option<(String, String)> {
        let (key, decl) = self.session.engine.next(&self.root)?;
        Some((key, format!("`{}`", decl.name())))
    }

    /// Never checks the declaration that [`Play::next`] called `key`, whose name is `what`.
    pub fn refuse(&mut self, key: String, what: &str, reason: Reason) {
        let (code, message) = reason.says(what);
        self.session.engine.refuse(key, code, message);
    }

    /// For tests: the check of every declaration with this name panics.
    pub fn panic_at(&mut self, name: &str) {
        self.session.engine.panic_on = Some(name.into());
    }

    /// The finished analysis of the program; does what is left of it.
    fn analysis(&mut self) -> Option<Rc<Analysis>> {
        self.session.engine.complete(&self.root, &|| false)
    }

    /// What `vow check` says about the program, and more of it as data (`site/play/README.md`).
    pub fn check(&mut self) -> Json {
        self.analysis();
        self.session.engine.compare(&self.root);
        let Some(analysis) = self.analysis() else { return Json::Null };
        let checked = self.checked(&analysis);
        answer::check(&checked, &analysis, &self.files)
    }

    /// What was proved in the program's own declarations that check: an array for the page.
    pub fn proved(&mut self) -> Json {
        let Some(analysis) = self.analysis() else { return Json::Null };
        let proofs = self.session.engine.proofs(&self.root);
        answer::proved(&proofs, &analysis)
    }

    /// `analysis` in the form that the driver has it. The library's declarations are counted, but not
    /// among `user_decls`, and what `derive` wrote is not told apart: only `vow test` asks for that. What
    /// a program trusts besides axioms (packages, C, `compile fn`) is left empty: no answer to a page has it.
    fn checked(&self, analysis: &Analysis) -> Checked {
        let engine = &self.session.engine;
        let diags: Vec<Diag> = analysis.diags[..analysis.as_check].to_vec();
        let mut sources = Vec::new();
        let files = analysis.loaded.files.iter();
        let mut put = |file: u32, path: &str, text: &str| {
            let n = file as usize;
            if sources.len() <= n {
                sources.resize_with(n + 1, || Source { path: String::new(), text: String::new() });
            }
            sources[n] = Source { path: path.into(), text: text.into() };
        };
        for (i, (path, text)) in engine.host().prelude().iter().enumerate() {
            put(i as u32, path, text);
        }
        files.for_each(|f| put(f.file, &f.path, &f.text));
        let all = analysis.accepted;
        let own = |file: u32| analysis.loaded.files.iter().any(|f| f.file == file && !f.library);
        let decls = || analysis.stages.iter().map(|s| &s.report).filter(|_| all);
        let user = decls().filter(|r| own(r.file)).flat_map(|r| &r.decls);
        let user_decls: Vec<Decl> = user.map(|c| (**c.elab.as_ref().unwrap_or(&c.decl)).clone()).collect();
        let declarations = if all { engine.prelude_size() + decls().map(|r| r.decls.len()).sum::<usize>() } else { 0 };
        let checker = engine.checkers(&self.root).unwrap_or_else(|| vow_cache::CachedEnv::new(None));
        let (axioms, laws) = vow_cli::axioms_used(checker.env(), &user_decls);
        Checked {
            checker: Box::new(checker),
            sources,
            diags,
            declarations,
            axioms,
            laws,
            user_decls: vow_cli::user_decls(user_decls),
            own_files: analysis.loaded.files.iter().filter(|f| !f.library).map(|f| f.file).collect(),
            packages: Vec::new(),
            replaced: Vec::new(),
            derived: Default::default(),
            code: None,
            made_by: vow_cli::effects::made_by(decls().flat_map(|r| r.derived.iter())),
            foreign: Vec::new(),
            libraries: Default::default(),
            said: Default::default(),
        }
    }

    /// The program as a WebAssembly module, or one with the exports of a page (`std/ui.vow`), and
    /// what `check` says. No module when it does not check or cannot be built.
    pub fn build(&mut self, page: bool, options: &Options) -> (Json, Option<Vec<u8>>) {
        let Some(analysis) = self.analysis() else { return (Json::Null, None) };
        let mut checked = self.checked(&analysis);
        let wasm = vow_backend::Options {
            vectors: if options.vectors { vow_backend::Vectors::Auto } else { vow_backend::Vectors::Off },
            ..Default::default()
        };
        let built = if page { vow_cli::web::page(&checked, &wasm, false) } else { vow_cli::build_wasm(&checked, &wasm) };
        let module = match built {
            Ok(mut module) => {
                if let Some(pages) = options.pages {
                    limit_memory(&mut module, pages);
                }
                Some(module)
            }
            Err(diags) => {
                checked.diags = diags;
                None
            }
        };
        (answer::check(&checked, &analysis, &self.files), module)
    }

    /// The canonical layout of `text`, as `vow fmt` writes it.
    pub fn format(&mut self, text: &str) -> Json {
        answer::text(
            vow_cli::fmt::format(text).map_err(|e| match e {
                vow_cli::fmt::FormatError::Syntax(diags) => diags,
                vow_cli::fmt::FormatError::Unfaithful(why) => vec![Diag::new(vow_kernel::codes::E_INTERNAL, Span::NONE, why)],
            }),
            text,
        )
    }

    /// What each `derive` of the program stands for, as `vow expand` writes it.
    pub fn expand(&mut self, files: &Files) -> Json {
        let text = files.texts.get(&files.root).cloned().unwrap_or_default();
        #[cfg(target_arch = "wasm32")]
        vow_cli::disk::put(files.texts.iter().map(|(n, t)| (n.clone(), t.clone())));
        let loaded = vow_cli::load::load(&files.root, Some(text.clone()), vow_cli::FIRST_USER_FILE);
        // The library comes from the proofs, as in a check: what a `?` stands for depends on types.
        let proofs = self.proofs.clone();
        let checker = || -> Box<dyn vow_cli::DeclChecker> {
            Box::new(vow_cache::CachedEnv::with_second_checker(Some(proofs), Some(Box::new(vow_recheck::Rechecker::new()))))
        };
        let out = match loaded {
            Ok(loaded) => vow_cli::commands::expand::written(&loaded, &files.root, checker),
            Err(e) => Err(Refused::Layout(e.to_string())),
        };
        #[cfg(target_arch = "wasm32")]
        vow_cli::disk::put(self.files.texts.iter().map(|(n, t)| (n.clone(), t.clone())));
        match out {
            Ok(written) => answer::text(Ok(written), &text),
            Err(Refused::Diags(sources, diags)) => answer::refused(&diags, &sources, &files.root),
            Err(Refused::Layout(why)) => answer::refused(&[Diag::new(vow_kernel::codes::E_INTERNAL, Span::NONE, why)], &[], &files.root),
        }
    }

    /// What is at the unit `at` (UTF-16) of the root, as an editor shows it.
    pub fn hover(&mut self, at: usize) -> Json {
        let text = self.text();
        let units = units::Units::new(&text);
        match self.session.hover(&self.root, units.byte(at), &|| false) {
            Ok(Some(h)) => answer::hover(&h, &units),
            _ => Json::Null,
        }
    }

    /// What can stand at the unit `at` (UTF-16) of the root.
    pub fn complete(&mut self, at: usize) -> Json {
        let text = self.text();
        let units = units::Units::new(&text);
        match self.session.complete(&self.root, units.byte(at), &|| false) {
            Ok(Some(c)) => answer::completions(&c, &units),
            _ => Json::Null,
        }
    }

    /// What each word of `text` is.
    pub fn paint(&mut self, text: &str) -> Json {
        // A name that no file of the program has: the program is not disturbed.
        let loaded = self.session.engine.read(" ", text, &Default::default());
        // Nothing is run for this: what a `derive` of the program makes is coloured as a function.
        let view = self.session.view_of(&loaded, &[]);
        answer::paint(&vow_lsp::paint::words(&view), &units::Units::new(text))
    }

    fn text(&self) -> Rc<str> {
        self.session.engine.text(&self.root).cloned().unwrap_or_else(|| "".into())
    }
}

/// How to build a module.
pub struct Options {
    /// Whether it may have vector instructions.
    pub vectors: bool,
    /// The most pages of 64 KiB that its memory may grow to. `None`: as many as there can be.
    pub pages: Option<u32>,
}

/// Makes `pages` the most that the memory of `module` may have, which has more or no limit. The memory that
/// threads share is not its own, but comes from who starts it.
fn limit_memory(module: &mut Vec<u8>, pages: u32) {
    const MEMORY: u8 = 5;
    fn number(b: &[u8], at: &mut usize) -> Option<u32> {
        let mut n = 0u32;
        for shift in (0..35).step_by(7) {
            let byte = *b.get(*at)?;
            *at += 1;
            n |= u32::from(byte & 127).checked_shl(shift)?;
            if byte < 128 {
                return Some(n);
            }
        }
        None
    }
    fn put(mut n: u32, out: &mut Vec<u8>) {
        while n >= 128 {
            out.push((n % 128) as u8 | 128);
            n /= 128;
        }
        out.push(n as u8);
    }
    /// The first size and the limit in the section `body`: one memory, which is not shared.
    fn limits(body: &[u8]) -> Option<(u32, Option<u32>)> {
        let mut at = 2;
        let first = number(body, &mut at)?;
        let most = match body {
            [1, 0, ..] => None,
            [1, 1, ..] => Some(number(body, &mut at)?),
            _ => return None,
        };
        (at == body.len()).then_some((first, most))
    }
    let mut at = 8;
    while let Some(&id) = module.get(at) {
        let start = at;
        at += 1;
        let Some(size) = number(module, &mut at) else { return };
        let end = at + size as usize;
        if id == MEMORY {
            let Some((first, most)) = module.get(at..end).and_then(limits) else { return };
            if most.is_none_or(|m| m > pages) {
                let mut body = vec![1, 1];
                put(first, &mut body);
                put(pages.max(first), &mut body);
                let mut section = vec![MEMORY];
                put(body.len() as u32, &mut section);
                section.extend(body);
                module.splice(start..end, section);
            }
            return;
        }
        at = end;
    }
}

#[cfg(test)]
mod tests {
    use super::limit_memory;

    #[test]
    fn a_memory_gets_a_limit_and_never_a_higher_one() {
        let module = |section: &[u8]| [b"\0asm\x01\0\0\0\x01\x01\0", section, b"\x0a\x01\0"].concat();
        let limited = |section: &[u8], pages| {
            let mut m = module(section);
            limit_memory(&mut m, pages);
            m
        };
        let bound = module(&[5, 5, 1, 1, 2, 0xac, 2]);
        assert_eq!(limited(&[5, 3, 1, 0, 2], 300), bound);
        assert_eq!(limited(&[5, 6, 1, 1, 2, 0x80, 0x80, 4], 300), bound);
        assert_eq!(limited(&[5, 5, 1, 1, 2, 0xac, 2], 65536), bound);
        // It starts with more: that is its limit then.
        assert_eq!(limited(&[5, 3, 1, 0, 9], 4), module(&[5, 4, 1, 1, 9, 9]));
        // A shared one, none, and what is cut off stay as they are.
        for other in [&[5, 4, 1, 3, 2, 9][..], &[], &[5, 9, 1, 0]] {
            assert_eq!(limited(other, 1), module(other));
        }
    }
}
