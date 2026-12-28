//! The names of the library, which no program declares (docs/LANGUAGE.md 4.1): whatever the compiler writes or looks for by name is there
//! once. A program does not have to import a module for its names to be taken.

use vow_core::{Diag, Span};

use crate::{codes, Globals, Lookup, Vis};

/// What a driver knows of the library without reading it. A module is named like `crypto/sha2.vow`.
#[derive(Clone, Copy, Debug)]
pub struct LibraryNames {
    /// The module that declares a name.
    pub module: fn(&str) -> Option<&'static str>,
    /// Whether a program can import a module.
    pub can_import: fn(&str) -> bool,
    /// Whether a text is that of a module. A file with this text may declare the names in it, whatever its path is.
    pub is_text: fn(&str) -> bool,
}

const COPY: &str = "and this file is an edited copy of its std/";

/// Whether `d` is the error of an edited copy.
pub(crate) fn is_of_a_copy(d: &Diag) -> bool {
    d.code == codes::DUPLICATE_DECL && d.message.contains(COPY)
}

/// Whether `name` is `of` and something after a full stop.
fn is_under(name: &str, of: &str) -> bool {
    name.strip_prefix(of).is_some_and(|rest| rest.starts_with('.'))
}

impl Globals {
    /// From now on, a file that is not the library's may not declare one of `names` (`E1003`).
    pub fn reserve_names(&mut self, names: LibraryNames) {
        self.library_names = Some(names);
    }

    /// Says that `file` is where the library keeps `module`: somebody reads or edits the library itself.
    pub fn is_at(&mut self, file: u32, module: &'static str) {
        self.edited.insert(file, module);
    }

    /// Whether somebody said so ([`Globals::is_at`]).
    pub(crate) fn is_at_module(&self, file: u32) -> bool {
        self.edited.contains_key(&file)
    }

    /// Notes what `src`, the text of `file`, is.
    pub(crate) fn note_text(&mut self, file: u32, src: &str) {
        let same = self.library_names.is_some_and(|n| !self.library.contains(&file) && (n.is_text)(src));
        if same {
            self.copies.insert(file);
        } else {
            self.copies.remove(&file);
        }
    }

    /// A name like `name` that neither the program nor the library has. `later`: whether the rest of the file declares one.
    fn free_name(&self, name: &str, later: &dyn Fn(&str) -> bool) -> String {
        let mut other = format!("my_{name}");
        while self.is_taken(&other) || self.library_names.is_some_and(|l| (l.module)(&other).is_some()) || later(&other) {
            other.insert_str(0, "my_");
        }
        other
    }

    /// Reports `name`, which the file of `vis` declares at `span`, if it is one of the library. Whether it is. `written`: the name stands
    /// there itself, and does not come with another declaration, as a constructor does.
    pub(crate) fn is_of_library(
        &mut self,
        (name, span, written): (&str, Span, bool),
        vis: Vis,
        later: &dyn Fn(&str) -> bool,
        diags: &mut Vec<Diag>,
    ) -> bool {
        if self.library.contains(&vis.file) {
            return false;
        }
        // In `extern "C"` these are types of C, whatever a program declares, so nothing else can have their names.
        if let Some((word, what)) = crate::C_WORDS.iter().find(|(word, _)| *word == name) {
            let message = format!("duplicate declaration: expected a new name, found `{word}`, a word of `extern \"C\"`: {what}");
            let other = self.free_name(word, later);
            diags.push(Diag::new(codes::DUPLICATE_DECL, span, message).note(format!("hint: call yours another name, such as `{other}`")));
            return true;
        }
        let Some(library) = self.library_names.filter(|_| !self.copies.contains(&vis.file)) else { return false };
        let Some(module) = (library.module)(name) else { return false };
        if let Some(module) = self.edited.get(&vis.file) {
            // The error is one for the whole file.
            if !diags.iter().any(is_of_a_copy) {
                let message = format!("duplicate declaration: `{name}` is a name of the library, {COPY}{module}");
                let build = "this `vow` has another text of that file built in; build it again to check this one";
                let own = format!("hint: a file of your own needs other names, or a place that does not end in `std/{module}`");
                diags.push(Diag::new(codes::DUPLICATE_DECL, span, message).note(build.to_string()).note(own));
            }
            return true;
        }
        // What belongs to a type that has its error, such as a constructor, gets none of its own.
        let said = |d: &Diag| d.code == codes::DUPLICATE_DECL && d.message.split('`').nth(1).is_some_and(|n| is_under(name, n));
        if !written && diags.iter().any(said) {
            return true;
        }
        let there = matches!(self.lookup(name, vis), Lookup::Found(_)) || self.is_interface(name);
        let import = match (library.can_import)(module) {
            _ if there => "use what is there".to_string(),
            true => format!("`import \"std/{module}\";` and use what is there"),
            false => String::new(),
        };
        // A function of an instance has no name that could be another one.
        let other = (!self.is_member(name)).then(|| format!("call yours another name, such as `{}`", self.free_name(name, later)));
        let ways: Vec<String> = [Some(import).filter(|i| !i.is_empty()), other].into_iter().flatten().collect();
        let message = format!("duplicate declaration: expected a new name, found `{name}`, which the library declares in std/{module}");
        diags.push(Diag::new(codes::DUPLICATE_DECL, span, message).note(format!("hint: {}", ways.join(", or "))));
        true
    }

    /// Each name that a file declared, with the number of the file. An interface has one, too.
    pub fn declared(&self) -> impl Iterator<Item = (&str, u32)> {
        let globals = self.map.iter().filter_map(|(n, (_, file))| Some((n.as_str(), (*file)?)));
        globals.chain(self.interfaces.iter().map(|(n, i)| (n.as_str(), i.file)))
    }
}
