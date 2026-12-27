//! What the kernel looked for by a name that no declaration mentions: the laws and lemmas of `auto` (LANGUAGE.md 8.2, 8.3) and the
//! functions that a form finds by a type (3.7). Whether a declaration checks, and as what, depends on those that there are and on
//! those that there are not. So a cache keeps these questions with a result, and uses it only where the answers are the same.
//!
//! All of them have one rule for where the answer may stand: in the file of the declaration, or in the file of what it is about.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use vow_core::Name;

use crate::laws::LAWS;

/// What was asked about one function or type `f`.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct Asked {
    /// Each of `f_nonneg`, `f_lo`, `f_hi` and `f_is`.
    pub usual: bool,
    /// All lemmas `f_..`.
    pub lemmas: bool,
    /// Declarations by their whole names.
    pub names: BTreeSet<Name>,
}

impl Asked {
    /// Whether `law`, whose name starts with `f` and `_`, is an answer. `lemma`: its result may be an equation.
    pub fn wants(&self, f: &str, law: &str, lemma: bool) -> bool {
        let usual = || law.strip_prefix(f).and_then(|l| l.strip_prefix('_')).is_some_and(|l| LAWS.contains(&l));
        self.lemmas && lemma || self.usual && usual() || self.names.contains(law)
    }
}

/// By what it is about.
pub type Questions = BTreeMap<Name, Asked>;

/// The questions of the declaration that is being checked.
#[derive(Default)]
pub(crate) struct Sought(RefCell<Questions>);

impl Sought {
    fn about(&self, f: &str, note: impl FnOnce(&mut Asked)) {
        let mut all = self.0.borrow_mut();
        match all.get_mut(f) {
            Some(asked) => note(asked),
            None => note(all.entry(f.into()).or_default()),
        }
    }

    pub fn usual(&self, f: &str) {
        self.about(f, |a| a.usual = true);
    }

    pub fn lemmas(&self, f: &str) {
        self.about(f, |a| a.lemmas = true);
    }

    pub fn name(&self, f: &str, name: &str) {
        self.about(f, |a| {
            if !a.names.contains(name) {
                a.names.insert(name.into());
            }
        });
    }

    pub fn take(&self) -> Questions {
        self.0.take()
    }
}
