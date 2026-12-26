//! Declarations that were checked before and that a checker reads only when it first needs them.
//!
//! A checker that starts with a program of which most is known (`crates/cache`) has the names of all of it at once.
//! What stands behind a name costs time to read and to register, and most names are never looked up. So a checker
//! asks for a declaration through this trait at the moment when it would find it in its table.

use std::rc::Rc;

use crate::{Decl, Name};

/// Checked declarations in their elaborated form. **Trusted**, as the argument of the checkers' `assume` is: what a
/// name stands for has to be what the checker accepted in an environment where everything it mentions meant the same.
///
/// Every name that a declaration brings has a place of its own: a data type, each of its constructors, a function,
/// its lemma `f.unfold`, each member of a group.
pub trait Later {
    /// Where `name` is, a number below [`Later::places`]. `None` if no declaration has it, or none that the program
    /// declares before what is checked now.
    fn place(&self, name: &str) -> Option<usize>;

    fn places(&self) -> usize;

    /// The declaration that brings the name at `place`. A member of a group has the whole group. `None` if it cannot
    /// be read: then nothing that was found out since is worth anything, and who uses the checker has to ask.
    fn decl(&self, place: usize) -> Option<Rc<Decl>>;

    /// The declaration at `place` was read, and a checker refused to register it.
    fn refused(&self, place: usize);

    /// The names of the declarations that [`Later::place`] finds, but not those of constructors and
    /// of lemmas `f.unfold`.
    fn names(&self) -> Vec<&Name>;

    /// Those of them that are axioms, in the order of the program.
    fn axioms(&self) -> Vec<&Name>;

    /// Those that say something without a proof: axioms, and what the compiler, the host or C has. In the order of the program.
    fn assumed(&self) -> Vec<&Name>;

    /// Those that the host sees: `extern` and `export`.
    fn linked(&self) -> Vec<&Name>;
}

/// Names in the order of the program: those of `later`, and among them `own`, each with how many of `later` there were when it was
/// declared.
pub fn in_order(later: &[&Name], own: &[(usize, Name)]) -> Vec<Name> {
    let mut out = Vec::with_capacity(later.len() + own.len());
    let mut from = 0;
    for (before, name) in own {
        let to = (*before).clamp(from, later.len());
        out.extend(later[from..to].iter().map(|n| (*n).clone()));
        out.push(name.clone());
        from = to;
    }
    out.extend(later[from..].iter().map(|n| (*n).clone()));
    out
}

/// The names that `d` brings, those of its constructors and lemmas included.
pub fn brings(d: &Decl) -> Vec<Name> {
    let mut out: Vec<Name> = d.names().cloned().collect();
    if let Decl::Data(d) = d {
        out.extend(d.ctors.iter().map(|c| Name::from(format!("{}.{}", d.name, c.name))));
    }
    out.extend(d.fns().filter(|f| f.decreases.is_some()).map(|f| Name::from(format!("{}{}", f.name, crate::builtins::UNFOLD_SUFFIX))));
    out
}
