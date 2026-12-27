//! What the kernel looked for by names that a declaration does not mention ([`vow_kernel::Env::sought`]), and what it finds now.
//!
//! `auto` tries all lemmas `f_..` about a function `f` of a goal, within fixed limits (LANGUAGE.md 8.3). So a lemma that is new can
//! make it find a proof, or miss one that it found before. What a search will ask for is not known before it runs. An
//! entry therefore holds the questions, and the hash of the answers there were: the names, and what the statements mean. It counts
//! only where the answers are the same now. The key of a declaration does not depend on this, and one without a search asks nothing.
//!
//! A proof that nobody uses says nothing to a search, so the answer about a lemma leaves it out.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use vow_core::{AxiomDecl, Decl, FnKind, Name, Term, TermRef};
use vow_kernel::{decl_hash, sha256, Questions};

use crate::unit::{Reader, Writer};
use crate::{ser, CachedEnv, Hash};

pub(crate) fn write(q: &Questions, w: &mut Writer) {
    w.u32(q.len());
    for (of, asked) in q {
        w.bytes(of.as_bytes());
        w.0.push(u8::from(asked.usual) | u8::from(asked.lemmas) << 1);
        w.u32(asked.names.len());
        asked.names.iter().for_each(|n| w.bytes(n.as_bytes()));
    }
}

pub(crate) fn read(r: &mut Reader) -> Option<Questions> {
    let all = r.list(|r| {
        let (of, how) = (r.name()?, r.u8()?);
        let names: BTreeSet<Name> = r.list(Reader::name)?.into_iter().collect();
        (how < 4).then_some((of, vow_kernel::Asked { usual: how & 1 != 0, lemmas: how & 2 != 0, names }))
    })?;
    Some(all.into_iter().collect())
}

/// Adds the questions of `more` to `all`.
pub(crate) fn join(all: &mut Questions, more: &Questions) {
    for (of, asked) in more {
        match all.get_mut(of) {
            Some(a) => {
                a.usual |= asked.usual;
                a.lemmas |= asked.lemmas;
                a.names.extend(asked.names.iter().filter(|n| !a.names.contains(*n)).cloned().collect::<Vec<_>>());
            }
            None => {
                all.insert(of.clone(), asked.clone());
            }
        }
    }
}

/// Whether `name` is `f_g` for some `f`.
pub(crate) fn has_head(name: &str) -> bool {
    name.rsplit('.').next().is_some_and(|last| last.contains('_'))
}

/// In the place of the hash of answers where there are none.
pub(crate) const NOTHING: Hash = [0; 32];

/// What a search can find under a name.
#[derive(Clone)]
pub(crate) struct Found {
    pub file: u32,
    /// The statement of what may be a lemma, as an axiom.
    pub states: Option<Rc<Decl>>,
    /// The hash of that once it was asked for, and whether everything in it checked.
    hash: Option<(Hash, bool)>,
}

/// Those that were declared here, by name.
pub(crate) type Here = BTreeMap<Name, Found>;

/// Whether `name`, which starts with `f_`, is about `f`, which has `len` bytes: the point of a module stands before it.
pub(crate) fn has_head_of(name: &str, len: usize) -> bool {
    !name[len..].contains('.')
}

impl CachedEnv {
    /// `name` of the checked `d` as the lemma that a search may take it for, or `None` if its result is a value of a type
    /// that is declared, and not an equation.
    fn states(&self, d: &Decl, name: &Name) -> Option<Rc<Decl>> {
        if !has_head(name) {
            return None;
        }
        let pis = |ty: TermRef| Rc::new(Decl::Axiom(AxiomDecl { name: name.clone(), ty, span: d.span() }));
        let ty = match d {
            Decl::Axiom(a) => a.ty.clone(),
            _ => {
                let f = d.fns().find(|f| f.name == *name).filter(|f| f.kind == FnKind::Total)?;
                f.params.iter().rev().fold(f.ret.clone(), |cod, p| {
                    let (mult, name, ty) = (p.mult, p.name.clone(), p.ty.clone());
                    Rc::new(Term::Pi { mult, name, dom: ty, cod, span: f.span })
                })
            }
        };
        let mut head = &ty;
        while let Term::Pi { cod: inner, .. } | Term::App { fun: inner, .. } = &**head {
            head = inner;
        }
        let value = match &**head {
            Term::Type { .. } => true,
            Term::Global { name, .. } => matches!(self.env.decl(name), Some(Decl::Data(_) | Decl::TypeConst(_))),
            _ => false,
        };
        (!value).then(|| pis(ty))
    }

    /// `d` is there from now on.
    pub(crate) fn found_from_now_on(&mut self, d: &Decl) {
        for name in d.names() {
            if !self.here.contains_key(name) {
                let found = Found { file: d.span().file, states: self.states(d, name), hash: None };
                self.here.insert(name.clone(), found);
            }
        }
    }

    /// The file of what has `name`.
    fn file_of(&self, name: &str) -> Option<u32> {
        let here = self.here.get(name).map(|f| f.file);
        here.or_else(|| self.span_of(name).map(|s| s.file)).or_else(|| self.recall.as_ref()?.file(name))
    }

    /// What `name` says to a search, and whether it and all it names checked. `None` when it is not declared.
    fn says(&mut self, name: &str) -> Option<(Hash, bool)> {
        let Some(found) = self.here.get(name) else {
            return self.units.as_ref()?.says(name).map(|h| (h, true));
        };
        if let Some(known) = found.hash {
            return Some(known);
        }
        let says = match found.states.clone() {
            Some(d) => {
                let (h, sure) = self.statement(&d);
                (h, sure && self.sem.contains_key(&*self.owner(name)))
            }
            None => self.revision(name),
        };
        if let Some(found) = self.here.get_mut(name) {
            found.hash = Some(says);
        }
        Some(says)
    }

    /// [`CachedEnv::says`] of what was declared here, if it may be a lemma.
    pub(crate) fn as_lemma(&mut self, name: &str) -> Option<(Hash, bool)> {
        self.here.get(name)?.states.as_ref()?;
        self.says(name)
    }

    /// The meaning of a statement, and whether all that it names has one.
    fn statement(&mut self, d: &Decl) -> (Hash, bool) {
        let mut names = ser::deps(d);
        names.extend(ser::implicit_deps(d));
        let mut sure = true;
        let means: BTreeMap<Name, Hash> = names
            .into_iter()
            .map(|n| {
                let (h, s) = self.revision(&n);
                sure &= s;
                (n, h)
            })
            .collect();
        (decl_hash(d, &|n| means.get(n).copied()), sure)
    }

    /// The hash of what the kernel finds now when it asks `q` for a goal in the file `file`, and whether all of that checked. With
    /// `others` only what is in other files. The same hash for all that find nothing.
    pub(crate) fn answers(&mut self, q: &Questions, file: u32, others: bool) -> (Hash, bool) {
        let mut b = Writer::default();
        let mut sure = true;
        let units = self.units.clone();
        for (of, asked) in q {
            let mut names: BTreeSet<Name> = asked.names.clone();
            if asked.usual || asked.lemmas {
                let start = Name::from(format!("{of}_"));
                let here = self.here.range(start.clone()..).take_while(|(n, _)| n.starts_with(&*start));
                let here = here.filter(|(n, f)| has_head_of(n, of.len()) && asked.wants(of, n, f.states.is_some()));
                names.extend(here.map(|(n, _)| n.clone()));
                if let Some(units) = &units {
                    names.extend(units.names_about(of).filter(|(n, lemma)| asked.wants(of, n, *lemma)).map(|(n, _)| n));
                }
            }
            if names.is_empty() {
                continue;
            }
            let about = self.file_of(of);
            for n in names {
                // As `is_law` in the kernel: in the file of the goal, or in that of what it is about.
                let at = self.file_of(&n);
                if at.is_none() || at == Some(file) && others || at != Some(file) && at != about {
                    continue;
                }
                let Some((says, s)) = self.says(&n) else { continue };
                sure &= s;
                b.bytes(n.as_bytes());
                b.0.extend_from_slice(&says);
            }
        }
        (if b.0.is_empty() { NOTHING } else { sha256(&b.0) }, sure)
    }
}
