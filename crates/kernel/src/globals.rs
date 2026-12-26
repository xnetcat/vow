//! The table of checked globals.

use std::cell::{OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use vow_core::builtins::{HANDLES, VEC};
use vow_core::later::{brings, Later};
use vow_core::{Arith, DataDecl, Decl, Name, TermRef};

use crate::ends::Group;
use crate::structural::Former;
use crate::value::V;

/// A builtin `i64` operation (LANGUAGE.md section 5.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    ShrU,
    ShrS,
    Eq,
    Lt,
    Le,
    Ctz,
    /// Whether the exact result fits.
    Fits(Arith),
    /// The operation with a proof that it does, or that stops the program when it does not.
    Exact(Arith),
    OrStop(Arith),
}

impl Op {
    pub fn arity(self) -> usize {
        match self {
            Op::Div | Op::Rem | Op::Exact(_) => 3,
            Op::Ctz => 1,
            _ => 2,
        }
    }
}

#[derive(Clone)]
pub(crate) enum Kind {
    /// A data type with this many parameters. Its constructors are in `Global::decl`.
    /// `carried`: see `structural::carried`.
    Data { params: usize, carried: Rc<[bool]> },
    /// A constructor of `data`, with its bare name and its data type's parameter count.
    Ctor { data: Name, bare: Name, params: usize, fields: usize },
    /// A total function. `body` is `None` while the body is being checked or when it
    /// failed to check: then the function never unfolds. `rec_arg` is the structurally
    /// decreasing parameter of a recursive function.
    Fn {
        arity: usize,
        body: Option<TermRef>,
        rec_arg: Option<usize>,
        /// As of a [`Kind::Proc`].
        group: Option<Rc<Group>>,
    },
    /// A procedure. Never unfolds.
    Proc {
        arity: usize,
        /// Of a member of a `rec` that checked: which members call which, for [`crate::Env::endless`] and
        /// [`crate::Env::depth`].
        group: Option<Rc<Group>>,
    },
    /// A user axiom.
    Axiom,
    /// A constant with no computational content: `i64`, or a data type whose
    /// constructors failed to check (and the data type itself while its constructors
    /// are being checked).
    Opaque,
    /// An `i64` operation that computes on literals.
    Builtin(Op),
}

#[derive(Clone)]
pub(crate) struct Global {
    /// The type, as a closed value.
    pub ty: V,
    pub kind: Kind,
    /// The elaborated declaration, once fully checked. Constructors share their data
    /// type's declaration. `None` for primitive builtins and data types registered only
    /// by their signature. A `fn` or `proc` registered by its signature (while being
    /// checked, or after its body failed) holds that signature with `checked == false`,
    /// so its `ref` parameters stay known to the ownership checker of its callers.
    pub decl: Option<Rc<Decl>>,
    /// Whether the declaration (or builtin) checked completely.
    pub checked: bool,
}

/// The globals by name: those that were declared here, and those that are read from elsewhere when they are first asked
/// for ([`Later`]). A clone shares the table until one of the two declares something.
#[derive(Clone, Default)]
pub(crate) struct Globals {
    here: Rc<HashMap<Name, Global>>,
    before: Option<Before>,
}

/// See [`Globals`].
#[derive(Clone)]
struct Before {
    /// What every environment has from the start and, while a declaration is registered, what was declared here so far: it
    /// can stand on both. Of the declarations that wait for this one it knows nothing: they come after it.
    around: Vec<Rc<HashMap<Name, Global>>>,
    from: Rc<dyn Later>,
    /// By place. `None` in a cell: it cannot be read.
    read: Rc<[OnceCell<Option<Global>>]>,
    /// The places of what is being registered, which is not there yet.
    busy: Rc<RefCell<HashSet<usize>>>,
}

impl Before {
    fn place(&self, name: &str) -> Option<usize> {
        self.from.place(name).filter(|p| !self.busy.borrow().contains(p))
    }

    fn around(&self, name: &str) -> Option<&Global> {
        self.around.iter().find_map(|t| t.get(name))
    }

    /// The global at `place`. The first time its declaration is read and registered as [`crate::Env::assume_decl`]
    /// does it, in an environment that has all but this declaration.
    fn get(&self, place: usize, here: &Rc<HashMap<Name, Global>>) -> Option<&Global> {
        let cell = self.read.get(place)?;
        if cell.get().is_none() {
            for (p, g) in self.register(place, here).unwrap_or_default() {
                // One that is there already says the same.
                let _ = self.read.get(p)?.set(Some(g));
            }
        }
        cell.get_or_init(|| None).as_ref()
    }

    fn register(&self, place: usize, here: &Rc<HashMap<Name, Global>>) -> Option<Vec<(usize, Global)>> {
        let decl = self.from.decl(place)?;
        let places: Vec<usize> = brings(&decl).iter().filter_map(|n| self.from.place(n)).collect();
        // A long chain of declarations gets here once for each, one in the other.
        let first = self.busy.borrow().is_empty();
        let around = self.around.iter().chain(first.then_some(here)).cloned().collect();
        let before = Before { around, ..self.clone() };
        self.busy.borrow_mut().extend(&places);
        let alone = crate::assume::alone(Globals { here: Rc::default(), before: Some(before) }, &decl);
        places.iter().for_each(|p| _ = self.busy.borrow_mut().remove(p));
        let table = alone.map(|g| Rc::unwrap_or_clone(g.here));
        let found: Option<Vec<_>> = table.map(|t| t.into_iter().filter_map(|(n, g)| Some((self.from.place(&n)?, g))).collect());
        if !found.as_ref().is_some_and(|f| f.iter().any(|(p, _)| *p == place)) {
            self.from.refused(place);
        }
        found
    }
}

impl Globals {
    /// Those of `from`, beside those that are here.
    pub fn after(&mut self, from: Rc<dyn Later>) {
        let read = (0..from.places()).map(|_| OnceCell::new()).collect();
        // They stay here, too: what is asked for most is found at once.
        let around = vec![self.here.clone()];
        self.before = Some(Before { around, from, read, busy: Rc::default() });
    }

    /// What is read when it is first asked for.
    pub fn before(&self) -> Option<&dyn Later> {
        self.before.as_ref().map(|b| &*b.from)
    }

    pub fn get(&self, name: &str) -> Option<&Global> {
        if let Some(g) = self.here.get(name) {
            return Some(g);
        }
        let before = self.before.as_ref()?;
        before.around(name).or_else(|| before.get(before.place(name)?, &self.here))
    }

    pub fn contains_key(&self, name: &str) -> bool {
        self.here.contains_key(name) || self.before.as_ref().is_some_and(|b| b.around(name).is_some() || b.place(name).is_some())
    }

    /// Whether `name` is declared and checked completely. Nothing is read for that.
    pub fn is_checked(&self, name: &str) -> bool {
        match self.here.get(name) {
            Some(g) => g.checked,
            None => match self.before.as_ref().and_then(|b| b.around(name)) {
                Some(g) => g.checked,
                None => self.contains_key(name),
            },
        }
    }

    pub fn insert(&mut self, name: Name, g: Global) {
        Rc::make_mut(&mut self.here).insert(name, g);
    }

    /// Takes back what was declared here.
    pub fn remove(&mut self, name: &str) {
        Rc::make_mut(&mut self.here).remove(name);
    }

    /// One that was declared here.
    pub fn get_mut(&mut self, name: &str) -> Option<&mut Global> {
        Rc::make_mut(&mut self.here).get_mut(name)
    }

    /// The names of all but some constructors and lemmas `f.unfold`: those of what was not read yet may be left out.
    pub fn names(&self) -> impl Iterator<Item = &Name> {
        self.iter().map(|(n, _)| n).chain(self.before.iter().flat_map(|b| b.from.names()))
    }

    /// All but those that are read when they are asked for.
    pub fn iter(&self) -> impl Iterator<Item = (&Name, &Global)> {
        let around = self.before.iter().flat_map(|b| b.around.iter().flat_map(|t| t.iter()));
        self.here.iter().chain(around.filter(|(n, _)| !self.here.contains_key(&**n)))
    }
}

/// What the global `name` means for the positivity of a data type that mentions it. Only the
/// builtin types count, not declarations of the program that have their names.
pub(crate) fn former(globals: &Globals, name: &str) -> Former {
    let Some(g) = globals.get(name) else { return Former::Other };
    match (&g.kind, g.decl.as_deref()) {
        (Kind::Data { carried, .. }, _) => Former::Data(carried.clone()),
        (_, Some(Decl::TypeConst(_))) if name == VEC => Former::Vector,
        (_, Some(Decl::TypeConst(_))) if HANDLES.contains(&name) => Former::Handle,
        _ => Former::Other,
    }
}

pub(crate) fn data_decl(g: &Global) -> Option<&DataDecl> {
    match g.decl.as_deref() {
        Some(Decl::Data(d)) => Some(d),
        _ => None,
    }
}
