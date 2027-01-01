//! The table of checked globals.

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use vow_core::builtins::{HANDLES, SEQUENCES};
use vow_core::later::{brings, Later};
use vow_core::{Arith, DataDecl, Decl, Name, NoFunction, TermRef};

use crate::ends::Group;
use crate::sought::Sought;
use crate::structural::Former;
use crate::suggest::Mentioned;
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
    /// `at`: its place in the type.
    Ctor { data: Name, bare: Name, at: usize, params: usize, fields: usize },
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

pub(crate) type Table = HashMap<Name, Global, Fast>;

/// Hashing for the names of the globals, which every step of an evaluation looks up: eight letters at a time, and the same in every run.
#[derive(Clone, Copy, Default)]
pub(crate) struct Fast;

#[derive(Default)]
pub(crate) struct FastHasher(u64);

impl std::hash::BuildHasher for Fast {
    type Hasher = FastHasher;
    fn build_hasher(&self) -> FastHasher {
        FastHasher::default()
    }
}

impl std::hash::Hasher for FastHasher {
    fn finish(&self) -> u64 {
        // The table goes by the low bits, and the high ones are mixed best.
        self.0.rotate_left(26)
    }
    fn write(&mut self, bytes: &[u8]) {
        let (chunks, last) = bytes.as_chunks();
        let mut take = |n: u64| self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x517c_c1b7_2722_0a95);
        chunks.iter().for_each(|c| take(u64::from_le_bytes(*c)));
        take(last.iter().fold(1, |n, b| n << 8 | u64::from(*b)));
    }
}

/// The value of a function without parameters, and what it takes to compute it where nothing is known yet: how many steps, and how many
/// levels.
#[derive(Clone)]
pub(crate) struct Constant {
    pub value: V,
    pub steps: u64,
    pub depth: u32,
    /// How many constructors, numbers and strings it has, 0 if it is not to be kept, and how many parts with the types that are in it.
    pub parts: u32,
    pub all: u32,
}

/// Values of functions without parameters, so that the next declaration need not compute them. It pays the same steps and levels as one
/// that computes them (`Ev::constant`): whether a value is here changes nothing but the time. They are of the globals where they were
/// computed, so a clone, in which a function can be another one, starts without them.
#[derive(Default)]
struct Constants {
    known: RefCell<HashMap<Name, Constant, Fast>>,
    parts: Cell<u32>,
    /// Which parameters of a function are proofs that two truth values are equal (auto.rs). It takes no steps to find out.
    proofs: RefCell<HashMap<Name, Rc<[bool]>, Fast>>,
    /// Whether a type is without a function if its arguments are, by the name of the type or type function (hidden.rs).
    free: RefCell<Free>,
}

/// What is known of types, and which of it was found since the first of those that are not finished.
type Free = (HashMap<(Name, NoFunction), bool, Fast>, Vec<(Name, NoFunction)>);

impl Clone for Constants {
    fn clone(&self) -> Self {
        Constants::default()
    }
}

/// The globals by name: those that were declared here, and those that are read from elsewhere when they are first asked
/// for ([`Later`]). A clone shares the table until one of the two declares something.
#[derive(Clone, Default)]
pub(crate) struct Globals {
    here: Rc<Table>,
    before: Option<Before>,
    constants: Constants,
    /// What was looked for by name since [`crate::Env::check_decl`] began. The copies that it makes ask for the same declaration.
    pub sought: Rc<Sought>,
    /// What the bodies of functions mention. All copies have the same.
    pub mentioned: Rc<Mentioned>,
}

/// See [`Globals`].
#[derive(Clone)]
struct Before {
    /// What every environment has from the start and, while a declaration is registered, what was declared here so far: it
    /// can stand on both. Of the declarations that wait for this one it knows nothing: they come after it.
    around: Vec<Rc<Table>>,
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
    fn get(&self, place: usize, here: &Rc<Table>) -> Option<&Global> {
        let cell = self.read.get(place)?;
        if cell.get().is_none() {
            for (p, g) in self.register(place, here).unwrap_or_default() {
                // One that is there already says the same.
                let _ = self.read.get(p)?.set(Some(g));
            }
        }
        cell.get_or_init(|| None).as_ref()
    }

    fn register(&self, place: usize, here: &Rc<Table>) -> Option<Vec<(usize, Global)>> {
        let decl = self.from.decl(place)?;
        let places: Vec<usize> = brings(&decl).iter().filter_map(|n| self.from.place(n)).collect();
        // A long chain of declarations gets here once for each, one in the other.
        let first = self.busy.borrow().is_empty();
        let around = self.around.iter().chain(first.then_some(here)).cloned().collect();
        let before = Before { around, ..self.clone() };
        self.busy.borrow_mut().extend(&places);
        let alone = crate::assume::alone(Globals { before: Some(before), ..Globals::default() }, &decl);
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

    /// The value of the function `name` without parameters, if it is known.
    pub fn constant(&self, name: &str) -> Option<Constant> {
        self.constants.known.borrow().get(name).cloned()
    }

    /// Keeps the value of `name`, if all that are kept have at most `most` parts then.
    pub fn keep(&self, name: &Name, c: &Constant, most: u32) {
        let parts = self.constants.parts.get() + c.all;
        if parts <= most && self.constants.known.borrow_mut().insert(name.clone(), c.clone()).is_none() {
            self.constants.parts.set(parts);
        }
    }

    /// Which parameters of the global `name` are proofs, as `find` says the first time.
    pub fn proofs(&self, name: &str, find: impl FnOnce(&Global) -> Rc<[bool]>) -> Rc<[bool]> {
        if let Some(known) = self.constants.proofs.borrow().get(name) {
            return known.clone();
        }
        let Some(g) = self.get(name) else { return Rc::from([]) };
        let found = find(g);
        self.constants.proofs.borrow_mut().insert(name.into(), found.clone());
        found
    }

    /// Whether the type or type function `name` is without a function if its arguments are, as `find` says the first time. What needs itself,
    /// also by way of others, holds if it does when that is taken to hold.
    pub fn holds(&self, name: &Name, what: NoFunction, find: impl FnOnce() -> bool) -> bool {
        let (key, free) = ((name.clone(), what), &self.constants.free);
        if let Some(known) = free.borrow().0.get(&key) {
            return *known;
        }
        let before = {
            let (known, taken) = &mut *free.borrow_mut();
            known.insert(key.clone(), true);
            taken.push(key.clone());
            taken.len() - 1
        };
        let found = find();
        let (known, taken) = &mut *free.borrow_mut();
        if !found {
            // What was found to hold since then may hold only if this does.
            taken.drain(before..).for_each(|k| _ = known.remove(&k));
            known.insert(key, false);
        } else if before == 0 {
            taken.clear();
        }
        found
    }

    pub fn insert(&mut self, name: Name, g: Global) {
        if self.here.contains_key(&name) {
            self.constants = Constants::default();
        }
        Rc::make_mut(&mut self.here).insert(name, g);
    }

    /// Takes back what was declared here.
    pub fn remove(&mut self, name: &str) {
        self.constants = Constants::default();
        Rc::make_mut(&mut self.here).remove(name);
    }

    /// One that was declared here, to say what was left open. What has a value already is not made another one.
    pub fn get_mut(&mut self, name: &str) -> Option<&mut Global> {
        self.constants.proofs.take();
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
        (_, Some(Decl::TypeConst(_))) if SEQUENCES.contains(&name) => Former::Vector,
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
