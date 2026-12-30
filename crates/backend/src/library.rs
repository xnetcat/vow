//! Programs as libraries for C (docs/FFI.md): object files, archives of one, and shared libraries.
//!
//! Such a program is a [`Program`] whose `main` does nothing but call an import with the name
//! [`vow_ir::foreign::LIBRARY`], which gets every function that C may call as a [`Pass::Function`]. So the passes
//! know that these functions are called from outside, and the code around each is the one that C needs for
//! calling back. It has no start of its own. Instead each function first makes sure that
//! the runtime is there, and holds a lock until it returns: the program has one memory and no threads.
//!
//! ```text
//! enter   if this thread holds the lock already (C called back): one more level
//!         otherwise take the lock; the very first time, set the memory up
//! leave   one level less; at the last one write out what `print` holds back, and give the lock back
//! ```
//!
//! What the code of a library refers to is all within itself, but for its *data*: a table of pointers to
//! functions of other libraries, and zeros behind it. In a shared library both are at a known distance (`elfdyn.rs`, `macho.rs`).
//! In an object file they are sections, and a list for the linker says which instructions refer to them (`object.rs`).

use crate::cabi::Imports;
use vow_ir::foreign::Pass;
use vow_ir::{Import, Program};

/// What to make in place of an executable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// An object file (`.o`), for the linker of C.
    Object,
    /// An archive with it (`.a`).
    Archive,
    /// A shared library (`.so`, `.dylib`).
    Shared,
}

/// For a program that is a library.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Library {
    pub kind: Kind,
    /// The name of the file, by which programs that are linked with a shared library find it.
    pub name: String,
    /// The names in C of the functions, in the order in which the import has them.
    pub symbols: Vec<String>,
}

/// Whether `import` stands for the functions that C may call.
pub(crate) fn is_list(import: &Import) -> bool {
    import.name == vow_ir::foreign::LIBRARY && import.c.is_some()
}

/// The functions of a library, by their numbers, to which C lends memory of its own ([`Pass::Memory`]). If there is one, an access may be
/// anywhere, so the tests are left out that ask whether it is in the memory of the program: in code without optimisation, with
/// `Options::bounds_checks` and in the runtime. Whoever needs these tests has to refuse a program for which this is not empty.
pub fn lent_memory(program: &Program) -> Vec<usize> {
    let lent = |a: &Pass| matches!(a, Pass::Function(e) if e.args.contains(&Pass::Memory));
    let functions = program.imports.iter().filter(|i| is_list(i)).flat_map(|i| &i.c).flat_map(|c| &c.args);
    functions.enumerate().filter(|(_, a)| lent(a)).map(|(k, _)| k).collect()
}

pub(crate) fn is_lent_memory(program: &Program) -> bool {
    !lent_memory(program).is_empty()
}

/// How many functions the library has, or `None` if the program is none.
pub(crate) fn functions(program: &Program) -> Option<usize> {
    let list = program.imports.iter().find(|i| is_list(i))?;
    Some(list.c.iter().flat_map(|c| &c.args).filter(|a| matches!(a, Pass::Function(_))).count())
}

/// The state that `enter` and `leave` use, by its place in some bytes of zeros: room for a `pthread_mutex_t` or an
/// `os_unfair_lock`, for both of which zeros are a free one; the thread that has it (the number that the system
/// keeps for it in a register); how often; and whether the runtime is there. On x86-64 also what `gs` has to be for the
/// code of the library, and whether a program may change it without the kernel.
pub(crate) const LOCK: u64 = 0;
pub(crate) const OWNER: u64 = 64;
pub(crate) const DEPTH: u64 = 72;
pub(crate) const STARTED: u64 = 80;
pub(crate) const GS: u64 = 88;
pub(crate) const FAST: u64 = 96;
pub(crate) const STATE: u64 = 104;

/// The threads are those of C, and behind the end of their stacks is one page of 4 KiB that nobody may touch. A
/// frame that is larger could jump over it, so a larger one is touched in steps of this many bytes. (A function
/// that calls another one writes to the end of its own frame.)
pub(crate) const STEP: i64 = 2048;

/// Machine code that is not linked yet.
pub(crate) struct Code {
    pub(crate) bytes: Vec<u8>,
    /// It has to be loaded at a multiple of this, which is at least [`ALIGN`]: more if it has constants in pages of their own.
    pub(crate) align: u64,
    /// The functions for C, by their names in the file, with their places in the code.
    pub(crate) symbols: Vec<(String, u64)>,
    /// Each instruction that refers to the data.
    pub(crate) refs: Vec<Ref>,
    pub(crate) imports: Imports,
    /// The size of the zeros.
    pub(crate) state: u64,
}

/// Where the code has to be loaded: the distance between two places in it is that between their pages.
pub(crate) const ALIGN: u64 = 1 << 12;

/// On ARM64 an `adrp` at `at` and an `add` behind it, on x86-64 a distance of 32 bits at `at`, which counts from its end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Ref {
    pub(crate) at: u64,
    pub(crate) to: Data,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Data {
    /// This byte of the table of pointers.
    Table(u64),
    /// This byte of the zeros.
    State(u64),
}

impl Data {
    /// `at` bytes behind the start of a table with `room` for it, behind which are the zeros.
    pub(crate) fn of(at: u64, room: u64) -> Data {
        if at < room {
            Data::Table(at)
        } else {
            Data::State(at - room)
        }
    }
}
