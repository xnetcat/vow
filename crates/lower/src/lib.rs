//! Lowering: from checked core declarations (`vow-kernel`) to the first-order IR of
//! `vow-ir`, following `docs/LANGUAGE.md` sections 9.1 to 9.4.
//!
//! Starting from `proc main() -> i64` and every `export` function, every reachable `fn`
//! and `proc` is compiled after erasing everything ghost: ghost parameters, arguments,
//! fields, lets and loop variables, the equation binder of `match ... with h`, all types,
//! `auto`, the lemmas `f.unfold`, and every value whose type is an `Eq`.
//!
//! - **Types.** A type is put in normal form by the kernel and must then be `i64`, `f64`, `Bool`,
//!   `Unit`, an `Eq` (erased), `Str` or `Array(T, n)` (pointers, as `I64`; `T` closed), or
//!   a data type `D(args)`. A parameter of `D` whose type is a universe or a function type
//!   is a *type parameter*: its argument must be closed and the data type is instantiated
//!   per list of type arguments. Every other parameter is a *value parameter* and stays
//!   abstract, so value arguments never affect layout. In a linear (`: Own`) data type, a
//!   field whose type is the type itself, or a data type with it as an argument, is a pointer
//!   to a heap block holding one value. The value with the field owns the block.
//! - **Functions** are instantiated the same way: a ghost parameter of a universe or
//!   function type is substituted by the (closed, normalised) argument of the call; every
//!   other parameter stays abstract. A `loop` becomes a function of its runtime variables
//!   and of the enclosing variables its body uses; `continue` is a self tail call.
//! - **Erasure.** A ghost binder or a value of an `Eq` type has no runtime representation.
//!   A function returning an `Eq` returns `Unit`. Linear values are moved, never copied or
//!   dropped: the source program frees them explicitly.
//! - **Effects.** Erasing a value never erases an effect. A subterm in a *non-ghost*
//!   position whose value is not needed (its type is erased, or its variable is unused) is
//!   still evaluated, exactly where source order puts it, when it may have an effect: when
//!   it calls a proc, contains a loop, or consumes a linear variable, at any depth
//!   ([`Lowerer::has_effect`]). A subterm in a *ghost* position has no effects (the kernel
//!   checks it in ghost mode) and is always dropped. Two functions enforce this, and no
//!   other code may skip a subterm: [`Lowerer::lower`], which gives `Unit` for an erased
//!   term only when it has no effect, and [`Lowerer::with_args`], through which every
//!   argument list goes (calls, constructors, builtins, externs, the initial values of a
//!   loop and `continue`), each argument with its [`ArgPos`]. `let` keeps a value of an
//!   erased type by the same test and any other value always.
//! - **Memory** is managed by the runtime library in [`rt`] (layouts documented there).
//! - **Recursion under a constructor**, `cons(x, f(rest))`, becomes a loop (see [`holes`]).
//! - **Tail calls between functions** that call each other become jumps (see [`jumps`]).
//! - **Threads**: a `par let` becomes a `Par` and a `spawn` a `Spawn` (see [`par`]).
//! - **Channels** are blocks that threads share, with a lock (see `rt/chan.rs`).
//! - **Stored functions** are data, and a call of one looks at what it is (see [`stored`]).
//! - **The outside world**: an `io.Handle` is a number, and the builtins of `std/io.vow` and
//!   the modules on top of it are operations of the IR (see [`sys`]).
//!
//! Everything outside the runtime subset is an `E3xxx` diagnostic (see [`codes`]). The
//! result always passes `vow_backend::validate`; when it does not, that is a lowering bug,
//! reported as `E3999` (or `E3012` when a backend implementation limit is exceeded).

mod arc;
mod blame;
mod built;
mod chan;
mod compile;
pub mod component;
mod constant;
mod cross;
mod foreign;
mod funcs;
mod holes;
mod host;
mod jumps;
mod kept;
mod library;
pub mod mentions;
mod narrow;
mod nest;
mod order;
mod overflow;
mod par;
mod quick;
mod rt;
mod schedule;
mod side;
mod simd;
mod small;
mod stored;
mod sys;
mod task;
mod term;
mod types;
mod vec;
mod wasi;

/// The runtime's memory map, for tests and hosts that inspect a program's memory.
pub mod runtime {
    pub use crate::rt::shared::SHARED_HEAP_START;
    pub use crate::rt::{
        CLASSES, CLASS_BASE, EMPTY_STR, FIT_TRIES, FREE, FREE_BYTES, GROUP_BASE, GROW_MIN, HEAP_START, HEAP_TOP, HIGH_GROUP, LIVE_BLOCKS,
        LIVE_BYTES, MAX_REQUEST, MIN_BLOCK, OOM_STATUS, PREV_FREE, QUICK_BASE, QUICK_LIMIT, SMALL_LIMIT, STR_BYTES, USED_END,
    };
}

use std::cell::RefCell;
use std::collections::{hash_map, BTreeSet, HashMap, HashSet, VecDeque};
use std::rc::Rc;

use vow_backend::Target;
use vow_core::builtins::*;
use vow_core::{DataDecl, Decl, Diag, ExternDecl, FnDecl, FnKind, Link, Mult, Name, Run, Sort, Span, Term, TermRef};
use vow_ir::{
    CtorDef, Export, Expr, Func, FuncId, Import, ImportId, LocalId, MatchArm, ParCall, PrimOp, Program, Ty, TypeDef, TypeId, SECRET_WORDS,
};
use vow_kernel::{pretty, Binding, Env};

pub use blame::explain_levels;
pub use compile::{replacements, Replacement};
pub use component::{resources, Resource, World};
pub use cross::Part;
pub use host::{interface, Condition, ExportSig, HostType, Interface, STR_DROP as HOST_STR_DROP, STR_NEW as HOST_STR_NEW};
pub use library::{library_functions, LibraryFunction};
pub use schedule::Site;
pub use side::{c_interface, CInterface, CParam, CPart, CSig, CWhat, How};

use built::Built;
use compile::Replaced;
use funcs::{ends_in_eq, ends_in_universe, FuncVal, Template};
pub use nest::{Nesting, Origin};
pub use order::{for_use as order_for_use, Wait};
pub use quick::quick_functions;
use rt::FnTable;
use schedule::Sites;
use term::{app, free_vars, global, is_closed, key, map_free, mk, shift, spine, subst_params, var};
use types::{Cell, Declared, Types};

/// Lowering diagnostic codes. Stable: never renumber, only append.
pub mod codes {
    pub const E_NO_MAIN: &str = "E3001";
    pub const E_MAIN_TYPE: &str = "E3002";
    pub const E_FUNCTION_VALUE: &str = "E3003";
    pub const E_PARTIAL_APP: &str = "E3004";
    pub const E_RECURSIVE_DATA: &str = "E3005";
    pub const E_TYPE_VALUE: &str = "E3006";
    pub const E_NOT_RUNTIME_TYPE: &str = "E3007";
    pub const E_AXIOM_AT_RUNTIME: &str = "E3008";
    pub const E_OPEN_TYPE_ARG: &str = "E3009";
    pub const E_EMPTY_TYPE: &str = "E3010";
    pub const E_ELIM_REPR: &str = "E3011";
    pub const E_LIMIT: &str = "E3012";
    pub const E_TOO_MANY_INSTANCES: &str = "E3013";
    pub const E_EXTERN_SIG: &str = "E3014";
    pub const E_EXPORT_SIG: &str = "E3015";
    // E3016 was a parameter `T: Own` at run time, which version 2 allows. Not to be reused.
    pub const E_EXPORT_OPEN_TYPE: &str = "E3055";
    pub const E_EXPORT_HANDLES: &str = "E3056";
    pub const E_EXPORT_NAME: &str = "E3057";
    /// Of the ownership rules: only lowering sees every function that is kept.
    pub use vow_linear::codes::E_HOLDER_KEPT;
    pub const E_INTERNAL: &str = "E3999";
    pub const E_PAGE_WAITS: &str = "E3060";
    pub const E_TURN_IN_TURN: &str = "E2708";
    pub const E_ORDER_BY_HAND: &str = "E2709";
    pub const E_TURN_LEAVES: &str = "E2710";
    /// One of the driver (`vow_cli::codes`), which has it in its list.
    pub const E_NOT_THERE: &str = "E3900";
    pub const E_FOREIGN_FUNCTION: &str = "E4045";
    pub const E_EXPORT_PROMISE: &str = "E4048";
    pub const E_COMPILE_WHICH: &str = "E3070";
    pub const E_COMPILE_OTHERS: &str = "E3071";
    pub const E_COMPILE_ENDS: &str = "E3072";

    // E3050 was for `spawn` and channels on a target without threads, and there is none any more.

    /// Every lowering code with a one-line description.
    pub const ALL: &[(&str, &str)] = &[
        (E_NO_MAIN, "the program has no `main`"),
        (E_MAIN_TYPE, "`main` is not `proc main() -> i64`"),
        (E_FUNCTION_VALUE, "a function used at run time other than by passing it as an argument and calling it"),
        (E_PARTIAL_APP, "a call at run time with fewer or more arguments than parameters"),
        (E_RECURSIVE_DATA, "a value of a recursive data type that is not linear at run time"),
        (E_TYPE_VALUE, "a runtime parameter, field or value whose type is a universe"),
        (E_NOT_RUNTIME_TYPE, "a runtime value whose type does not normalise to i64, f64, Bool, Unit, Str, Array, an Eq or a data type"),
        (E_AXIOM_AT_RUNTIME, "an axiom used at run time"),
        (E_OPEN_TYPE_ARG, "a type that is not known at run time (polymorphism at run time)"),
        (E_EMPTY_TYPE, "a runtime value of a data type with no constructors"),
        (E_ELIM_REPR, "an Eq.elim at run time whose result has a different representation than its base"),
        (E_LIMIT, "the lowered program exceeds a backend implementation limit"),
        (
            E_TOO_MANY_INSTANCES,
            "a function or data type needs too many instances (it calls itself with ever new type or function arguments)",
        ),
        (E_EXTERN_SIG, "an `extern proc` whose signature the host interface does not allow (9.11)"),
        (E_EXPORT_SIG, "an `export` function whose signature or name the host interface does not allow (9.11)"),
        (E_EXPORT_OPEN_TYPE, "an `export` function with a linear parameter or result whose type depends on another parameter"),
        (E_EXPORT_HANDLES, "an `export` function with more than one linear parameter besides strings"),
        (E_EXPORT_NAME, "an `export` function with a name that belongs to the runtime (`vow.*`)"),
        (E_INTERNAL, "lowering produced an invalid program (a compiler bug)"),
        (
            E_PAGE_WAITS,
            "a page (`--target web`) that sends to a channel or receives from one outside of a `spawn`: its thread must not wait",
        ),
        (E_TURN_IN_TURN, "an `order.run`, or a shape of threads such as `order.pool`, that a thread may reach while it has a turn of `std/order.vow`"),
        (E_ORDER_BY_HAND, "a turn, a lock or an end of a channel of `std/order.vow` that a program makes or takes apart itself"),
        (E_TURN_LEAVES, "a turn of `std/order.vow`, or an end of a channel with one in it, that is given to another thread, or kept in a cell, a list or a stored function"),
        (E_EXPORT_PROMISE, "an `export` for a WebAssembly module with a condition that cannot be tested while it runs"),
        (E_COMPILE_WHICH, "two `compile fn`s for one function, or one whose second function needs the first while it runs"),
        (E_COMPILE_OTHERS, "a `compile fn` that replaces a function of another package or of the library"),
        (E_COMPILE_ENDS, "a `compile fn` whose second function has a sum that can end the program, where the first has none"),
        (E_FOREIGN_FUNCTION, "a proc given to C that uses a variable from outside, or a value that C cannot keep in one word"),
    ];
}

use codes::*;

/// A program whose declarations are right, for who has more than its environment: whose files it is made of. Without that, a name such as
/// `order.run` is taken for that of the library.
#[derive(Clone, Copy)]
pub struct Given<'a> {
    pub env: &'a Env,
    /// The numbers of the user's files. `None`: nobody knows.
    pub own: Option<&'a HashSet<u32>>,
    /// `None`: nobody knows.
    pub packages: Option<&'a Packages>,
    /// How a program that ends itself names a place in its text. `None`: it names none.
    pub at: Option<&'a dyn Places>,
    /// The bytes of a `long` of C on the target: 4 on Windows, 8 elsewhere.
    pub c_long: u8,
}

/// The package of each of the user's files, by number. The files of a program that is no package have the name `""`, and those of the
/// library are not here.
pub type Packages = HashMap<u32, String>;

/// The places in the text of a program: `main.vow:12:9`.
pub trait Places {
    fn place(&self, at: Span) -> String;
}

impl<F: Fn(Span) -> String> Places for F {
    fn place(&self, at: Span) -> String {
        self(at)
    }
}

impl<'a> From<&'a Env> for Given<'a> {
    fn from(env: &'a Env) -> Given<'a> {
        Given { env, own: None, packages: None, at: None, c_long: 8 }
    }
}

impl Given<'_> {
    /// Whether `name` is a declaration in a file that is not the user's.
    fn of_library(&self, name: &str) -> bool {
        self.env.decl(name).is_some_and(|d| self.own.is_none_or(|own| !own.contains(&d.span().file)))
    }
}

/// Lowers the program rooted at `main` and at every `export` function in `env` (the
/// WebAssembly view: exports are compiled even when `main` does not reach them). `env`
/// must have no errors.
pub fn lower<'a>(p: impl Into<Given<'a>>) -> Result<Program, Vec<Diag>> {
    let p = p.into();
    on_big_stack(|| {
        lower_here(
            p.env,
            View {
                exports: true,
                threads: Threads::Process,
                holes: true,
                outside: Outside::Vow,
                own: p.own,
                packages: p.packages,
                at: p.at,
                c_long: p.c_long,
            },
            Start::Main,
        )
    })
}

/// [`lower`] without the pass that makes loops of recursion under a constructor, for the tests that
/// compare the two.
#[doc(hidden)]
pub fn lower_with_recursion<'a>(p: impl Into<Given<'a>>) -> Result<Program, Vec<Diag>> {
    let p = p.into();
    on_big_stack(|| {
        lower_here(
            p.env,
            View {
                exports: true,
                threads: Threads::Process,
                holes: false,
                outside: Outside::Vow,
                own: p.own,
                packages: p.packages,
                at: p.at,
                c_long: p.c_long,
            },
            Start::Main,
        )
    })
}

/// Lowers for one target. On a native one `export` has no effect (9.4), so only what `main`
/// reaches is compiled; an `extern proc` that `main` reaches is still lowered to an import,
/// which `vow_backend::validate_for` then rejects.
pub fn lower_for<'a>(p: impl Into<Given<'a>>, target: Target) -> Result<Program, Vec<Diag>> {
    let p = p.into();
    if target == Target::Wasm {
        return lower_wasm(p, false);
    }
    on_big_stack(|| {
        lower_here(
            p.env,
            View {
                exports: false,
                threads: Threads::Process,
                holes: true,
                outside: Outside::Vow,
                own: p.own,
                packages: p.packages,
                at: p.at,
                c_long: p.c_long,
            },
            Start::Main,
        )
    })
}

/// Lowers for [`Target::Wasm`]. `parallel`: a `par let` may use threads
/// (`vow_backend::Options::threads`), also when nothing else in the program does.
pub fn lower_wasm<'a>(p: impl Into<Given<'a>>, parallel: bool) -> Result<Program, Vec<Diag>> {
    let p = p.into();
    on_big_stack(|| {
        lower_here(
            p.env,
            View {
                exports: true,
                threads: Threads::Module { parallel, sockets: true },
                holes: true,
                outside: Outside::Vow,
                own: p.own,
                packages: p.packages,
                at: p.at,
                c_long: p.c_long,
            },
            Start::Main,
        )
    })
}

/// Lowers for a host of WASI preview 1: every operation of the outside world becomes a call of one of its functions
/// (`wasi.rs`), and a program with a `main` exports `_start`.
pub fn lower_wasi<'a>(p: impl Into<Given<'a>>) -> Result<Program, Vec<Diag>> {
    let p = p.into();
    let threads = Threads::Module { parallel: false, sockets: false };
    let view =
        View { exports: true, threads, holes: true, outside: Outside::Wasi, own: p.own, packages: p.packages, at: p.at, c_long: p.c_long };
    let Lowered { program, has, .. } = on_big_stack(|| lower_places(p.env, view, Start::Main, None, false))?;
    match has {
        Concurrency { spawn: false, channel: false, socket: false, .. } => Ok(program),
        Concurrency { socket: true, spawn: false, channel: false, .. } => Err(vec![lacks(wasi::NO_SOCKETS)]),
        _ => Err(vec![lacks(wasi::NO_THREADS)]),
    }
}

/// Lowers a program with a `main` as a component with this name for a host of WASI 0.2 (`wasi/two.rs`), and says what it needs. An
/// `export` has no effect, as on a native target.
pub fn lower_wasi2<'a>(p: impl Into<Given<'a>>, name: &str) -> Result<(Program, World), Vec<Diag>> {
    let p = p.into();
    let outside = Outside::Wasi2 { name };
    let view = View {
        exports: false,
        threads: Threads::Alone,
        holes: true,
        outside,
        own: p.own,
        packages: p.packages,
        at: p.at,
        c_long: p.c_long,
    };
    let lowered = on_big_stack(|| lower_places(p.env, view, Start::Main, None, false)).map_err(|diags| {
        let what = |d: Diag| match d.code == E_NO_MAIN {
            true => d.note("a component of what a program exports is made with `--target component`"),
            false => d,
        };
        diags.into_iter().map(what).collect::<Vec<Diag>>()
    });
    component_of(lowered?)
}

fn component_of(l: Lowered) -> Result<(Program, World), Vec<Diag>> {
    match l.has.spawn {
        true => Err(vec![lacks("WASI 0.2 cannot start a thread, which `spawn` needs")
            .note("channels, tokens, `par let` and one connection at a time (`http.next`) need none")]),
        false => Ok((l.program, l.world.unwrap_or_default())),
    }
}

/// Lowers the exports of a program as a component with this name (`component.rs`), and says what it has and needs. `drops`: for each of
/// its [`resources`], the declaration in the environment that frees a value.
pub fn lower_component<'a>(p: impl Into<Given<'a>>, name: &str, drops: &[Name]) -> Result<(Program, World), Vec<Diag>> {
    let p = p.into();
    let view = View {
        exports: true,
        threads: Threads::Alone,
        holes: true,
        outside: Outside::Component { name, drops },
        own: p.own,
        packages: p.packages,
        at: p.at,
        c_long: p.c_long,
    };
    component_of(on_big_stack(|| lower_places(p.env, view, Start::Exports, None, false))?)
}

fn lacks(what: &str) -> Diag {
    Diag::new(E_NOT_THERE, Span::NONE, format!("not supported on this target: {what}"))
        .note("--target wasm makes a module that Node, Bun and Deno run with all of it (docs/WEB.md)")
}

/// Lowers a page for a browser (`vow build --target web`): a WebAssembly module with every
/// `export`. The program's own `main`, if it has one, is not part of it: nothing would call
/// it, and in a program for both sides it is the server. `parallel` as in [`lower_wasm`]. An
/// export that may wait for another thread is an error ([`E_PAGE_WAITS`]): the exports of a page
/// run on the browser's own thread.
pub fn lower_page<'a>(p: impl Into<Given<'a>>, parallel: bool) -> Result<Program, Vec<Diag>> {
    let p = p.into();
    on_big_stack(|| {
        lower_here(
            p.env,
            View {
                exports: true,
                threads: Threads::Module { parallel, sockets: false },
                holes: true,
                outside: Outside::Vow,
                own: p.own,
                packages: p.packages,
                at: p.at,
                c_long: p.c_long,
            },
            Start::Page,
        )
    })
}

/// Lowers a library for C: the program's `export`s, in the order of [`library_functions`]. Its own `main`, if it has one, is not part
/// of it. A `par let` runs its calls one after the other.
pub fn lower_library<'a>(p: impl Into<Given<'a>>) -> Result<Program, Vec<Diag>> {
    let p = p.into();
    on_big_stack(|| {
        lower_here(
            p.env,
            View {
                exports: true,
                threads: Threads::None,
                holes: true,
                outside: Outside::Vow,
                own: p.own,
                packages: p.packages,
                at: p.at,
                c_long: p.c_long,
            },
            Start::Library,
        )
    })
}

/// [`lower_library`], and how deep the calls of the program go.
pub fn lower_library_counted<'a>(p: impl Into<Given<'a>>) -> Result<(Program, Nesting), Vec<Diag>> {
    let p = p.into();
    let view = View {
        exports: true,
        threads: Threads::None,
        holes: true,
        outside: Outside::Vow,
        own: p.own,
        packages: p.packages,
        at: p.at,
        c_long: p.c_long,
    };
    on_big_stack(|| lower_places(p.env, view, Start::Library, None, true).map(|l| (l.program, l.nesting)))
}

/// Lowers the program that runs one test (`vow test`) on a native target: its `main`
/// calls `name`, a `proc` without parameters returning `Bool` in `env`, and returns `pass` or
/// `fail`. The program's own `main`, if it has one, is not part of it.
pub fn lower_test<'a>(p: impl Into<Given<'a>>, name: &str, pass: i64, fail: i64) -> Result<Program, Vec<Diag>> {
    lower_tests(p, &[name], pass, fail)
}

/// The number of the file whose size says which of several tests a process runs ([`lower_tests`]).
pub const WHICH: i64 = 5;

/// [`lower_test`] for several tests in one program, which is much less work than a program for each: a process of it runs
/// the one whose place in `names` is the size of its file [`WHICH`], and without such a file it returns 0. It closes that
/// file first, so the test finds what it finds in a program of its own. With a single name it asks for none.
pub fn lower_tests<'a>(p: impl Into<Given<'a>>, names: &[&str], pass: i64, fail: i64) -> Result<Program, Vec<Diag>> {
    let p = p.into();
    let start = Start::Test(TestEntry { names, pass, fail });
    on_big_stack(|| {
        lower_here(
            p.env,
            View {
                exports: false,
                threads: Threads::Process,
                holes: true,
                outside: Outside::Vow,
                own: p.own,
                packages: p.packages,
                at: p.at,
                c_long: p.c_long,
            },
            start,
        )
    })
}

/// [`lower_test`] for a run whose threads do what a plan says (`vow_backend::schedule`): the program names the
/// places in the list, and only the interpreter runs it. `library`: the files that are not the user's.
pub fn lower_schedules<'a>(
    p: impl Into<Given<'a>>,
    name: &str,
    pass: i64,
    fail: i64,
    library: &[u32],
) -> Result<(Program, Vec<Site>), Vec<Diag>> {
    let p = p.into();
    let start = Start::Test(TestEntry { names: &[name], pass, fail });
    let view = View {
        exports: false,
        threads: Threads::Process,
        holes: true,
        outside: Outside::Vow,
        own: p.own,
        packages: p.packages,
        at: p.at,
        c_long: p.c_long,
    };
    on_big_stack(|| lower_places(p.env, view, start, Some(library), false).map(|l| (l.program, l.places)))
}

/// [`lower_for`] for a native target, and how deep the calls of the program go.
pub fn lower_counted<'a>(p: impl Into<Given<'a>>) -> Result<(Program, Nesting), Vec<Diag>> {
    count_native(p.into(), Start::Main)
}

/// [`lower_tests`], and how deep the calls of the program go.
pub fn lower_tests_counted<'a>(p: impl Into<Given<'a>>, names: &[&str], pass: i64, fail: i64) -> Result<(Program, Nesting), Vec<Diag>> {
    count_native(p.into(), Start::Test(TestEntry { names, pass, fail }))
}

fn count_native(p: Given, start: Start) -> Result<(Program, Nesting), Vec<Diag>> {
    let view = View {
        exports: false,
        threads: Threads::Process,
        holes: true,
        outside: Outside::Vow,
        own: p.own,
        packages: p.packages,
        at: p.at,
        c_long: p.c_long,
    };
    on_big_stack(|| lower_places(p.env, view, start, None, true).map(|l| (l.program, l.nesting)))
}

/// The rules about a whole program whose declarations are right: [`check_interface`], and those of `std/order.vow` if the program has
/// it. Whatever checks programs calls this and none of its parts, so that `vow check`, the editor and the compiler in a page say the same.
///
/// The program starts at `main` and at its exports, or at `window` as
/// [`lower_test`] does, and at the tests and measurements in the user's files. Those with parameters are left out: what makes their
/// arguments is only there for `vow test`. What else [`lower`] refuses is not found here.
pub fn check_whole<'a>(p: impl Into<Given<'a>>, window: Option<&str>) -> Vec<Diag> {
    let p = p.into();
    let mut diags = check_interface(p);
    if !order::used(p) {
        return diags;
    }
    let by_hand = on_big_stack(|| order::by_hand(p.env));
    if !by_hand.is_empty() {
        diags.extend(by_hand);
        return diags;
    }
    // Another error may stand in the way, which is not said here.
    let turns = |exports: bool, start: Start| {
        let found = on_big_stack(|| {
            lower_here(p.env, View { exports, own: p.own, packages: p.packages, at: p.at, c_long: p.c_long, ..UNFILLED }, start)
        });
        found.map(|_| ()).map_err(|ds| ds.into_iter().find(|d| [E_TURN_IN_TURN, E_TURN_LEAVES].contains(&d.code)))
    };
    let tests = order::tests(p);
    let of_tests = |names: &[&str]| turns(false, Start::Test(TestEntry { names, pass: 0, fail: 1 }));
    // One after the other, so that another error in one of them does not hide what the next one does.
    let begins = window.is_some() || p.env.decl("main").is_some();
    let found = begins
        .then(|| turns(false, start_of(&window)).err().flatten())
        .flatten()
        .or_else(|| {
            let exports = p.env.linked().iter().flat_map(|d| d.fns()).any(|f| f.export);
            exports.then(|| turns(true, start_of(&window)).err().flatten()).flatten()
        })
        .or_else(|| match of_tests(&tests) {
            Err(None) => tests.iter().find_map(|t| of_tests(&[t]).err().flatten()),
            one => one.err().flatten(),
        });
    diags.extend(found);
    diags
}

/// The calls of the program that wait for another thread and have no place in the order of `std/order.vow`.
/// `test` as in [`check_whole`].
pub fn waits<'a>(p: impl Into<Given<'a>>, test: Option<&str>) -> Result<Vec<Wait>, Vec<Diag>> {
    let p = p.into();
    on_big_stack(|| {
        let l = lower_places(
            p.env,
            View { own: p.own, packages: p.packages, at: p.at, c_long: p.c_long, ..UNFILLED },
            start_of(&test),
            None,
            true,
        )?;
        Ok(order::waits(p, &l))
    })
}

/// A native program without the pass that makes loops of recursion under a constructor: what it calls is where it is written.
const UNFILLED: View =
    View { exports: false, threads: Threads::Process, holes: false, outside: Outside::Vow, own: None, packages: None, at: None, c_long: 8 };

fn start_of<'a>(test: &'a Option<&'a str>) -> Start<'a> {
    match test {
        Some(name) => Start::Test(TestEntry { names: std::slice::from_ref(name), pass: 0, fail: 1 }),
        None => Start::Main,
    }
}

/// Where a program starts.
#[derive(Clone, Copy)]
enum Start<'a> {
    Main,
    Test(TestEntry<'a>),
    Page,
    /// Nowhere: the functions that it exports are called from outside.
    Exports,
    /// The same for C.
    Library,
}

/// What of a target matters here.
#[derive(Clone, Copy)]
struct View<'a> {
    /// `export` functions are compiled.
    exports: bool,
    threads: Threads,
    /// Recursion under a constructor becomes a loop ([`holes`]), and tail calls in a cycle become jumps ([`jumps`]).
    holes: bool,
    outside: Outside<'a>,
    /// Whether a file is the user's, for messages. `None`: it is not known.
    own: Option<&'a HashSet<u32>>,
    /// See [`Given`].
    packages: Option<&'a Packages>,
    /// How the program names a place in its text.
    at: Option<&'a dyn Places>,
    c_long: u8,
}

/// Who runs the program.
#[derive(Clone, Copy, PartialEq)]
enum Outside<'a> {
    /// The system itself, or vow.js.
    Vow,
    /// A host of WASI ([`wasi`]).
    Wasi,
    /// One of WASI 0.2 that runs a component with this name.
    Wasi2 { name: &'a str },
    /// One of components ([`component`]), with this name for it, and what it calls to drop a value of each type.
    Component { name: &'a str, drops: &'a [Name] },
}

impl<'a> Outside<'a> {
    fn drops(self) -> &'a [Name] {
        match self {
            Outside::Component { drops, .. } => drops,
            Outside::Vow | Outside::Wasi | Outside::Wasi2 { .. } => &[],
        }
    }
}

/// What makes a program one whose memory threads share, which needs the allocator for that.
#[derive(Clone, Copy)]
enum Threads {
    /// A `par let` or a `spawn`. A channel in a program with neither stays with the one thread
    /// of the process.
    Process,
    /// In WebAssembly a `spawn`, or a channel: the host may call one export while another waits.
    /// A `par let` only with `parallel`. Sockets: hosts have none that wait, so a thread waits for them; a page has none at all.
    Module { parallel: bool, sockets: bool },
    /// In a library for C, which has no threads. (The backend refuses a `spawn`.)
    None,
    /// In a component, whose host calls it once at a time: a channel stays with the one thread. (A `spawn` is refused.)
    Alone,
}

/// What a lowered program has of the things that threads are for.
#[derive(Clone, Copy, Default)]
struct Concurrency {
    /// A `par let` with at least two calls.
    par: bool,
    spawn: bool,
    channel: bool,
    socket: bool,
    /// It opens files.
    opens: bool,
}

impl Threads {
    fn needed(self, has: Concurrency) -> bool {
        match self {
            Threads::Process => has.par || has.spawn,
            Threads::Module { parallel, sockets } => has.spawn || has.channel || (parallel && has.par) || (sockets && has.socket),
            Threads::None => has.spawn || has.channel,
            Threads::Alone => false,
        }
    }
}

#[derive(Clone, Copy)]
struct TestEntry<'a> {
    names: &'a [&'a str],
    pass: i64,
    fail: i64,
}

/// Checks what a program shows to the outside: the type of `main` (9.1), if there is one,
/// and every `extern proc` and every `export` in `env` against the rules of the host
/// interface (9.4), whether or not `main` reaches it, without lowering
/// anything. These are the checks [`lower`] makes: it reports the same diagnostics. A part of [`check_whole`].
pub fn check_interface<'a>(p: impl Into<Given<'a>>) -> Vec<Diag> {
    let Given { env, packages, .. } = p.into();
    on_big_stack(|| {
        let mut l = Lowerer::new(env);
        if let Some(Decl::Fn(f)) = env.decl("main") {
            if let Err(d) = l.main_type(f) {
                l.push_diag(d);
            }
        }
        l.check_externs();
        l.diags.extend(packages.map_or(Vec::new(), |p| compile::others(env, p)));
        l.diags.extend(compile::Replaced::of(env, packages).1);
        for f in l.export_decls() {
            // What a module for WebAssembly cannot have, a library for C may.
            if let Err(d) = l.export_sig(&f) {
                match l.c_sig(&f) {
                    Ok(_) => {}
                    Err(c) if c.message == d.message => l.push_diag(d),
                    Err(c) => l.push_diag(d.note(format!("in a library for C: {}", c.message))),
                }
            }
        }
        l.diags
    })
}

fn lower_here(env: &Env, view: View<'_>, start: Start) -> Result<Program, Vec<Diag>> {
    lower_places(env, view, start, None, false).map(|l| l.program)
}

/// A lowered program, and what else was found out about it.
struct Lowered {
    program: Program,
    /// The places it names.
    places: Vec<Site>,
    /// What it has of threads.
    has: Concurrency,
    /// Empty if nobody asked.
    nesting: Nesting,
    /// The calls that may wait for another thread.
    waits: Vec<(FuncId, Span, String)>,
    /// Those that may wait for something outside of the program.
    outside: Vec<(FuncId, Span, String)>,
    /// Where its functions come from.
    sources: nest::Sources,
    /// What it is as a component.
    world: Option<World>,
}

/// The program names the places in the list if `library` is there. `count`: how deep its calls go is found out.
fn lower_places(env: &Env, view: View<'_>, start: Start, library: Option<&[u32]>, count: bool) -> Result<Lowered, Vec<Diag>> {
    let exports: Vec<&str> = match view.exports {
        true => env.linked().into_iter().filter(|d| matches!(d, Decl::Fn(f) if f.export)).map(|d| &**d.name()).collect(),
        false => Vec::new(),
    };
    // A WebAssembly module may be there only for its exports.
    let start = match start {
        Start::Main if !exports.is_empty() && env.decl("main").is_none() => Start::Exports,
        other => other,
    };
    let first = match start {
        Start::Main => vec!["main"],
        Start::Test(t) => t.names.to_vec(),
        Start::Page | Start::Exports | Start::Library => view.outside.drops().iter().map(|n| &**n).collect(),
    };
    let (replaced, wrong) = Replaced::of(env, view.packages);
    if !wrong.is_empty() {
        return Err(wrong);
    }
    let built = Rc::new(Built::of(env, &replaced, &first, &exports));
    let known = (&built, &Rc::new(replaced));
    let sites = || library.map(Sites::new);
    let lowered = lower_with(env, view, start, known, false, sites(), count)?;
    if view.threads.needed(lowered.has) {
        // Only now is it known that the program needs the allocator for threads.
        return lower_with(env, view, start, known, true, sites(), count);
    }
    Ok(lowered)
}

/// `threaded`: the program allocates as one must whose memory threads share.
fn lower_with(
    env: &Env,
    view: View<'_>,
    start: Start,
    (built, replaced): (&Rc<Built>, &Rc<Replaced>),
    threaded: bool,
    sites: Option<Sites>,
    count: bool,
) -> Result<Lowered, Vec<Diag>> {
    let mut l = Lowerer::new(env);
    l.replaced = replaced.clone();
    l.at = view.at;
    l.c_long = view.c_long;
    l.sites = sites;
    l.wasi = view.outside == Outside::Wasi;
    l.fns.threaded = threaded;
    l.fns.host_of_two = matches!(view.outside, Outside::Component { .. } | Outside::Wasi2 { .. });
    l.fns.silent = matches!(view.outside, Outside::Component { .. });
    // Another program with exports than a library is a WebAssembly module, which has no way to do it.
    let module = view.exports && !matches!(start, Start::Library) || matches!(view.outside, Outside::Wasi2 { .. });
    l.fns.gives_back = if module { 0 } else { rt::back::PAGE };
    l.fns.apart = l.fns.gives_back != 0;
    l.built = Some(built.clone());
    let entry = match start {
        Start::Main => l.main(),
        Start::Test(t) => l.test_main(t),
        Start::Page | Start::Exports => Ok(l.define_main(Expr::Int(0))),
        Start::Library => {
            l.c_signatures();
            l.library_main()
        }
    };
    let main = match entry {
        Ok(m) if threaded => l.settled(m),
        Ok(m) => m,
        Err(e) => return Err(vec![e]),
    };
    l.check_externs();
    if view.exports && !matches!(start, Start::Library) {
        l.exports();
        l.destructors(view.outside.drops());
    }
    while let Some(id) = l.queue.pop_front() {
        if let Err(e) = l.lower_func(id) {
            l.push_diag(e);
        }
    }
    l.finish_stored();
    if !l.diags.is_empty() {
        return Err(l.diags);
    }
    // In a component there are no signals.
    if !l.concurrency.socket || l.fns.host_of_two {
        l.fns.without_limits();
    }
    let mut filled = if view.holes { holes::fill(&mut l.fns, &l.types, &l.imports) } else { Vec::new() };
    l.sources.made.extend(l.fns.tries().map(|(id, n)| (id, nest::Made::Runtime(n))));
    let world = match view.outside {
        Outside::Vow => None,
        Outside::Wasi => {
            let main = matches!(start, Start::Main).then_some(main);
            let exports = wasi::adapt(&mut l.fns, &mut l.imports, main, l.concurrency.opens, None, &mut []);
            l.exports.extend(exports);
            None
        }
        Outside::Wasi2 { name } => {
            let world = l.command(name).map_err(|what| vec![lacks(&what)])?;
            let two = wasi::two::Two::new(&mut l.fns, true);
            l.exports = wasi::adapt(&mut l.fns, &mut l.imports, Some(main), l.concurrency.opens, Some(two), &mut []);
            Some(world)
        }
        Outside::Component { name, .. } => Some(l.component(name).map_err(|what| vec![lacks(&what)])?),
    };
    let data = l.fns.data();
    let places = l.sites.map_or(Vec::new(), |s| s.list);
    let runtime = l.fns.runtime();
    let funcs: Vec<Func> = l.fns.funcs.into_iter().map(|f| f.unwrap_or_else(placeholder)).collect();
    let mut program = Program { types: l.types.into_defs(), funcs, main, imports: l.imports, exports: l.exports, data };
    let (main_span, has) = (l.main_span, l.concurrency);
    if let (Start::Page, Some(d)) = (start, par::page_waits(&program, &l.waits)) {
        return Err(vec![d]);
    }
    let given = Given { env, own: view.own, packages: None, at: view.at, c_long: view.c_long };
    let left = order::turn_leaves(given, &program, &l.fns.in_memory, &l.sources);
    if let Some(d) = left.or_else(|| order::turn_in_turn(given, &program, &l.sources)) {
        return Err(vec![d]);
    }
    let mut checked = vow_backend::validate(&program);
    let over = |r: &Result<(), vow_backend::BackendError>| matches!(r, Err(e) if e.kind == vow_backend::ErrorKind::Limit);
    if over(&checked) && !filled.is_empty() {
        // A program must not stop compiling for a second version of a function.
        let too_large = vow_backend::over_limit(&program);
        holes::undo(&mut program, &mut filled, Some(&too_large));
        checked = vow_backend::validate(&program);
        if over(&checked) {
            holes::undo(&mut program, &mut filled, None);
            checked = vow_backend::validate(&program);
        }
    }
    // The program before tail calls became jumps, and what became of them.
    let mut joined = None;
    if checked.is_ok() && view.holes {
        jumps::straighten(&mut program);
        let before = program.clone();
        let made = jumps::join(&mut program, &runtime);
        checked = vow_backend::validate(&program);
        // A program must not stop compiling for this either.
        if !made.is_empty() && over(&checked) {
            program = before;
            checked = vow_backend::validate(&program);
        } else if !made.is_empty() {
            joined = Some((before, made));
        }
    }
    match checked {
        Ok(()) => {
            let same: Vec<_> = filled.iter().map(holes::Filled::versions).collect();
            let nesting = match &joined {
                _ if !count => Nesting::default(),
                None => Lowerer::nesting((env, &l.replaced), &l.sources, &l.templates, &program, &same, None),
                Some((before, made)) => {
                    let before = Lowerer::nesting((env, &l.replaced), &l.sources, &l.templates, before, &same, None);
                    Lowerer::nesting((env, &l.replaced), &l.sources, &l.templates, &program, &same, Some((&before, made)))
                }
            };
            Ok(Lowered { program, places, has, nesting, world, waits: l.waits, outside: l.outside, sources: l.sources })
        }
        Err(e) if e.kind == vow_backend::ErrorKind::Limit => {
            Err(vec![Diag::new(E_LIMIT, main_span, "the program exceeds a backend implementation limit").note(e.message)])
        }
        Err(e) => Err(vec![Diag::new(E_INTERNAL, main_span, "internal error: lowering produced an invalid program").note(e.message)]),
    }
}

fn placeholder() -> Func {
    Func { name: "<missing>".into(), params: 0, locals: Vec::new(), ret: Ty::Unit, body: Expr::Unit }
}

/// The most instances of one function, and the longest printed list of type arguments.
/// They stop polymorphic recursion, which would otherwise instantiate forever.
const MAX_INSTANCES: usize = 1000;
const MAX_KEY_LEN: usize = 4096;

/// A runtime type, or `None` for an erased one.
type Rt = Option<Ty>;

fn ir(rt: Rt) -> Ty {
    rt.unwrap_or(Ty::Unit)
}

#[derive(Clone)]
enum Def {
    /// A parameter, a field, an opaque let or an equation binder.
    Abstract,
    /// A transparent let.
    Defined(TermRef),
    /// A type parameter and the argument that it stands for, a term in normal form. The
    /// entries that it mentions come before the parameters (see `Lowerer::func_instance`).
    Argument(TermRef),
}

impl Def {
    fn term(&self) -> Option<&TermRef> {
        match self {
            Def::Abstract => None,
            Def::Defined(t) | Def::Argument(t) => Some(t),
        }
    }

    /// The same definition of the entry `level` in `context`.
    fn renamed(&self, context: &Context, level: usize) -> Def {
        match self {
            Def::Abstract => Def::Abstract,
            Def::Defined(t) => Def::Defined(context.rename(t, level)),
            Def::Argument(t) => Def::Argument(context.rename(t, level)),
        }
    }
}

#[derive(Clone)]
enum Slot {
    Erased,
    Local(LocalId),
    /// A function, known here.
    Func(Rc<FuncVal>),
}

#[derive(Clone)]
struct Entry {
    name: Name,
    ty: TermRef,
    def: Def,
    slot: Slot,
    /// A linear binder (`Mult::Linear`): an owned value that the program consumes.
    lin: bool,
    /// A borrowed variable (`Mult::Ref`).
    lent: bool,
    /// The sum that it proves to fit, if that was tested in this function.
    tested: Option<Rc<overflow::Tested>>,
}

impl Entry {
    /// With the multiplicity of its binder.
    fn bound(self, mult: Mult) -> Entry {
        Entry { lin: mult == Mult::Linear, lent: mult == Mult::Ref, ..self }
    }

    fn new(name: &Name, ty: &TermRef, def: Def, slot: Slot) -> Entry {
        Entry { name: name.clone(), ty: ty.clone(), def, slot, lin: false, lent: false, tested: None }
    }
}

/// The parameters of a function for one call of it.
struct Params {
    /// What the type arguments depend on, then the parameters. None has a slot yet.
    entries: Vec<Entry>,
    /// Identifies the instance.
    key: String,
    /// The type arguments, for the name of the instance.
    shown: Vec<String>,
    /// Per parameter, the function passed for it when it is of function type.
    funcs: Vec<Option<Rc<FuncVal>>>,
    /// How many entries come before the parameters.
    before: usize,
}

fn param_span(f: &FnDecl, p: &vow_core::Param) -> Span {
    if p.span == Span::NONE {
        f.span
    } else {
        p.span
    }
}

/// One instantiated function: its context of parameters and its IR signature.
struct Sig {
    body: TermRef,
    /// Whether the result is a part of an argument, `-> ref T`.
    lends: bool,
    span: Span,
    entries: Vec<Entry>,
    /// The IR type of each parameter of a declared function, `None` when it is erased or a
    /// function.
    params: Vec<Rt>,
    /// The IR parameters.
    locals: Vec<Ty>,
    ret: Rt,
    name: String,
}

/// One instantiated data type.
struct DataInst {
    /// Per constructor, per declared field: its IR type, or `None` when erased.
    fields: Vec<Vec<Rt>>,
    /// Per constructor, per declared field: whether it is a field of a linear type that holds
    /// values of that type, represented as a pointer (`I64`) to a block with the field's value
    /// ([`Lowerer::in_block`]).
    boxed: Vec<Vec<bool>>,
    ctor_names: Vec<Name>,
    data: Name,
}

/// The loop whose body is being lowered.
struct LoopCx {
    func: FuncId,
    /// Per loop variable, how it takes its values, and its representation.
    vars: Vec<(Mult, Rt)>,
    /// The function's parameters that pass the captured variables along.
    captured: Vec<LocalId>,
    /// Whether what a `break` gives is a part of something else.
    lent: bool,
}

/// What lowering does with the subterm in one argument position. See the rule on effects
/// in the module comment.
#[derive(Clone)]
enum ArgPos {
    /// A ghost position: dropped.
    Ghost,
    /// A value of an erased type that the target does not take: evaluated for its effects,
    /// if it may have any.
    Erased,
    /// A value of this representation, passed on (as `Unit` when it is erased).
    Passed(Rt),
    /// As `Passed`, but borrowed (`ref`): a string literal is static data here.
    Borrowed(Rt),
    /// A value of this type, passed on as a pointer to a new block holding it.
    Boxed(TypeId),
    /// This function, of which only the captures are passed on.
    Func(Rc<FuncVal>),
}

impl ArgPos {
    /// The position of a parameter or field that takes no slot when its type is erased.
    fn of(mult: Mult, rt: Rt) -> ArgPos {
        match (mult, rt) {
            (Mult::Ghost, _) => ArgPos::Ghost,
            (_, None) => ArgPos::Erased,
            (Mult::Ref, Some(_)) => ArgPos::Borrowed(rt),
            (_, Some(_)) => ArgPos::Passed(rt),
        }
    }
}

/// The module whose imports are the runtime's own host functions; reserved for it.
const RUNTIME_MODULE: &str = "vow";

/// How an `extern proc` parameter crosses to the host.
#[derive(Clone, Copy, PartialEq, Eq)]
enum HostParam {
    Scalar(Ty),
    /// A `ref Str`: the address of its bytes and their count.
    RefStr,
}

/// How an `extern proc`'s parameters are passed, and its result type.
type HostSig = (Vec<HostParam>, Ty);

type LResult<T> = Result<T, Diag>;

struct Lowerer<'e> {
    env: &'e Env,
    types: Types,
    insts: Vec<Rc<DataInst>>,
    /// Instances by data type and per-field representation (kept with its type, or
    /// erased), so two instances share an IR type only when they agree on every field.
    type_by_layout: HashMap<(String, Vec<Vec<Rt>>), TypeId>,
    /// Normal forms, by the structural key of the term and what its context says.
    nf_memo: HashMap<String, TermRef>,
    /// The values of the constants that were used (`constant.rs`).
    constants: HashMap<Name, Expr>,
    /// The addresses of the lists in them.
    lists: Vec<Expr>,
    /// Whether such a value is being lowered: its texts and blocks are static data.
    constant: bool,
    type_by_args: HashMap<String, TypeId>,
    layout_params: HashMap<Name, Vec<LayoutParam>>,
    /// How the number in each field of a data type can be stored (`small.rs`).
    small: HashMap<Name, Rc<Vec<Vec<Cell>>>>,
    fns: FnTable,
    sigs: HashMap<FuncId, Rc<Sig>>,
    func_by_key: HashMap<String, FuncId>,
    instances_of: HashMap<Name, usize>,
    queue: VecDeque<FuncId>,
    templates: Vec<Rc<Template>>,
    template_by_key: HashMap<String, usize>,
    imports: Vec<Import>,
    import_by_name: HashMap<Name, (ImportId, Vec<HostParam>)>,
    exports: Vec<Export>,
    interface: Interface,
    handle_types: host::HandleTypes,
    /// The types themselves, by their numbers.
    handle_terms: Vec<TermRef>,
    /// The signatures of the exports of a library ([`side`]).
    c_exports: Vec<CSig>,
    /// See [`Given`].
    c_long: u8,
    /// The structs of C in the declarations of the program, once somebody asked.
    c_structs: Option<Vec<Rc<vow_core::foreign::CStruct>>>,
    /// What a host of components calls to drop a value of each of them.
    destructors: Vec<FuncId>,
    diags: Vec<Diag>,
    seen_diags: HashSet<(String, Span, String)>,
    concurrency: Concurrency,
    /// The function that is being lowered, and the calls that may wait for another thread: the
    /// function, the place and the name of what is called.
    lowering: Option<FuncId>,
    waits: Vec<(FuncId, Span, String)>,
    /// The same for operations of the system that may wait.
    outside: Vec<(FuncId, Span, String)>,
    /// What each function is made for.
    sources: nest::Sources,
    main_span: Span,
    /// The constructors that the program can build; `None` when nothing is lowered.
    built: Option<Rc<Built>>,
    replaced: Rc<Replaced>,
    stored: stored::Stored,
    /// The program is for a host of WASI.
    wasi: bool,
    /// For [`lower_schedules`].
    sites: Option<Sites>,
    /// Names a place, for the messages of a program that ends itself.
    at: Option<&'e dyn Places>,
}

/// What a parameter of a data type means for the layout.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LayoutParam {
    /// Nothing: a value or a proof.
    Value,
    /// A function on values. The type is instantiated for its argument when that is
    /// closed; otherwise it is treated like a value.
    Function,
    /// A type or a function on types, whose argument must be closed.
    Type,
}

impl LayoutParam {
    /// From the normal form of the parameter's type.
    fn of(ty: &Term) -> LayoutParam {
        if ends_in_universe(ty) {
            LayoutParam::Type
        } else if matches!(ty, Term::Pi { .. }) && !ends_in_eq(ty) {
            LayoutParam::Function
        } else {
            LayoutParam::Value
        }
    }
}

/// The function being lowered: its context and its locals.
struct Cx {
    entries: Vec<Entry>,
    locals: Vec<Ty>,
    span: Span,
    /// The IR name of the function, for naming its loops.
    name: String,
    loops: usize,
    cur_loop: Option<Rc<LoopCx>>,
    /// The next argument list is bound to locals: it is that of a branch of `par let` or of
    /// `spawn`.
    bind_args: bool,
}

impl Cx {
    fn new(entries: Vec<Entry>, locals: Vec<Ty>, span: Span, name: String) -> Cx {
        Cx { entries, locals, span, name, loops: 0, cur_loop: None, bind_args: false }
    }

    fn fresh(&mut self, ty: Ty) -> LocalId {
        self.locals.push(ty);
        LocalId(u32::try_from(self.locals.len() - 1).unwrap_or(u32::MAX))
    }

    /// Evaluates `first` (of type `Unit`) and then `then`.
    fn seq(&mut self, first: Expr, then: Expr) -> Expr {
        let l = self.fresh(Ty::Unit);
        Expr::Let { local: l, val: Box::new(first), body: Box::new(then) }
    }

    fn names(&self) -> Vec<Name> {
        names(&self.entries)
    }

    fn span_or(&self, s: Span) -> Span {
        if s == Span::NONE {
            self.span
        } else {
            s
        }
    }
}

fn err(code: &'static str, span: Span, msg: impl Into<String>) -> Diag {
    Diag::new(code, span, msg)
}

fn internal(span: Span, msg: impl Into<String>) -> Diag {
    Diag::new(E_INTERNAL, span, format!("internal error: {}", msg.into()))
}

fn prim(name: &str) -> Option<(PrimOp, usize)> {
    Some(match name {
        I64_ADD => (PrimOp::Add, 2),
        I64_SUB => (PrimOp::Sub, 2),
        I64_MUL => (PrimOp::Mul, 2),
        // The third is the proof that the result fits.
        I64_ADD_EXACT => (PrimOp::Add, 3),
        I64_SUB_EXACT => (PrimOp::Sub, 3),
        I64_MUL_EXACT => (PrimOp::Mul, 3),
        I64_DIV => (PrimOp::Div, 3),
        I64_REM => (PrimOp::Rem, 3),
        I64_AND => (PrimOp::And, 2),
        I64_OR => (PrimOp::Or, 2),
        I64_XOR => (PrimOp::Xor, 2),
        I64_SHL => (PrimOp::Shl, 2),
        I64_SHR_U => (PrimOp::ShrU, 2),
        I64_SHR_S => (PrimOp::ShrS, 2),
        I64_EQ => (PrimOp::Eq, 2),
        I64_LT => (PrimOp::Lt, 2),
        I64_LE => (PrimOp::Le, 2),
        IO_PRINT_I64 => (PrimOp::PrintI64, 1),
        F64_ADD => (PrimOp::FAdd, 2),
        F64_SUB => (PrimOp::FSub, 2),
        F64_MUL => (PrimOp::FMul, 2),
        F64_DIV => (PrimOp::FDiv, 2),
        F64_EQ => (PrimOp::FEq, 2),
        F64_LT => (PrimOp::FLt, 2),
        F64_LE => (PrimOp::FLe, 2),
        F64_MIN => (PrimOp::FMin, 2),
        F64_MAX => (PrimOp::FMax, 2),
        F64_NEG => (PrimOp::FNeg, 1),
        F64_ABS => (PrimOp::FAbs, 1),
        F64_SQRT => (PrimOp::FSqrt, 1),
        F64_FLOOR => (PrimOp::FFloor, 1),
        F64_CEIL => (PrimOp::FCeil, 1),
        F64_TRUNC => (PrimOp::FTrunc, 1),
        F64_ROUND => (PrimOp::FNearest, 1),
        F64_FROM_I64 => (PrimOp::FFromI64, 1),
        F64_TO_I64 => (PrimOp::FToI64, 1),
        F64_FROM_BITS => (PrimOp::FFromBits, 1),
        F64_TO_BITS => (PrimOp::FToBits, 1),
        F32S_ROUND => (PrimOp::FRound32, 1),
        I64_MUL_HIGH => (PrimOp::MulHigh, 2),
        I64_CTZ => (PrimOp::Ctz, 1),
        _ => return None,
    })
}

/// The type of the runtime arguments of a primitive that `prim` gives: each takes values of
/// one type only.
fn prim_param(op: PrimOp) -> Ty {
    match op {
        PrimOp::FAdd
        | PrimOp::FSub
        | PrimOp::FMul
        | PrimOp::FDiv
        | PrimOp::FEq
        | PrimOp::FLt
        | PrimOp::FLe
        | PrimOp::FMin
        | PrimOp::FMax
        | PrimOp::FNeg
        | PrimOp::FAbs
        | PrimOp::FSqrt
        | PrimOp::FFloor
        | PrimOp::FCeil
        | PrimOp::FTrunc
        | PrimOp::FNearest
        | PrimOp::FRound32
        | PrimOp::FToI64
        | PrimOp::FToBits => Ty::F64,
        _ => Ty::I64,
    }
}

/// The multiplicities of a primitive's parameters: the proof that a divisor is not zero, or that a sum fits, is
/// ghost.
fn prim_mults(op: PrimOp, arity: usize) -> Vec<Mult> {
    let mut out = vec![Mult::Many; arity];
    if matches!(op, PrimOp::Add | PrimOp::Sub | PrimOp::Mul | PrimOp::Div | PrimOp::Rem) && arity == 3 {
        out[2] = Mult::Ghost;
    }
    out
}

/// A normal form in scope of the entries `scope`, none of which exists at run time. One
/// that stands for a type or a function and has a definition does not occur in the term.
#[derive(Clone)]
struct Nf {
    term: TermRef,
    scope: Vec<Entry>,
}

impl Nf {
    fn show(&self) -> String {
        pretty(&self.term, &names(&self.scope))
    }

    /// The type of the first variable in the term that stands for a type, if there is one.
    /// Nothing is known about how its values look.
    fn unknown_type(&self) -> Option<Name> {
        let mut out = None;
        free_vars(&self.term, 0, &mut |i| {
            if let Some(e) = self.scope.len().checked_sub(1 + i as usize).and_then(|l| self.scope.get(l)) {
                if out.is_none() && ends_in_universe(&e.ty) {
                    out = Some(e.name.clone());
                }
            }
        });
        out
    }
}

fn names(entries: &[Entry]) -> Vec<Name> {
    entries.iter().map(|e| e.name.clone()).collect()
}

/// The entries of a context that a term depends on, through its free variables and the
/// types and definitions of those.
struct Context {
    /// Outermost first.
    levels: Vec<usize>,
    /// The position of each of them in `levels`.
    rank: HashMap<usize, u32>,
}

impl Context {
    fn of(entries: &[Entry], t: &TermRef) -> Context {
        Context::of_all(entries, std::slice::from_ref(t))
    }

    fn of_all(entries: &[Entry], terms: &[TermRef]) -> Context {
        let mut seen: HashSet<usize> = HashSet::new();
        let mut levels: Vec<usize> = Vec::new();
        let mut work = Vec::new();
        let mark = |base: usize, seen: &mut HashSet<usize>, work: &mut Vec<usize>, i: u32| {
            if let Some(l) = base.checked_sub(1 + i as usize) {
                if seen.insert(l) {
                    work.push(l);
                }
            }
        };
        for t in terms {
            free_vars(t, 0, &mut |i| mark(entries.len(), &mut seen, &mut work, i));
        }
        while let Some(l) = work.pop() {
            levels.push(l);
            let e = &entries[l];
            free_vars(&e.ty, 0, &mut |i| mark(l, &mut seen, &mut work, i));
            if let Some(v) = e.def.term() {
                free_vars(v, 0, &mut |i| mark(l, &mut seen, &mut work, i));
            }
        }
        levels.sort_unstable();
        let rank = levels.iter().enumerate().map(|(i, l)| (*l, i as u32)).collect();
        Context { levels, rank }
    }

    /// Rewrites a term in scope of the entries below `base` into scope of the entries of
    /// this context below `base`. Every free variable of such a term is one of them, by
    /// construction.
    fn rename(&self, t: &TermRef, base: usize) -> TermRef {
        let below = self.levels.partition_point(|l| *l < base) as u32;
        map_free(t, 0, &mut |r, k| {
            let pos = base.checked_sub(1 + r as usize).and_then(|l| self.rank.get(&l)).copied().unwrap_or(0);
            var(below.saturating_sub(1 + pos) + k)
        })
    }

    /// The entries of this context, for use in types only, and what identifies them.
    fn scope(&self, entries: &[Entry]) -> (Vec<Entry>, String) {
        let mut id = String::new();
        let scope = self.levels.iter().map(|&l| {
            let e = &entries[l];
            let ty = self.rename(&e.ty, l);
            let def = e.def.renamed(self, l);
            id.push(';');
            id.push_str(&key(&ty));
            if let Some(d) = def.term() {
                id.push('=');
                id.push_str(&key(d));
            }
            Entry::new(&e.name, &ty, def, Slot::Erased)
        });
        (scope.collect(), id)
    }
}

/// The multiplicities of the parameters of a global function or constructor.
fn mults_of(env: &Env, name: &str) -> Option<Vec<Mult>> {
    if env.is_derived(name) {
        // `f.unfold`: every parameter is ghost.
        return match env.decl(name)? {
            Decl::Fn(f) => Some(vec![Mult::Ghost; f.params.len()]),
            _ => None,
        };
    }
    if overflow::overflowing(name).is_some() {
        return Some(vec![Mult::Many; 2]);
    }
    if let Some((op, n)) = prim(name) {
        return Some(prim_mults(op, n));
    }
    match env.decl(name)? {
        Decl::Fn(f) => Some(f.params.iter().map(|p| p.mult).collect()),
        Decl::Extern(e) => Some(e.params.iter().map(|p| p.mult).collect()),
        Decl::Data(d) if *d.name != *name => {
            let bare = name.rsplit('.').next().unwrap_or(name);
            let c = d.ctors.iter().find(|c| &*c.name == bare)?;
            let mut out = vec![Mult::Ghost; d.params.len()];
            out.extend(c.fields.iter().map(|f| f.mult));
            Some(out)
        }
        _ => None,
    }
}

/// A pseudo-global that `walk_globals` reports for `loop`, `continue` and `break`: they
/// are effects, like a proc call. Not a valid identifier, so no declaration has it.
const LOOP_MARK: &str = "<loop>";

impl<'e> Lowerer<'e> {
    fn new(env: &'e Env) -> Self {
        Lowerer {
            env,
            types: Types::default(),
            insts: Vec::new(),
            type_by_layout: HashMap::new(),
            nf_memo: HashMap::new(),
            constants: HashMap::new(),
            lists: Vec::new(),
            constant: false,
            type_by_args: HashMap::new(),
            layout_params: HashMap::new(),
            small: HashMap::new(),
            fns: FnTable::default(),
            sigs: HashMap::new(),
            func_by_key: HashMap::new(),
            instances_of: HashMap::new(),
            queue: VecDeque::new(),
            templates: Vec::new(),
            template_by_key: HashMap::new(),
            imports: Vec::new(),
            import_by_name: HashMap::new(),
            exports: Vec::new(),
            interface: Interface::default(),
            handle_types: HashMap::new(),
            handle_terms: Vec::new(),
            c_exports: Vec::new(),
            c_structs: None,
            destructors: Vec::new(),
            diags: Vec::new(),
            seen_diags: HashSet::new(),
            concurrency: Concurrency::default(),
            lowering: None,
            waits: Vec::new(),
            outside: Vec::new(),
            sources: nest::Sources::default(),
            main_span: Span::NONE,
            built: None,
            replaced: Rc::default(),
            stored: stored::Stored::default(),
            wasi: false,
            sites: None,
            at: None,
            c_long: 8,
        }
    }

    fn push_diag(&mut self, d: Diag) {
        if self.seen_diags.insert((d.code.to_string(), d.span, d.message.clone())) {
            self.diags.push(d);
        }
    }

    fn main(&mut self) -> LResult<FuncId> {
        let Some(Decl::Fn(f)) = self.env.decl("main") else {
            return Err(err(E_NO_MAIN, Span::NONE, "the program has no `main`: add `proc main() { .. }`, where it begins"));
        };
        self.main_span = f.span;
        self.main_type(f)?;
        let f = f.clone();
        let cx = Cx::new(Vec::new(), Vec::new(), f.span, String::new());
        self.func_instance(&f, &cx, &[], f.span).map(|(id, _)| id)
    }

    /// Whether `f`, the declaration of `main`, is `proc main() -> i64`.
    fn main_type(&self, f: &FnDecl) -> LResult<()> {
        let ret = self.env.normalize(&f.ret);
        let ret_ok = matches!(&*ret, Term::Global { name, .. } if &**name == I64);
        if f.kind == FnKind::Proc && f.params.is_empty() && ret_ok {
            return Ok(());
        }
        let kind = if f.kind == FnKind::Proc { "proc" } else { "fn" };
        let names: Vec<Name> = f.params.iter().map(|p| p.name.clone()).collect();
        Err(err(E_MAIN_TYPE, f.span, "`main` must be declared as `proc main() -> i64`").note(format!(
            "actual: {kind} main with {} parameter(s) returning {}",
            f.params.len(),
            pretty(&f.ret, &names)
        )))
    }

    /// The `main` of a test program: `if name() { pass } else { fail }`, and with several tests that of the one that
    /// is asked for.
    fn test_main(&mut self, t: TestEntry) -> LResult<FuncId> {
        let mut runs = Vec::new();
        for name in t.names {
            let Some(Decl::Fn(f)) = self.env.decl(name) else {
                return Err(internal(Span::NONE, "a test that is not a declared function"));
            };
            self.main_span = f.span;
            if f.kind != FnKind::Proc || !f.params.is_empty() {
                return Err(internal(f.span, "a test that is not a proc without parameters"));
            }
            let f = f.clone();
            let cx = Cx::new(Vec::new(), Vec::new(), f.span, String::new());
            let (test, _) = self.func_instance(&f, &cx, &[], f.span)?;
            runs.push(Expr::If {
                cond: Box::new(Expr::Call { func: test, args: Vec::new() }),
                then: Box::new(Expr::Int(t.pass)),
                els: Box::new(Expr::Int(t.fail)),
                result: Ty::I64,
            });
        }
        if runs.len() <= 1 {
            let run = runs.pop().ok_or_else(|| internal(Span::NONE, "a test program without a test"))?;
            return Ok(self.define_main(run));
        }
        /// The one of `runs` whose number, counted from `first`, is `which`: as a tree, since an `If` nests.
        fn choose(which: LocalId, first: i64, mut runs: Vec<Expr>) -> Expr {
            if runs.len() == 1 {
                return runs.remove(0);
            }
            let upper = runs.split_off(runs.len() / 2);
            let middle = first + runs.len() as i64;
            Expr::If {
                cond: Box::new(Expr::Prim { op: PrimOp::Lt, args: vec![Expr::Local(which), Expr::Int(middle)] }),
                then: Box::new(choose(which, first, runs)),
                els: Box::new(choose(which, middle, upper)),
                result: Ty::I64,
            }
        }
        let (which, closed) = (LocalId(0), LocalId(1));
        // Without a number no test may run: it would be the wrong one.
        let end = runs.len() as i64;
        let known = |body, op, args: [Expr; 2]| Expr::If {
            cond: Box::new(Expr::Prim { op, args: args.into() }),
            then: Box::new(body),
            els: Box::new(Expr::Int(0)),
            result: Ty::I64,
        };
        let body = known(choose(which, 0, runs), PrimOp::Lt, [Expr::Local(which), Expr::Int(end)]);
        let body = known(body, PrimOp::Le, [Expr::Int(0), Expr::Local(which)]);
        let sys = |op, args: &[i64]| Box::new(Expr::Prim { op: PrimOp::Sys(op), args: args.iter().map(|n| Expr::Int(*n)).collect() });
        // SEEK_END
        let body = Expr::Let { local: closed, val: sys(vow_ir::SysOp::Close, &[WHICH]), body: Box::new(body) };
        let body = Expr::Let { local: which, val: sys(vow_ir::SysOp::Lseek, &[WHICH, 0, 2]), body: Box::new(body) };
        Ok(self.define_main_with(vec![Ty::I64; 2], body))
    }

    fn define_main(&mut self, body: Expr) -> FuncId {
        self.define_main_with(Vec::new(), body)
    }

    fn define_main_with(&mut self, locals: Vec<Ty>, body: Expr) -> FuncId {
        let id = self.fns.reserve();
        self.fns.define(id, Func { name: "main".into(), params: 0, locals, ret: Ty::I64, body });
        id
    }

    // ----- Host interface (9.4) -----

    /// Checks every `extern proc`, reachable or not: its signature, and that all externs
    /// bound to one import agree on it (they are then aliases of one host function).
    fn check_externs(&mut self) {
        let mut externs: Vec<ExternDecl> = self
            .env
            .linked()
            .into_iter()
            .filter_map(|d| match d {
                Decl::Extern(e) if matches!(e.link, Link::Import { .. }) => Some(e.clone()),
                _ => None,
            })
            .collect();
        // In source order, so that a conflict is reported at the later declaration.
        externs.sort_by_key(|e| (e.span.file, e.span.start));
        let mut bound: HashMap<(Name, Name), (Name, HostSig)> = HashMap::new();
        for e in externs {
            let Link::Import { module, name } = &e.link else { continue };
            let sig = match self.extern_sig(&e) {
                Ok(sig) => sig,
                Err(d) => {
                    self.push_diag(d);
                    continue;
                }
            };
            match bound.entry((module.clone(), name.clone())) {
                hash_map::Entry::Vacant(v) => {
                    v.insert((e.name.clone(), sig));
                }
                hash_map::Entry::Occupied(o) if o.get().1 != sig => {
                    let first = o.get().0.clone();
                    self.push_diag(
                        err(
                            E_EXTERN_SIG,
                            e.span,
                            format!("`extern proc {}`: the import \"{module}\" \"{name}\" is already bound with a different signature by `{first}`", e.name),
                        )
                        .note("externs bound to the same import must have the same parameter types and result type (LANGUAGE.md 9.4)"),
                    );
                }
                hash_map::Entry::Occupied(_) => {}
            }
        }
    }

    /// Checks one `extern proc`: how each of its parameters is passed, and its result type.
    fn extern_sig(&mut self, e: &ExternDecl) -> LResult<HostSig> {
        let bad = |span: Span, what: String| {
            err(E_EXTERN_SIG, span, format!("`extern proc {}`: {what}", e.name)).note(
                "an extern's parameters may be `i64`, `f64`, `Bool` or `ref Str`, and its result `i64`, `f64`, `Bool` or `Unit` (LANGUAGE.md 9.4)",
            )
        };
        if matches!(&e.link, Link::Import { module, .. } if &**module == RUNTIME_MODULE) {
            return Err(err(
                E_EXTERN_SIG,
                e.span,
                format!("`extern proc {}`: the import module \"{RUNTIME_MODULE}\" is reserved for the runtime", e.name),
            )
            .note("import the function from a module of your own (LANGUAGE.md 9.4)"));
        }
        let mut entries = Vec::new();
        let mut out = Vec::new();
        for p in &e.params {
            let pspan = if p.span == Span::NONE { e.span } else { p.span };
            let nf = self.normalize_in(&entries, &p.ty, pspan)?;
            let shown = nf.show();
            let name = match &*nf.term {
                Term::Global { name, .. } => Some(&**name),
                _ => None,
            };
            let kind = match (p.mult, name) {
                (Mult::Many, Some(I64)) => HostParam::Scalar(Ty::I64),
                (Mult::Many, Some(BOOL)) => HostParam::Scalar(Ty::Bool),
                (Mult::Many, Some(F64)) => HostParam::Scalar(Ty::F64),
                (Mult::Ref, Some(STR)) => HostParam::RefStr,
                (Mult::Ghost, _) => {
                    return Err(bad(pspan, format!("parameter `{}` is ghost; a host function has no ghost parameters", p.name)))
                }
                (Mult::Linear, Some(STR)) => {
                    return Err(bad(pspan, format!("parameter `{}` takes ownership of a `Str`; pass it as `ref {}: Str`", p.name, p.name)))
                }
                _ => return Err(bad(pspan, format!("parameter `{}` has type `{shown}`", p.name))),
            };
            out.push(kind);
            entries.push(Entry::new(&p.name, &p.ty, Def::Abstract, Slot::Erased));
        }
        let rspan = e.ret.span().to(e.span);
        let nf = self.normalize_in(&entries, &e.ret, rspan)?;
        let ret = match &*nf.term {
            Term::Global { name, .. } if &**name == I64 => Ty::I64,
            Term::Global { name, .. } if &**name == BOOL => Ty::Bool,
            Term::Global { name, .. } if &**name == UNIT => Ty::Unit,
            Term::Global { name, .. } if &**name == F64 => Ty::F64,
            _ => return Err(bad(e.span, format!("the result has type `{}`", nf.show()))),
        };
        Ok((out, ret))
    }

    /// The import for `e`, created on first use.
    fn import_for(&mut self, e: &ExternDecl) -> LResult<(ImportId, Vec<HostParam>)> {
        if let Some(i) = self.import_by_name.get(&e.name) {
            return Ok(i.clone());
        }
        let Link::Import { module, name } = &e.link else { return Err(internal(e.span, "not an extern")) };
        let (params, ret) = self.extern_sig(e)?;
        let mut tys = Vec::new();
        for p in &params {
            match p {
                HostParam::Scalar(t) => tys.push(*t),
                HostParam::RefStr => tys.extend([Ty::I64, Ty::I64]),
            }
        }
        // Two externs may stand for one function.
        let import = Import { module: module.to_string(), name: name.to_string(), params: tys, ret, c: None };
        let at = self.imports.iter().position(|i| *i == import).unwrap_or_else(|| {
            self.imports.push(import);
            self.imports.len() - 1
        });
        let id = ImportId(u32::try_from(at).unwrap_or(u32::MAX));
        self.import_by_name.insert(e.name.clone(), (id, params.clone()));
        Ok((id, params))
    }

    /// Every `export` function, sorted by name. `main` is left out: it is exported anyway.
    fn export_decls(&self) -> Vec<FnDecl> {
        self.env
            .linked()
            .into_iter()
            .filter_map(|d| match d {
                Decl::Fn(f) if f.export && &*f.name != "main" => Some(f.clone()),
                _ => None,
            })
            .collect()
    }

    // ----- Effects -----

    fn is_proc_name(&self, name: &str) -> bool {
        name == IO_PRINT_I64
            || name == LOOP_MARK
            || match self.env.decl(name) {
                Some(Decl::Fn(f)) => f.kind == FnKind::Proc && &*f.name == name,
                Some(Decl::Extern(e)) => e.kind == FnKind::Proc && &*e.name == name,
                _ => false,
            }
    }

    /// Whether `t` mentions a proc or contains a loop anywhere.
    fn mentions_proc(&self, t: &Term) -> bool {
        let found = RefCell::new(false);
        walk_globals(t, &mut |n| {
            if !*found.borrow() && self.is_proc_name(n) {
                *found.borrow_mut() = true;
            }
        });
        found.into_inner()
    }

    /// The multiplicities of the parameters of a global function or constructor.
    fn param_mults(&self, name: &str) -> Option<Vec<Mult>> {
        mults_of(self.env, name)
    }

    /// Whether the runtime positions of `t` (in scope of `cx` and `k` more binders)
    /// consume a linear variable of `cx`. Such a term may free or mutate memory, so it is
    /// never dropped, whatever its type.
    fn consumes_linear(&self, cx: &Cx, t: &TermRef, k: u32) -> bool {
        match &**t {
            Term::Var { idx, .. } => {
                // In an instance of a generic function, a linear binder may have a type that
                // does not exist at run time, such as a proof.
                let real = |e: &Entry| e.lin && !matches!(e.slot, Slot::Erased);
                *idx >= k && cx.entries.len().checked_sub(1 + (idx - k) as usize).is_some_and(|l| real(&cx.entries[l]))
            }
            Term::App { .. } => {
                let (head, args) = spine(t);
                let mults = match &**head {
                    Term::Global { name, .. } => self.param_mults(name),
                    Term::Var { idx, .. } if *idx >= k => {
                        match cx.entries.len().checked_sub(1 + (idx - k) as usize).map(|l| &cx.entries[l].slot) {
                            Some(Slot::Func(f)) => Some(f.ty.params.iter().map(|(m, _)| *m).collect()),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                match mults {
                    Some(m) => args.iter().enumerate().any(|(i, a)| match m.get(i) {
                        Some(Mult::Ghost) => false,
                        Some(Mult::Ref) => self.place_consumes(cx, a, k),
                        _ => self.consumes_linear(cx, a, k),
                    }),
                    None => self.consumes_linear(cx, head, k) || args.iter().any(|a| self.consumes_linear(cx, a, k)),
                }
            }
            Term::Let { mult, val, body, .. } => self.value_consumes(cx, *mult, val, k) || self.consumes_linear(cx, body, k + 1),
            Term::Match { scrut, eq_name, arms, borrow, .. } => {
                (if *borrow { self.place_consumes(cx, scrut, k) } else { self.consumes_linear(cx, scrut, k) })
                    || arms.iter().any(|a| {
                        let n = a.binders.len() as u32 + u32::from(eq_name.is_some());
                        self.consumes_linear(cx, &a.body, k + n)
                    })
            }
            Term::EqElim { base, .. } => self.consumes_linear(cx, base, k),
            _ => false,
        }
    }

    /// The same for the value of a `let`, a field or an argument with the multiplicity `mult`.
    fn value_consumes(&self, cx: &Cx, mult: Mult, t: &TermRef, k: u32) -> bool {
        match mult {
            Mult::Ghost => false,
            Mult::Ref => self.place_consumes(cx, t, k),
            Mult::Many | Mult::Linear => self.consumes_linear(cx, t, k),
        }
    }

    /// The same for a borrowed term: the place itself is not consumed, but evaluating an
    /// index in it may consume something.
    fn place_consumes(&self, cx: &Cx, t: &TermRef, k: u32) -> bool {
        match &**t {
            Term::Var { .. } => false,
            Term::Match { scrut, eq_name, arms, borrow, .. } => {
                self.value_consumes(cx, if *borrow { Mult::Ref } else { Mult::Many }, scrut, k)
                    || arms.iter().any(|a| self.place_consumes(cx, &a.body, k + a.binders.len() as u32 + u32::from(eq_name.is_some())))
            }
            Term::Let { mult, val, body, .. } => self.value_consumes(cx, *mult, val, k) || self.place_consumes(cx, body, k + 1),
            Term::App { .. } => {
                let (head, args) = spine(t);
                match &**head {
                    Term::Global { name, .. } if matches!(self.env.decl(name), Some(Decl::Data(_))) => {
                        let mults = self.param_mults(name).unwrap_or_default();
                        let lent = |m: Mult| if m == Mult::Linear { Mult::Ref } else { m };
                        args.iter().zip(mults).any(|(a, m)| self.value_consumes(cx, lent(m), a, k))
                    }
                    _ => self.consumes_linear(cx, t, k),
                }
            }
            _ => self.consumes_linear(cx, t, k),
        }
    }

    /// Whether `t` must be evaluated even when its value is not needed.
    fn has_effect(&self, cx: &Cx, t: &TermRef, lent: bool) -> bool {
        let consumes = if lent { Self::place_consumes } else { Self::consumes_linear };
        self.mentions_proc(t) || self.mentions_proc_value(cx, t) || consumes(self, cx, t, 0)
    }

    // ----- Normalisation in a context -----

    /// The normal form of `t`, a term in scope of `entries`. Only the entries `t`
    /// depends on (transitively, through their types and definitions) are given to the
    /// kernel, renumbered. The work is proportional to what `t` depends on, not to the
    /// length of the context, and the normal form of the same term in the same context is
    /// computed once.
    fn normalize_in(&mut self, entries: &[Entry], t: &TermRef, span: Span) -> LResult<Nf> {
        let context = Context::of(entries, t);
        let term = context.rename(t, entries.len());
        let (scope, id) = context.scope(entries);
        let memo_key = key(&term) + &id;
        if let Some(nf) = self.nf_memo.get(&memo_key) {
            return Ok(Nf { term: nf.clone(), scope });
        }
        let bindings: Vec<Binding> =
            scope.iter().map(|e| Binding { name: e.name.clone(), ty: e.ty.clone(), def: e.def.term().cloned() }).collect();
        let Some(nf) = self.env.normalize_in(&bindings, &term) else {
            return Err(err(E_NOT_RUNTIME_TYPE, span, "cannot normalise this type for code generation")
                .note(format!("type: {}", pretty(t, &names(entries)))));
        };
        self.nf_memo.insert(memo_key, nf.clone());
        Ok(Nf { term: nf, scope })
    }

    /// Rejects a type argument that depends on a type nothing is known about.
    fn known_type(&self, nf: &Nf, span: Span, what: &str) -> LResult<()> {
        let Some(name) = nf.unknown_type() else { return Ok(()) };
        Err(err(
            E_OPEN_TYPE_ARG,
            span,
            format!("{what} depends on the type `{name}`, which is not known at run time (no polymorphism at run time)"),
        )
        .note(format!("type: {}", nf.show())))
    }

    /// The runtime type of a normal-form type. `what` describes the value for messages.
    fn classify(&mut self, nf: &Nf, span: Span, what: &str) -> LResult<Rt> {
        let t = &nf.term;
        match &**t {
            Term::Eq { .. } => return Ok(None),
            Term::Type { .. } | Term::Own { .. } => {
                return Err(err(E_TYPE_VALUE, span, format!("{what} has a universe type and cannot exist at run time"))
                    .note(format!("type: {}", nf.show())))
            }
            Term::Pi { .. } => {
                return Err(err(
                    E_FUNCTION_VALUE,
                    span,
                    format!("{what} is a function; at run time a function can only be passed as an argument and called"),
                )
                .note(format!("type: {}", nf.show()))
                .note("to store or return one, make a `fun.Proc` of it (std/fun.vow)"))
            }
            _ => {}
        }
        let (head, args) = spine(t);
        if let Term::Global { name, .. } = &**head {
            match (&**name, args.len()) {
                (I64, 0) => return Ok(Some(Ty::I64)),
                (BOOL, 0) => return Ok(Some(Ty::Bool)),
                (UNIT, 0) => return Ok(Some(Ty::Unit)),
                (F64, 0) => return Ok(Some(Ty::F64)),
                (STR | IO_HANDLE, 0) => return Ok(Some(Ty::I64)),
                (ARRAY, 2) => {
                    let elem = Nf { term: args[0].clone(), scope: nf.scope.clone() };
                    self.elem_rt(&elem, span)?;
                    return Ok(Some(Ty::I64));
                }
                (BYTES, 1) => return Ok(Some(Ty::I64)),
                (_, 0) if self.is_stop(name) => return Ok(Some(Ty::I64)),
                (I32S | I16S | F32S, 1) => return Ok(Some(Ty::I64)),
                (_, 0) if self.vector_type(name).is_some() => return Ok(self.vector_type(name)),
                // The elements are looked at by the operations that touch one: the type of
                // the elements may be a data type whose fields are being laid out now.
                (VEC, 1) if self.is_vec(name) => {
                    self.known_type(nf, span, "the type of a vector's elements")?;
                    return Ok(Some(Ty::I64));
                }
                (_, 1) if self.is_arc(name) => {
                    self.known_type(nf, span, "the type of the value of a handle")?;
                    return Ok(Some(Ty::I64));
                }
                (_, 1) if self.is_chan(name) => {
                    self.known_type(nf, span, "the type of a channel's values")?;
                    return Ok(Some(Ty::I64));
                }
                (_, 2) if self.is_stored(name) => {
                    self.known_type(nf, span, "the type of a stored function")?;
                    return Ok(Some(Ty::I64));
                }
                _ => {}
            }
            // The builtin types are above, so this is an `extern "C" type`: a pointer.
            if args.is_empty() && matches!(self.env.decl(name), Some(Decl::TypeConst(c)) if c.params.is_empty() && c.sort == Sort::Own) {
                return Ok(Some(Ty::I64));
            }
            if let Some(Decl::Data(d)) = self.env.decl(name) {
                if d.name == *name && d.params.len() == args.len() {
                    let d = d.clone();
                    let args: Vec<TermRef> = args.into_iter().cloned().collect();
                    return self.data_instance(&d, &args, nf, span).map(|t| Some(Ty::Data(t)));
                }
            }
        }
        self.known_type(nf, span, &format!("the type of {what}"))?;
        Err(err(
            E_NOT_RUNTIME_TYPE,
            span,
            format!(
                "{what} has a type that does not normalise to i64, f64, Bool, Unit, Str, Array, Bytes, I32s, I16s, F32s or a data type"
            ),
        )
        .note(format!("type: {}", nf.show())))
    }

    /// The representation of an array's elements, from the normal form of `T`.
    fn elem_rt(&mut self, elem: &Nf, span: Span) -> LResult<Rt> {
        self.known_type(elem, span, "the type of the elements")?;
        self.classify(elem, span, "an array element")
    }

    fn rt_of(&mut self, entries: &[Entry], ty: &TermRef, span: Span, what: &str) -> LResult<Rt> {
        let nf = self.normalize_in(entries, ty, span)?;
        self.classify(&nf, span, what)
    }

    // ----- Data types -----

    /// What each parameter of `d` means for its layout.
    fn layout_params(&mut self, d: &DataDecl) -> LResult<Vec<LayoutParam>> {
        if let Some(v) = self.layout_params.get(&d.name) {
            return Ok(v.clone());
        }
        let mut entries = Vec::new();
        let mut out = Vec::new();
        for p in &d.params {
            let nf = self.normalize_in(&entries, &p.ty, p.span)?;
            out.push(LayoutParam::of(&nf.term));
            entries.push(Entry::new(&p.name, &p.ty, Def::Abstract, Slot::Erased));
        }
        self.layout_params.insert(d.name.clone(), out.clone());
        Ok(out)
    }

    /// Whether a value of the type `ty` may have one of the data type `data` in it, not behind a
    /// pointer: whether it is mentioned outside the arguments of vectors and of the types in
    /// `HANDLES`, whose values look the same whatever these are.
    fn contains_data(&self, ty: &TermRef, data: &str) -> bool {
        let pointer =
            |n: &str| n != data && (SEQUENCES.contains(&n) || HANDLES.contains(&n)) && matches!(self.env.decl(n), Some(Decl::TypeConst(_)));
        let mut found = false;
        walk_globals_but(ty, &pointer, &mut |n| found |= n == data);
        found
    }

    /// What is in the block of the boxed field `field` of the constructor `ctor` of `d`, whose
    /// instance `ty` with the type arguments `args` is known. The type is worked out here, not
    /// with the instance: it contains the instance. (Nor is it part of the instance's layout,
    /// which types with different blocks may share.)
    fn in_block(
        &mut self,
        cx: &mut Cx,
        d: &DataDecl,
        (ctor, field): (usize, usize),
        args: &[TermRef],
        ty: TypeId,
        span: Span,
    ) -> LResult<TypeId> {
        let fields = &d.ctors[ctor].fields;
        if matches!(&**spine(&fields[field].ty).0, Term::Global { name, .. } if *name == d.name) {
            return Ok(ty);
        }
        let base = cx.entries.len();
        for (j, f) in fields[..field].iter().enumerate() {
            cx.entries.push(Entry::new(&f.name, &subst_params(&f.ty, args, j as u32), Def::Abstract, Slot::Erased));
        }
        let what = format!("field `{}` of `{}.{}`", fields[field].name, d.name, d.ctors[ctor].name);
        let rt = self.rt_of(&cx.entries, &subst_params(&fields[field].ty, args, field as u32), span, &what);
        cx.entries.truncate(base);
        match rt? {
            Some(Ty::Data(t)) => Ok(t),
            other => Err(internal(span, format!("{what} is in a block, but is {other:?}"))),
        }
    }

    /// Whether the program can build a value with this constructor ([`Built`]).
    fn can_build(&self, data: &str, ctor: &str) -> bool {
        self.built.as_ref().is_none_or(|b| b.has(data, ctor))
    }

    /// Asked wherever a value is made: see [`Built`] for what the answer protects.
    fn check_built(&self, ty: TypeId, ctor: usize, span: Span) -> LResult<()> {
        let inst = &self.insts[ty.0 as usize];
        match inst.ctor_names.get(ctor) {
            Some(c) if self.can_build(&inst.data, c) => Ok(()),
            _ => Err(internal(span, format!("constructor {ctor} of `{}` is built where nothing was expected to build it", inst.data))),
        }
    }

    fn data_instance(&mut self, d: &DataDecl, args: &[TermRef], at: &Nf, span: Span) -> LResult<TypeId> {
        let shown = || format!("type: {}", at.show());
        if d.ctors.is_empty() {
            return Err(
                err(E_EMPTY_TYPE, span, format!("`{}` has no constructors, so no value of it can exist at run time", d.name)).note(shown())
            );
        }
        // In a linear type, a field whose type is the type itself or another data type that has
        // it as an argument is boxed: values of finite size are not possible otherwise. The block
        // belongs to the value that has the field. That is never a value that may be copied: such
        // a type with such a field is refused here, and one with a linear field by the kernel.
        let recursive = |l: &Lowerer, f: &vow_core::Param| f.mult != Mult::Ghost && l.contains_data(&f.ty, &d.name);
        for c in &d.ctors {
            for f in &c.fields {
                if d.sort != Sort::Own && recursive(self, f) {
                    return Err(err(
                        E_RECURSIVE_DATA,
                        span,
                        format!(
                            "`{}` is recursive (field `{}` of `{}.{}`); only linear (`: Own`) recursive data types exist at run time",
                            d.name, f.name, d.name, c.name
                        ),
                    )
                    .note(shown()));
                }
            }
        }
        let layout = self.layout_params(d)?;
        // What the type arguments depend on comes before the parameters.
        let types: Vec<TermRef> = args.iter().zip(&layout).filter(|(_, k)| **k == LayoutParam::Type).map(|(a, _)| a.clone()).collect();
        let context = Context::of_all(&at.scope, &types);
        let (mut base, id) = context.scope(&at.scope);
        let scope_names = names(&base);
        let mut key = d.name.to_string();
        let mut shown_args = Vec::new();
        let mut defs = Vec::new();
        for (a, kind) in args.iter().zip(&layout) {
            key.push('|');
            let known = match kind {
                LayoutParam::Type => {
                    let nf = Nf { term: a.clone(), scope: at.scope.clone() };
                    self.known_type(&nf, span, &format!("a type argument of `{}`", d.name))?;
                    true
                }
                LayoutParam::Function => is_closed(a),
                LayoutParam::Value => false,
            };
            defs.push(if known {
                let a = context.rename(a, at.scope.len());
                key.push_str(&self::term::key(&a));
                shown_args.push(pretty(&a, &scope_names));
                Def::Argument(shift(&a, defs.len() as u32))
            } else {
                Def::Abstract
            });
        }
        key.push_str(&id);
        if let Some(t) = self.type_by_args.get(&key) {
            return Ok(*t);
        }
        if key.len() > MAX_KEY_LEN || self.type_by_args.len() >= MAX_INSTANCES * 10 {
            return Err(err(E_TOO_MANY_INSTANCES, span, format!("too many or too large instances of `{}`", d.name))
                .note(format!("limit: type arguments of at most {MAX_KEY_LEN} characters")));
        }
        base.extend(d.params.iter().zip(defs).map(|(p, def)| Entry::new(&p.name, &p.ty, def, Slot::Erased)));
        let mut fields = Vec::new();
        let mut boxed = Vec::new();
        let mut ctor_defs = Vec::new();
        for c in &d.ctors {
            let mut entries = base.clone();
            let mut rts = Vec::new();
            let mut bx = Vec::new();
            let built = self.can_build(&d.name, &c.name);
            for f in &c.fields {
                let b = recursive(self, f);
                let rt = if f.mult == Mult::Ghost {
                    None
                } else if b {
                    Some(Ty::I64)
                } else {
                    let what = format!("field `{}` of `{}.{}`", f.name, d.name, c.name);
                    let fspan = if f.span == Span::NONE { span } else { f.span };
                    self.rt_of(&entries, &f.ty, fspan, &what).map_err(|e| e.note(format!("in the data type {}", at.show())))?
                };
                // What nobody builds needs no room for its fields.
                rts.push(rt.filter(|_| built));
                bx.push(b && built);
                entries.push(Entry::new(&f.name, &f.ty, Def::Abstract, Slot::Erased));
            }
            let runtime: Vec<Ty> = rts.iter().flatten().copied().collect();
            ctor_defs.push(CtorDef { name: c.name.to_string(), fields: runtime });
            fields.push(rts);
            boxed.push(bx);
        }
        let name = if shown_args.is_empty() { d.name.to_string() } else { format!("{}({})", d.name, shown_args.join(", ")) };
        // Boxed fields are `I64` in the layout key, so the key also records which fields
        // are boxed: a boxed field and an `i64` field are different layouts.
        let lkey_name = if boxed.iter().flatten().any(|b| *b) { format!("{}#boxed", d.name) } else { d.name.to_string() };
        let lkey = (lkey_name, fields.clone());
        // Those of the fields that exist. They are the same for all instances with this key.
        let small = self.declared_cells(d);
        let of_ctor =
            |(cells, rts): (&Vec<Cell>, &Vec<Rt>)| cells.iter().zip(rts).filter(|(_, rt)| rt.is_some()).map(|(c, _)| *c).collect();
        let cells = small.iter().zip(&fields).map(of_ctor).collect();
        let declared = Declared { cells, in_blocks: boxed.iter().flatten().any(|b| *b) };
        let id = match self.type_by_layout.get(&lkey) {
            Some(t) => *t,
            None => {
                let Some(id) = self.types.add(TypeDef { name, ctors: ctor_defs }, &declared) else {
                    let most = vow_backend::limits::MAX_VALUE_SLOTS;
                    return Err(err(E_LIMIT, span, format!("a value of `{}` takes more than {most} slots of 8 bytes", at.show())).note(
                        "limit: a value of a data type is stored whole, with the values in its fields; put large data in an `Array`",
                    ));
                };
                self.insts.push(Rc::new(DataInst {
                    fields,
                    boxed,
                    ctor_names: d.ctors.iter().map(|c| c.name.clone()).collect(),
                    data: d.name.clone(),
                }));
                self.type_by_layout.insert(lkey, id);
                id
            }
        };
        self.type_by_args.insert(key, id);
        Ok(id)
    }

    // ----- Functions -----

    /// The instance of `f` called with `args` (terms in `caller`'s context).
    /// Also returns how each argument is passed to it.
    fn func_instance(&mut self, f: &FnDecl, caller: &Cx, args: &[&TermRef], span: Span) -> LResult<(FuncId, Vec<ArgPos>)> {
        let replaced = self.replaced.clone();
        let f = match replaced.get(&f.name) {
            same if *same == f.name => f,
            other => match self.env.decl(other) {
                Some(Decl::Fn(g)) => g,
                _ => return Err(internal(span, format!("`{other}`, which replaces `{}`, is no function", f.name))),
            },
        };
        // The type arguments that depend on variables of the caller, in its scope. What they
        // depend on comes before the parameters: the instance is for all values of it.
        let mut open: Vec<TermRef> = Vec::new();
        let Params { mut entries, key, shown, funcs, before } = loop {
            if let Some(p) = self.func_params(f, caller, args, &mut open, span)? {
                break p;
            }
        };
        let passed = |params: &[Rt]| -> Vec<ArgPos> {
            let pos = f.params.iter().zip(params).zip(&funcs);
            pos.map(|((p, rt), v)| v.as_ref().map_or_else(|| ArgPos::of(p.mult, *rt), |v| ArgPos::Func(v.clone()))).collect()
        };
        if let Some(id) = self.func_by_key.get(&key) {
            let sig = self.sigs.get(id).ok_or_else(|| internal(span, "function without a signature"))?;
            return Ok((*id, passed(&sig.params)));
        }
        let count = self.instances_of.entry(f.name.clone()).or_insert(0);
        *count += 1;
        if *count > MAX_INSTANCES || key.len() > MAX_KEY_LEN {
            return Err(err(
                E_TOO_MANY_INSTANCES,
                span,
                format!("`{}` needs too many instances or too large type arguments; it must not call itself with ever new type or function arguments", f.name),
            )
            .note(format!("limit: {MAX_INSTANCES} instances per function, type arguments of at most {MAX_KEY_LEN} characters")));
        }
        // Parameter types, in the instantiated context.
        let mut params = Vec::new();
        let mut locals = Vec::new();
        for (i, p) in f.params.iter().enumerate() {
            let mut rt = None;
            let l = before + i;
            if let Some(v) = &funcs[i] {
                entries[l].slot = self.func_param(v, &mut locals);
            } else if p.mult != Mult::Ghost {
                let what = format!("parameter `{}` of `{}`", p.name, f.name);
                rt = self.rt_of(&entries[..l], &p.ty, param_span(f, p), &what)?;
            }
            if let Some(ty) = rt {
                entries[l].slot = Slot::Local(LocalId(u32::try_from(locals.len()).unwrap_or(u32::MAX)));
                locals.push(ty);
            }
            params.push(rt);
        }
        let ret = self.rt_of(&entries, &f.ret, f.ret.span().to(f.span), &format!("the result of `{}`", f.name))?;
        let name = if shown.is_empty() { f.name.to_string() } else { format!("{}({})", f.name, shown.join(", ")) };
        let id = self.fns.reserve();
        let pos = passed(&params);
        self.sigs
            .insert(id, Rc::new(Sig { body: f.body.clone(), lends: f.lends.is_some(), span: f.span, entries, params, locals, ret, name }));
        self.sources.made.insert(id, nest::Made::For(f.name.clone(), funcs.iter().flatten().map(|v| v.template).collect()));
        self.func_by_key.insert(key, id);
        self.queue.push_back(id);
        Ok((id, pos))
    }

    /// The parameters of the instance of `f` called with `args`, or `None` when one more
    /// argument was added to `open`.
    fn func_params(&mut self, f: &FnDecl, caller: &Cx, args: &[&TermRef], open: &mut Vec<TermRef>, span: Span) -> LResult<Option<Params>> {
        let context = Context::of_all(&caller.entries, open);
        let (mut entries, id) = context.scope(&caller.entries);
        let scope_names = names(&entries);
        let before = entries.len();
        let mut key = f.name.to_string();
        key.push_str(&id);
        let mut shown = Vec::new();
        // The functions passed for parameters of function type.
        let mut funcs: Vec<Option<Rc<FuncVal>>> = Vec::new();
        for (i, p) in f.params.iter().enumerate() {
            let nf = self.normalize_in(&entries, &p.ty, param_span(f, p))?;
            let layout = LayoutParam::of(&nf.term);
            let mut entry = Entry::new(&p.name, &p.ty, Def::Abstract, Slot::Erased).bound(p.mult);
            let mut func = None;
            let arg = || args.get(i).copied().ok_or_else(|| internal(span, "missing argument"));
            if p.mult == Mult::Ghost && layout != LayoutParam::Value {
                let needs = Context::of(&caller.entries, arg()?);
                let known = needs.levels.iter().all(|l| caller.entries[*l].def.term().is_some());
                if known || layout == LayoutParam::Type {
                    let a = self.normalize_in(&caller.entries, arg()?, span)?;
                    let what = format!("the type argument `{}` of `{}`", p.name, f.name);
                    self.known_type(&a, caller.span_or(arg()?.span()), &what)?;
                    // In the caller's scope, then in that of the instance.
                    let n = caller.entries.len() as u32;
                    let len = a.scope.len();
                    let whole = map_free(&a.term, 0, &mut |r, k| {
                        let l = len.checked_sub(1 + r as usize).and_then(|x| needs.levels.get(x)).copied().unwrap_or(0) as u32;
                        var(n.saturating_sub(1 + l) + k)
                    });
                    let mut covered = true;
                    free_vars(&whole, 0, &mut |r| covered &= context.rank.contains_key(&((n - 1 - r) as usize)));
                    if !covered {
                        open.push(whole);
                        return Ok(None);
                    }
                    let a = context.rename(&whole, caller.entries.len());
                    key.push('|');
                    key.push_str(&self::term::key(&a));
                    shown.push(pretty(&a, &scope_names));
                    entry.def = Def::Argument(shift(&a, i as u32));
                }
            } else if p.mult != Mult::Ghost && matches!(&*nf.term, Term::Type { .. } | Term::Own { .. }) {
                // Before what depends on it, such as the functions for `where T: Rank`.
                let refused = self.classify(&nf, param_span(f, p), &format!("parameter `{}` of `{}`", p.name, f.name));
                refused.map_err(|d| {
                    d.note(format!("hint: write `ghost {}: {}`: each call is compiled for the type that it gives", p.name, nf.show()))
                })?;
            } else if p.mult != Mult::Ghost && matches!(&*nf.term, Term::Pi { .. }) {
                let what = format!("parameter `{}` of `{}`", p.name, f.name);
                if let Some(ty) = self.func_ty(&nf, param_span(f, p), &what)? {
                    let v = self.func_value(caller, arg()?, &ty)?;
                    key.push_str(&Self::func_key(&v));
                    func = Some(v);
                }
            }
            entries.push(entry);
            funcs.push(func);
        }
        Ok(Some(Params { entries, key, shown, funcs, before }))
    }

    fn lower_func(&mut self, id: FuncId) -> LResult<()> {
        let sig = self.sigs.get(&id).cloned().ok_or_else(|| internal(Span::NONE, "function without a signature"))?;
        let mut cx = Cx::new(sig.entries.clone(), sig.locals.clone(), sig.span, sig.name.clone());
        self.lowering = Some(id);
        let body = self.lower_as(&mut cx, &sig.body, sig.ret, sig.lends)?;
        let body = match quick::find(&sig.name) {
            Some(q) => self.quicker(&mut cx, q, body, &sig)?,
            None => body,
        };
        let nparams = u32::try_from(sig.locals.len()).unwrap_or(u32::MAX);
        self.fns.define(id, Func { name: sig.name.clone(), params: nparams, locals: cx.locals, ret: ir(sig.ret), body });
        Ok(())
    }

    // ----- Expressions -----

    /// Lowers `t`, whose type has the runtime representation `want`. A term of an erased
    /// type (`want` is `None`) becomes `Unit`, or, when it may have an effect, an expression
    /// of type `Unit` that performs it.
    fn lower(&mut self, cx: &mut Cx, t: &TermRef, want: Rt) -> LResult<Expr> {
        self.lower_as(cx, t, want, false)
    }

    /// `lower`; when the value is only `lent` (it is a view, docs/LANGUAGE.md 7.5), the string literals
    /// that it may be are static data: nobody frees it.
    fn lower_as(&mut self, cx: &mut Cx, t: &TermRef, want: Rt, lent: bool) -> LResult<Expr> {
        if want.is_none() && !self.has_effect(cx, t, lent) {
            return Ok(Expr::Unit);
        }
        let span = cx.span_or(t.span());
        match &**t {
            Term::Var { idx, .. } => {
                let l = cx.entries.len().checked_sub(1 + *idx as usize).ok_or_else(|| internal(span, "unbound variable"))?;
                match &cx.entries[l].slot {
                    Slot::Local(id) => Ok(Expr::Local(*id)),
                    Slot::Func(_) => {
                        Err(err(E_FUNCTION_VALUE, span, "at run time a function can only be passed as an argument and called")
                            .note(format!("term: {}", pretty(t, &cx.names()))))
                    }
                    Slot::Erased => Err(internal(span, format!("erased variable `{}` used at run time", cx.entries[l].name))),
                }
            }
            Term::Int { value, .. } => Ok(Expr::Int(*value)),
            Term::Str { bytes, .. } if lent || self.constant => Ok(self.fns.static_str(bytes)),
            Term::Str { bytes, .. } => Ok(self.lower_str(cx, bytes)),
            Term::Float { bits, .. } => Ok(Expr::F64(vow_core::canonical_f64(*bits))),
            Term::Let { .. } => self.lower_let(cx, t, want, lent),
            Term::Match { .. } => self.lower_match(cx, t, want, lent),
            Term::Global { name, .. } if self.constant && name.starts_with(constant::LIST) => {
                self.listed(name, want).ok_or_else(|| internal(span, "a list without a value"))
            }
            Term::Global { .. } | Term::App { .. } => self.lower_spine(cx, t, want, lent),
            Term::Loop { .. } => self.lower_loop(cx, t, want, lent),
            Term::Continue { args, .. } => {
                let lp = cx.cur_loop.clone().ok_or_else(|| internal(span, "`continue` outside a loop"))?;
                if args.len() != lp.vars.len() {
                    return Err(internal(span, "`continue` with the wrong number of arguments"));
                }
                let args: Vec<(&TermRef, ArgPos)> = args.iter().zip(&lp.vars).map(|(a, v)| (a, loop_pos(*v))).collect();
                self.with_args(cx, &args, false, |_, _, mut out| {
                    out.extend(lp.captured.iter().map(|l| Expr::Local(*l)));
                    Ok(Expr::Call { func: lp.func, args: out })
                })
            }
            Term::Break { value, .. } => {
                let lent = cx.cur_loop.as_ref().ok_or_else(|| internal(span, "`break` outside a loop"))?.lent;
                self.lower_as(cx, value, want, lent)
            }
            Term::EqElim { ty, lhs, motive, base, .. } => {
                let refl = mk(Term::Refl { ty: ty.clone(), val: lhs.clone(), span: Span::NONE });
                let base_ty = app(app(motive.clone(), lhs.clone()), refl);
                let base_rt = self.rt_of(&cx.entries, &base_ty, span, "the base of this Eq.elim")?;
                if base_rt != want {
                    return Err(err(
                        E_ELIM_REPR,
                        span,
                        "this Eq.elim changes the runtime representation of its value; transport it in ghost code instead",
                    )
                    .note(format!("base: {}", self.rt_name(base_rt)))
                    .note(format!("result: {}", self.rt_name(want))));
                }
                self.lower(cx, base, want)
            }
            Term::Lam { .. } => {
                Err(err(E_FUNCTION_VALUE, span, "a lambda cannot be used at run time").note(format!("term: {}", pretty(t, &cx.names()))))
            }
            Term::Hole { .. } => Err(internal(span, "a hole reached lowering")),
            Term::Field { .. } => Err(internal(span, "a field access reached lowering")),
            Term::LeftOut { .. } | Term::ByType { .. } => Err(internal(span, "a short form reached lowering")),
            Term::Auto { .. } => Err(internal(span, "`auto` (a proof) used as a runtime value")),
            Term::Type { .. } | Term::Pi { .. } | Term::Eq { .. } | Term::Refl { .. } | Term::Own { .. } => {
                Err(err(E_TYPE_VALUE, span, "a type or proof cannot be a runtime value here")
                    .note(format!("term: {}", pretty(t, &cx.names()))))
            }
        }
    }

    fn rt_name(&self, rt: Rt) -> String {
        match rt {
            None => "erased (a proof)".into(),
            Some(Ty::I64) => "i64 (or a pointer)".into(),
            Some(Ty::Bool) => "Bool".into(),
            Some(Ty::Unit) => "Unit".into(),
            Some(Ty::F64) => "f64".into(),
            Some(Ty::V128) => "a vector of 16 bytes".into(),
            Some(Ty::V256) => "a vector of 32 bytes".into(),
            Some(Ty::Data(t)) => self.types.get(t.0 as usize).map_or_else(|| "?".into(), |d| d.name.clone()),
        }
    }

    /// A string literal: a new string holding `bytes`.
    fn lower_str(&mut self, cx: &mut Cx, bytes: &[u8]) -> Expr {
        if bytes.is_empty() {
            return rt::int(rt::EMPTY_STR);
        }
        let s = cx.fresh(Ty::I64);
        self.fns.str_literal(bytes, s, |e, then| cx.seq(e, then))
    }

    fn lower_let(&mut self, cx: &mut Cx, t: &TermRef, want: Rt, lent: bool) -> LResult<Expr> {
        let Term::Let { body, run, .. } = &**t else { return Err(internal(t.span(), "not a let")) };
        if *run != Run::Here {
            return self.lower_run(cx, t, want, lent);
        }
        let bound = self.lower_binding(cx, t)?;
        let r = self.lower_as(cx, body, want, lent);
        cx.entries.pop();
        let r = r?;
        Ok(match bound {
            Some((local, v)) => Expr::Let { local, val: Box::new(v), body: Box::new(r) },
            None => r,
        })
    }

    /// Lowers the value of the `let` `t` and adds its variable to the context. The result is
    /// the local that holds the value, if the variable exists at run time or the value has an
    /// effect.
    fn lower_binding(&mut self, cx: &mut Cx, t: &TermRef) -> LResult<Option<(LocalId, Expr)>> {
        let Term::Let { mult, name, ty, val, span, .. } = &**t else { return Err(internal(t.span(), "not a let")) };
        let span = cx.span_or(*span);
        let ty = ty.clone().ok_or_else(|| internal(span, "let without an elaborated type"))?;
        let opaque = self.mentions_proc(val) || self.mentions_proc_value(cx, val);
        let def = if opaque { Def::Abstract } else { Def::Defined(val.clone()) };
        if *mult == Mult::Ghost {
            cx.entries.push(Entry::new(name, &ty, def, Slot::Erased));
            return Ok(None);
        }
        let vspan = cx.span_or(val.span());
        let nf = self.normalize_in(&cx.entries, &ty, vspan)?;
        if let Some(fty) = self.func_ty(&nf, vspan, &format!("`{name}`"))? {
            // A name for a function: no code.
            let v = self.func_value(cx, val, &fty)?;
            let def = if fty.effects { Def::Abstract } else { def };
            cx.entries.push(Entry::new(name, &ty, def, Slot::Func(v)));
            return Ok(None);
        }
        let rt = self.classify(&nf, vspan, &format!("`{name}`"))?;
        let lent = *mult == Mult::Ref;
        if rt.is_none() && !self.has_effect(cx, val, lent) {
            cx.entries.push(Entry::new(name, &ty, def, Slot::Erased).bound(*mult));
            return Ok(None);
        }
        if let Some((sum, tested)) = self.lower_tested(cx, val)? {
            let local = tested.sum();
            cx.entries.push(Entry { tested: Some(Rc::new(tested)), ..Entry::new(name, &ty, def, Slot::Erased) });
            return Ok(Some((local, sum)));
        }
        let v = self.lower_as(cx, val, rt, lent)?;
        let local = cx.fresh(ir(rt));
        let slot = if rt.is_some() { Slot::Local(local) } else { Slot::Erased };
        cx.entries.push(Entry::new(name, &ty, def, slot).bound(*mult));
        Ok(Some((local, v)))
    }

    fn lower_spine(&mut self, cx: &mut Cx, t: &TermRef, want: Rt, lent: bool) -> LResult<Expr> {
        let span = cx.span_or(t.span());
        let (head, args) = spine(t);
        let name = match &**head {
            Term::Global { name, .. } => name.clone(),
            Term::Var { idx, .. } => {
                let l = cx.entries.len().checked_sub(1 + *idx as usize).ok_or_else(|| internal(span, "unbound variable"))?;
                let Slot::Func(f) = cx.entries[l].slot.clone() else {
                    return Err(internal(span, format!("the function `{}` is not known", cx.entries[l].name)));
                };
                return self.call_value(cx, &f, t, &args, want, span);
            }
            _ => {
                return Err(err(E_FUNCTION_VALUE, span, "only a function with a name can be called at run time")
                    .note(format!("term: {}", pretty(t, &cx.names()))))
            }
        };
        if let Some((sum, tested)) = self.lower_tested(cx, t)? {
            return Ok(Expr::Let { local: tested.sum(), val: Box::new(sum), body: Box::new(Expr::Unit) });
        }
        let partial = |arity: usize| {
            err(
                E_PARTIAL_APP,
                span,
                format!("`{name}` takes {arity} arguments but is given {} here; calls at run time must be exactly saturated", args.len()),
            )
            .note(format!("term: {}", pretty(t, &cx.names())))
        };
        match &*name {
            BOOL_TRUE | BOOL_FALSE | UNIT_UNIT if !args.is_empty() => return Err(partial(0)),
            BOOL_TRUE => return Ok(Expr::Bool(true)),
            BOOL_FALSE => return Ok(Expr::Bool(false)),
            UNIT_UNIT => return Ok(Expr::Unit),
            _ => {}
        }
        if let Some((op, arity)) = prim(&name) {
            if args.len() != arity {
                return Err(partial(arity));
            }
            if let Some(sum) = self.tested_sum(cx, &name, &args) {
                return Ok(Expr::Local(sum));
            }
            let mults = prim_mults(op, arity);
            let args: Vec<_> = args.iter().zip(mults).map(|(a, m)| (*a, ArgPos::of(m, Some(prim_param(op))))).collect();
            return self.with_args(cx, &args, false, |_, _, args| Ok(Expr::Prim { op, args }));
        }
        if let Some(form) = overflow::overflowing(&name) {
            if args.len() != 2 {
                return Err(partial(2));
            }
            return self.lower_overflowing(cx, form, &args, span);
        }
        if self.env.is_derived(&name) {
            // `f.unfold`: a proof, erased.
            return Ok(Expr::Unit);
        }
        match self.env.decl(&name) {
            Some(Decl::Fn(f)) => {
                let f = f.clone();
                if args.len() != f.params.len() {
                    return Err(partial(f.params.len()));
                }
                if f.constant {
                    if let Some(known) = self.lower_constant(cx, &f, want)? {
                        return Ok(known);
                    }
                }
                let (id, pos) = self.func_instance(&f, cx, &args, span)?;
                let args: Vec<_> = args.iter().copied().zip(pos).collect();
                let call = self.with_args(cx, &args, false, |_, _, args| Ok(Expr::Call { func: id, args }))?;
                Ok(self.at_call(cx, &f, span, call))
            }
            Some(Decl::Extern(e)) => {
                let e = e.clone();
                if args.len() != e.params.len() {
                    return Err(partial(e.params.len()));
                }
                match &e.link {
                    Link::Builtin if name.starts_with("vec.") => self.lower_vec(cx, &e, &args, want, span),
                    Link::Builtin if name.starts_with("chan.") => self.lower_chan(cx, &e, &args, want, span),
                    Link::Builtin if name.starts_with("arc.") => self.lower_arc(cx, &e, &args, want, span),
                    Link::Builtin if name.starts_with("fun.") => self.lower_stored(cx, &e, &args, want, span),
                    Link::Builtin if name.starts_with("task.") && sys::find(&name).is_none() => self.lower_task(cx, &e, &args, want, span),
                    Link::Builtin if narrow::operation(&name).is_some() => self.lower_narrow(cx, &e, &args, span),
                    Link::Builtin if simd::is_operation(&name) => self.lower_simd(cx, &e, &args, span),
                    Link::Builtin => match sys::find(&e.name) {
                        Some(b) => self.lower_sys(cx, &e, b, &args, want, span),
                        None => self.lower_builtin(cx, &e, &args, span),
                    },
                    Link::Import { .. } => self.lower_import(cx, &e, &args, want, span),
                    Link::C(f) => self.lower_foreign(cx, &e, f, &args, want, span),
                }
            }
            Some(Decl::Data(d)) if *d.name != *name => {
                let np = d.params.len();
                let bare = name.rsplit('.').next().unwrap_or(&name);
                let Some(ci) = d.ctors.iter().position(|c| &*c.name == bare) else {
                    return Err(internal(span, format!("unknown constructor `{name}`")));
                };
                let mults: Vec<Mult> = d.ctors[ci].fields.iter().map(|f| f.mult).collect();
                let nfields = mults.len();
                if args.len() != np + nfields {
                    return Err(partial(np + nfields));
                }
                let Some(Ty::Data(tid)) = want else {
                    return Err(internal(span, format!("constructor `{name}` where {want:?} is expected")));
                };
                let d = d.clone();
                let inst = self.insts[tid.0 as usize].clone();
                if inst.data != d.name || inst.ctor_names.get(ci).map(|c| &**c) != Some(bare) {
                    return Err(internal(span, format!("constructor `{name}` built at type {}", self.types[tid.0 as usize].name)));
                }
                self.check_built(tid, ci, span)?;
                let type_args: Vec<TermRef> = args[..np].iter().map(|a| (*a).clone()).collect();
                let mut fields = Vec::new();
                for (j, a) in args[np..].iter().enumerate() {
                    let pos = if inst.boxed[ci][j] {
                        if lent {
                            return Err(internal(span, format!("a view needs a block for a field of `{name}`")));
                        }
                        ArgPos::Boxed(self.in_block(cx, &d, (ci, j), &type_args, tid, span)?)
                    } else {
                        ArgPos::of(if lent && mults[j] == Mult::Linear { Mult::Ref } else { mults[j] }, inst.fields[ci][j])
                    };
                    fields.push((*a, pos));
                }
                let ctor = u32::try_from(ci).unwrap_or(u32::MAX);
                self.with_args(cx, &fields, false, |_, _, args| Ok(Expr::Ctor { ty: tid, ctor, args }))
            }
            Some(Decl::Axiom(_)) => {
                Err(err(E_AXIOM_AT_RUNTIME, span, format!("axiom `{name}` has no implementation and cannot be used at run time"))
                    .note(format!("term: {}", pretty(t, &cx.names()))))
            }
            Some(Decl::Data(_)) | Some(Decl::TypeConst(_)) => {
                Err(err(E_TYPE_VALUE, span, format!("the type `{name}` cannot be a runtime value")))
            }
            // The environment holds each member of a group as a function of its own.
            Some(Decl::Rec(_)) => Err(internal(span, format!("`{name}` is a group"))),
            None => Err(internal(span, format!("`{name}` has no checked declaration"))),
        }
    }

    /// Lowers an argument list, left to right, and builds the result from the values that
    /// are passed on. Every argument list goes through here (see the rule on effects in the
    /// module comment). The values are bound to locals, in order, when `reuse` (`build` may
    /// use a value more than once, or out of order) or when an erased argument has an
    /// effect, which then happens between those of its neighbours.
    fn with_args(
        &mut self,
        cx: &mut Cx,
        args: &[(&TermRef, ArgPos)],
        reuse: bool,
        build: impl FnOnce(&mut Lowerer, &mut Cx, Vec<Expr>) -> LResult<Expr>,
    ) -> LResult<Expr> {
        let mut bind = (std::mem::take(&mut cx.bind_args) || reuse) && !self.constant;
        // Each value with its type and whether it is passed on.
        let mut vals = Vec::new();
        for (a, pos) in args {
            match pos {
                ArgPos::Ghost => {}
                ArgPos::Erased => {
                    let v = self.lower(cx, a, None)?;
                    if v != Expr::Unit {
                        bind = true;
                        vals.push((v, Ty::Unit, false));
                    }
                }
                ArgPos::Passed(rt) => vals.push((self.lower(cx, a, *rt)?, ir(*rt), true)),
                ArgPos::Borrowed(rt) => vals.push((self.lower_as(cx, a, *rt, true)?, ir(*rt), true)),
                ArgPos::Boxed(tid) => {
                    let v = self.lower(cx, a, Some(Ty::Data(*tid)))?;
                    if self.constant {
                        let b = self.static_box(*tid, v, cx.span_or(a.span()))?;
                        vals.push((b, Ty::I64, true));
                        continue;
                    }
                    let b = self.fns.box_fn(&self.types, *tid);
                    vals.push((rt::call(b, vec![v]), Ty::I64, true));
                }
                ArgPos::Func(f) => {
                    vals.extend(f.captured.iter().map(|l| (Expr::Local(*l), cx.locals[l.0 as usize], true)));
                }
            }
        }
        if !bind {
            return build(self, cx, vals.into_iter().map(|(v, _, _)| v).collect());
        }
        let mut passed = Vec::new();
        let mut lets = Vec::new();
        for (v, ty, is_passed) in vals {
            let l = cx.fresh(ty);
            if is_passed {
                passed.push(Expr::Local(l));
            }
            lets.push((l, v));
        }
        let body = build(self, cx, passed)?;
        Ok(lets.into_iter().rev().fold(body, |acc, (local, v)| Expr::Let { local, val: Box::new(v), body: Box::new(acc) }))
    }

    /// The builtins of `std/builtins.vow` (LANGUAGE.md 9.3).
    fn lower_builtin(&mut self, cx: &mut Cx, e: &ExternDecl, args: &[&TermRef], span: Span) -> LResult<Expr> {
        let name = &*e.name;
        // The arities of `std/builtins.vow`; anything else is not the declaration this
        // implementation was written for.
        let arity = match name {
            ARRAY_NEW => 4,
            ARRAY_GET => 6,
            ARRAY_SET => 7,
            ARRAY_LEN | ARRAY_DROP => 3,
            BYTES_NEW | BYTES_GET => 5,
            BYTES_SET => 8,
            BYTES_LEN | BYTES_DROP | BYTES_TO_STR => 2,
            STR_BYTE | STR_PUSH => 4,
            STR_CONCAT | STR_EQ => 2,
            STR_LEN | STR_CLONE | STR_TO_BYTES | STR_FROM_I64 | STR_DROP | IO_PRINT_STR => 1,
            _ => usize::MAX,
        };
        if args.len() != arity {
            return Err(internal(span, format!("the builtin `{name}` has no implementation for this signature")));
        }
        // The element's representation (`None` for a proof, stored as `Unit`), for the
        // builtins that depend on it, and the bytes it takes.
        let elem_rt = match name {
            ARRAY_NEW | ARRAY_GET | ARRAY_SET => {
                let nf = self.normalize_in(&cx.entries, args[0], span)?;
                self.elem_rt(&nf, span)?
            }
            _ => None,
        };
        let elem = ir(elem_rt);
        let stride = self.types.bytes(elem);
        // The position of the argument that is an element, if any; every other runtime
        // argument is an integer or a pointer.
        let elem_at = match name {
            ARRAY_NEW => 2,
            ARRAY_SET => 4,
            _ => usize::MAX,
        };
        let args: Vec<(&TermRef, ArgPos)> = args
            .iter()
            .zip(&e.params)
            .enumerate()
            .map(|(i, (a, p))| {
                let rt = if i == elem_at { elem_rt } else { Some(Ty::I64) };
                let pos = match p.mult {
                    Mult::Ghost => ArgPos::Ghost,
                    Mult::Ref => ArgPos::Borrowed(rt),
                    Mult::Many | Mult::Linear => ArgPos::Passed(rt),
                };
                (*a, pos)
            })
            .collect();
        let runtime = args.iter().filter(|(_, p)| !matches!(p, ArgPos::Ghost)).count();
        let expected = match name {
            ARRAY_SET | BYTES_SET => 3,
            ARRAY_NEW | ARRAY_GET | BYTES_NEW | BYTES_GET | STR_BYTE | STR_PUSH | STR_CONCAT | STR_EQ => 2,
            _ => 1,
        };
        if runtime != expected {
            return Err(internal(span, format!("the builtin `{name}` has no implementation for this signature")));
        }
        let at = |a: Expr, i: Expr| rt::add(rt::add(a, rt::int(8)), rt::mul(i, rt::int(stride)));
        // Byte `i` of a string or of a byte buffer, whose blocks have one layout.
        let byte_at = |s: Expr, i: Expr| rt::add(rt::add(s, rt::int(rt::STR_BYTES)), i);
        // Those that build their result from memory accesses use a value more than once.
        let reuse = matches!(name, ARRAY_GET | ARRAY_SET | BYTES_GET | BYTES_SET | STR_BYTE | IO_PRINT_STR);
        self.with_args(cx, &args, reuse, |l, cx, v| {
            let f = match name {
                ARRAY_NEW => l.fns.array_new(&l.types, elem, &format!("{elem:?}")),
                ARRAY_GET => return Ok(l.fns.load_val(&l.types, elem, at(v[0].clone(), v[1].clone()))),
                ARRAY_SET => {
                    let st = l.fns.store_val(&l.types, elem, at(v[0].clone(), v[1].clone()), v[2].clone());
                    return Ok(cx.seq(st, v[0].clone()));
                }
                // An array whose elements take no memory may have any length.
                ARRAY_LEN if l.fns.lent_by_c.is_none() => return Ok(rt::prim(PrimOp::Load64, v)),
                ARRAY_LEN => return Ok(l.fns.c_len(v[0].clone(), 8)),
                BYTES_LEN => return Ok(l.fns.c_len(v[0].clone(), rt::STR_BYTES)),
                STR_LEN => return Ok(rt::prim(PrimOp::LoadLen, v)),
                BYTES_GET | STR_BYTE => return Ok(rt::load8(byte_at(v[0].clone(), v[1].clone()))),
                BYTES_SET => {
                    let st = rt::store8(byte_at(v[0].clone(), v[1].clone()), v[2].clone());
                    return Ok(cx.seq(st, v[0].clone()));
                }
                // The owner changes the type it sees the block at; the block is the same.
                BYTES_TO_STR => return Ok(l.fns.c_owned(v[0].clone(), true)),
                STR_TO_BYTES => return v.into_iter().next().ok_or_else(|| internal(span, "no argument")),
                IO_PRINT_STR => {
                    let bytes = rt::add(v[0].clone(), rt::int(rt::STR_BYTES));
                    return Ok(rt::prim(PrimOp::PrintBytes, vec![bytes, rt::load(v[0].clone())]));
                }
                BYTES_NEW => l.fns.bytes_new(),
                ARRAY_DROP => return Ok(rt::call(l.fns.free(), vec![l.fns.c_owned(v[0].clone(), false)])),
                BYTES_DROP => return Ok(rt::call(l.fns.str_drop(), vec![l.fns.c_owned(v[0].clone(), true)])),
                STR_DROP => l.fns.str_drop(),
                STR_PUSH => l.fns.str_push(),
                STR_CONCAT => l.fns.str_concat(),
                STR_EQ => l.fns.str_eq(),
                STR_CLONE => l.fns.str_clone(),
                STR_FROM_I64 => l.fns.str_from_i64(),
                _ => return Err(internal(span, format!("the builtin `{name}` has no implementation in this compiler"))),
            };
            Ok(rt::call(f, v))
        })
    }

    /// A call of an `extern proc`: a host import.
    fn lower_import(&mut self, cx: &mut Cx, e: &ExternDecl, args: &[&TermRef], want: Rt, span: Span) -> LResult<Expr> {
        let (id, params) = self.import_for(e)?;
        // A host function has no ghost or erased parameters.
        let runtime: Vec<(&TermRef, ArgPos)> = args
            .iter()
            .zip(&params)
            .map(|(a, p)| {
                (
                    *a,
                    match p {
                        HostParam::Scalar(t) => ArgPos::Passed(Some(*t)),
                        HostParam::RefStr => ArgPos::Borrowed(Some(Ty::I64)),
                    },
                )
            })
            .collect();
        let ret = self.imports[id.0 as usize].ret;
        if ir(want) != ret {
            return Err(internal(span, "extern result representation mismatch"));
        }
        self.with_args(cx, &runtime, true, |_, _, v| {
            let mut out = Vec::new();
            for (x, p) in v.into_iter().zip(&params) {
                match p {
                    HostParam::Scalar(_) => out.push(x),
                    HostParam::RefStr => {
                        out.push(rt::add(x.clone(), rt::int(rt::STR_BYTES)));
                        out.push(rt::load(x));
                    }
                }
            }
            Ok(Expr::CallImport { import: id, args: out })
        })
    }

    /// A loop becomes a function whose parameters are the runtime loop variables and then
    /// the enclosing runtime variables that its body mentions; `continue` calls it in
    /// tail position and `break` returns.
    fn lower_loop(&mut self, cx: &mut Cx, t: &TermRef, want: Rt, lent: bool) -> LResult<Expr> {
        let Term::Loop { vars, ret, body, span, .. } = &**t else { return Err(internal(t.span(), "not a loop")) };
        let span = cx.span_or(*span);
        let ret_rt = self.rt_of(&cx.entries, ret, span, "the result of this loop")?;
        if ret_rt != want {
            return Err(internal(span, "loop result representation mismatch"));
        }
        // The variables' representations, each type in scope of the earlier variables.
        let mut entries = cx.entries.clone();
        let mut var_info = Vec::new();
        for v in vars {
            let vspan = cx.span_or(v.span);
            let runtime = v.mult != Mult::Ghost;
            let rt = if runtime { self.rt_of(&entries, &v.ty, vspan, &format!("loop variable `{}`", v.name))? } else { None };
            var_info.push((v.mult, rt));
            entries.push(Entry::new(&v.name, &v.ty, Def::Abstract, Slot::Erased));
        }
        // The initial values, in the scope outside the loop, left to right.
        let inits: Vec<(&TermRef, ArgPos)> = vars.iter().zip(&var_info).map(|(v, i)| (&v.init, loop_pos(*i))).collect();
        self.with_args(cx, &inits, false, |l, cx, inits| l.loop_function(cx, vars, (body, lent), var_info, ret_rt, span, inits))
    }

    /// The function of a loop whose variables have the representations `var_info`, and the
    /// call that starts it with the values `inits`.
    #[allow(clippy::too_many_arguments)]
    fn loop_function(
        &mut self,
        cx: &mut Cx,
        vars: &[vow_core::LoopVar],
        (body, lent): (&TermRef, bool),
        var_info: Vec<(Mult, Rt)>,
        ret_rt: Rt,
        span: Span,
        mut inits: Vec<Expr>,
    ) -> LResult<Expr> {
        // The enclosing runtime variables the body mentions, outermost first.
        let n = u32::try_from(vars.len()).unwrap_or(u32::MAX);
        let mut levels = BTreeSet::new();
        free_vars(body, n, &mut |i| {
            if let Some(l) = cx.entries.len().checked_sub(1 + i as usize) {
                if !matches!(cx.entries[l].slot, Slot::Erased) {
                    levels.insert(l);
                }
            }
        });
        let id = self.fns.reserve();
        if let Some(f) = self.lowering {
            self.sources.made.insert(id, nest::Made::Loop(f));
        }
        cx.loops += 1;
        let name = format!("{}.loop{}", cx.name, cx.loops);
        let mut locals: Vec<Ty> = var_info.iter().filter(|(m, _)| *m != Mult::Ghost).map(|(_, rt)| ir(*rt)).collect();
        let mut inner_entries: Vec<Entry> = cx.entries.iter().map(|e| Entry { slot: Slot::Erased, tested: None, ..e.clone() }).collect();
        let mut captured_outer = Vec::new();
        let mut captured_inner = Vec::new();
        for l in &levels {
            let first = locals.len();
            for outer in cx.entries[*l].slot.locals() {
                locals.push(cx.locals[outer.0 as usize]);
                captured_outer.push(outer);
            }
            let inner: Vec<LocalId> = (first..locals.len()).map(|i| LocalId(u32::try_from(i).unwrap_or(u32::MAX))).collect();
            inner_entries[*l].slot = cx.entries[*l].slot.at(inner.clone());
            captured_inner.extend(inner);
        }
        let mut next = 0u32;
        for (v, (mult, rt)) in vars.iter().zip(&var_info) {
            let slot = if *mult != Mult::Ghost {
                next += 1;
                if rt.is_some() {
                    Slot::Local(LocalId(next - 1))
                } else {
                    Slot::Erased
                }
            } else {
                Slot::Erased
            };
            inner_entries.push(Entry::new(&v.name, &v.ty, Def::Abstract, slot).bound(v.mult));
        }
        let nparams = u32::try_from(locals.len()).unwrap_or(u32::MAX);
        let mut inner = Cx::new(inner_entries, locals, span, name.clone());
        inner.cur_loop = Some(Rc::new(LoopCx { func: id, vars: var_info, captured: captured_inner, lent }));
        let lowered = self.lower(&mut inner, body, ret_rt)?;
        self.fns.define(id, Func { name, params: nparams, locals: inner.locals, ret: ir(ret_rt), body: lowered });
        inits.extend(captured_outer.into_iter().map(Expr::Local));
        Ok(Expr::Call { func: id, args: inits })
    }

    fn lower_match(&mut self, cx: &mut Cx, t: &TermRef, want: Rt, lent: bool) -> LResult<Expr> {
        let Term::Match { scrut, scrut_ty, eq_name, arms, borrow, span, .. } = &**t else {
            return Err(internal(t.span(), "not a match"));
        };
        let span = cx.span_or(*span);
        let st = scrut_ty.clone().ok_or_else(|| internal(span, "match without an elaborated scrutinee type"))?;
        let srt = self.rt_of(&cx.entries, &st, cx.span_or(scrut.span()), "the scrutinee")?;
        let result = ir(want);
        let (head, st_args) = spine(&st);
        let data_name = match &**head {
            Term::Global { name, .. } => name.clone(),
            _ => return Err(internal(span, "scrutinee type is not a data type")),
        };
        let st_args: Vec<TermRef> = st_args.into_iter().cloned().collect();
        let s = self.lower_as(cx, scrut, srt, *borrow)?;
        let find = |c: &str| arms.iter().find(|a| &*a.ctor == c).ok_or_else(|| internal(span, format!("no arm for `{c}`")));
        match srt {
            Some(Ty::Bool) => {
                let mut branches = Vec::new();
                for c in ["true", "false"] {
                    let arm = find(c)?;
                    let n = self.push_eq(cx, eq_name, &st, scrut, global(if c == "true" { BOOL_TRUE } else { BOOL_FALSE }));
                    let r = self.lower_as(cx, &arm.body, want, lent);
                    cx.entries.truncate(cx.entries.len() - n);
                    branches.push(r?);
                }
                let els = branches.pop().unwrap_or(Expr::Unit);
                let then = branches.pop().unwrap_or(Expr::Unit);
                Ok(Expr::If { cond: Box::new(s), then: Box::new(then), els: Box::new(els), result })
            }
            Some(Ty::Unit) => {
                let arm = find("unit")?;
                let local = cx.fresh(Ty::Unit);
                let n = self.push_eq(cx, eq_name, &st, scrut, global(UNIT_UNIT));
                let r = self.lower_as(cx, &arm.body, want, lent);
                cx.entries.truncate(cx.entries.len() - n);
                Ok(Expr::Let { local, val: Box::new(s), body: Box::new(r?) })
            }
            Some(Ty::Data(tid)) => {
                let Some(Decl::Data(d)) = self.env.decl(&data_name) else {
                    return Err(internal(span, "scrutinee type has no declaration"));
                };
                let d = d.clone();
                let inst = self.insts[tid.0 as usize].clone();
                let mut out = Vec::new();
                for (ci, c) in d.ctors.iter().enumerate() {
                    let arm = find(&c.name)?;
                    if !self.can_build(&d.name, &c.name) {
                        out.push(MatchArm { binders: Vec::new(), body: rt::call(self.fns.never(result), Vec::new()) });
                        continue;
                    }
                    let base = cx.entries.len();
                    let mut binders = Vec::new();
                    // Boxed fields: (pointer local, value local, its type).
                    let mut unbox = Vec::new();
                    for (j, (f, x)) in c.fields.iter().zip(&arm.binders).enumerate() {
                        let fty = subst_params(&f.ty, &st_args, j as u32);
                        let mult = arm.mults.get(j).copied().unwrap_or(f.mult);
                        let slot = match inst.fields[ci][j] {
                            Some(ty) => {
                                let id = cx.fresh(ty);
                                binders.push(id);
                                if inst.boxed[ci][j] {
                                    // Its type is in scope of what is around the match.
                                    let fields = cx.entries.split_off(base);
                                    let held = self.in_block(cx, &d, (ci, j), &st_args, tid, span);
                                    cx.entries.extend(fields);
                                    let held = held?;
                                    let v = cx.fresh(Ty::Data(held));
                                    unbox.push((id, v, held));
                                    Slot::Local(v)
                                } else {
                                    Slot::Local(id)
                                }
                            }
                            None => Slot::Erased,
                        };
                        cx.entries.push(Entry::new(x, &fty, Def::Abstract, slot).bound(mult));
                    }
                    let nf = c.fields.len() as u32;
                    let shifted: Vec<TermRef> = st_args.iter().map(|a| shift(a, nf)).collect();
                    let ctor = (0..nf)
                        .fold(shifted.into_iter().fold(global(&format!("{}.{}", d.name, c.name)), app), |acc, j| app(acc, var(nf - 1 - j)));
                    self.push_eq(cx, eq_name, &shift(&st, nf), &shift(scrut, nf), ctor);
                    let r = self.lower_as(cx, &arm.body, want, lent);
                    cx.entries.truncate(base);
                    let mut body = r?;
                    // The block belongs to the value that is matched on, so a match that takes
                    // the value frees the block, and one that borrows it only reads. The binder
                    // does not tell: what is in the block may be copied (`x: Phantom(D)`), and
                    // then its binder is `Many` in both.
                    for (ptr, v, held) in unbox.into_iter().rev() {
                        let f = if *borrow { self.fns.peek_fn(&self.types, held) } else { self.fns.unbox_fn(&self.types, held) };
                        body = Expr::Let { local: v, val: Box::new(rt::call(f, vec![Expr::Local(ptr)])), body: Box::new(body) };
                    }
                    out.push(MatchArm { binders, body });
                }
                Ok(Expr::Match { scrut: Box::new(s), ty: tid, arms: out, result })
            }
            _ => Err(internal(span, "match on a value that is not of a data type")),
        }
    }

    /// Pushes the ghost equation binder of `match ... with h`, if any. Returns how many
    /// entries were pushed.
    fn push_eq(&self, cx: &mut Cx, eq: &Option<Name>, st: &TermRef, scrut: &TermRef, ctor: TermRef) -> usize {
        match eq {
            Some(h) => {
                let ty = mk(Term::Eq { ty: st.clone(), lhs: scrut.clone(), rhs: ctor, span: Span::NONE });
                cx.entries.push(Entry::new(h, &ty, Def::Abstract, Slot::Erased));
                1
            }
            None => 0,
        }
    }
}

/// The position of a loop variable's values. The loop's function takes one parameter per variable that is not
/// ghost, also for one whose type is erased.
fn loop_pos((mult, rt): (Mult, Rt)) -> ArgPos {
    match mult {
        Mult::Ghost => ArgPos::Ghost,
        Mult::Ref => ArgPos::Borrowed(rt),
        Mult::Many | Mult::Linear => ArgPos::Passed(rt),
    }
}

fn walk_globals(t: &Term, f: &mut dyn FnMut(&str)) {
    walk_globals_but(t, &|_| false, f);
}

/// Calls `f` for every global in `t` that is not in the arguments of one for which `skip` holds.
fn walk_globals_but(t: &Term, skip: &dyn Fn(&str) -> bool, f: &mut dyn FnMut(&str)) {
    let walk_globals = |t: &Term, f: &mut dyn FnMut(&str)| walk_globals_but(t, skip, f);
    match t {
        Term::Global { name, .. } => f(name),
        Term::Var { .. }
        | Term::Type { .. }
        | Term::Int { .. }
        | Term::Hole { .. }
        | Term::LeftOut { .. }
        | Term::Own { .. }
        | Term::Str { .. }
        | Term::Auto { .. }
        | Term::Float { .. } => {}
        Term::Pi { dom, cod: body, .. } | Term::Lam { dom, body, .. } => {
            walk_globals(dom, f);
            walk_globals(body, f);
        }
        Term::Loop { vars, ret, body, .. } => {
            f(LOOP_MARK);
            for v in vars {
                walk_globals(&v.ty, f);
                walk_globals(&v.init, f);
            }
            walk_globals(ret, f);
            walk_globals(body, f);
        }
        Term::Continue { args, .. } => {
            f(LOOP_MARK);
            for a in args {
                walk_globals(a, f);
            }
        }
        Term::Break { value, .. } => {
            f(LOOP_MARK);
            walk_globals(value, f)
        }
        Term::Field { scrut, .. } => walk_globals(scrut, f),
        Term::ByType { args, .. } => args.iter().for_each(|a| walk_globals(a, f)),
        Term::App { fun, arg, .. } => {
            walk_globals(fun, f);
            let mut head = fun;
            while let Term::App { fun, .. } = &**head {
                head = fun;
            }
            if !matches!(&**head, Term::Global { name, .. } if skip(name)) {
                walk_globals(arg, f);
            }
        }
        Term::Let { ty, val, body, .. } => {
            if let Some(ty) = ty {
                walk_globals(ty, f);
            }
            walk_globals(val, f);
            walk_globals(body, f);
        }
        Term::Eq { ty, lhs, rhs, .. } => {
            for p in [ty, lhs, rhs] {
                walk_globals(p, f);
            }
        }
        Term::Refl { ty, val, .. } => {
            walk_globals(ty, f);
            walk_globals(val, f);
        }
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            for p in [ty, lhs, rhs, motive, proof, base] {
                walk_globals(p, f);
            }
        }
        Term::Match { scrut, scrut_ty, motive, arms, .. } => {
            walk_globals(scrut, f);
            if let Some(st) = scrut_ty {
                walk_globals(st, f);
            }
            if let Some(m) = motive {
                walk_globals(&m.body, f);
            }
            for a in arms {
                walk_globals(&a.body, f);
            }
        }
    }
}

/// Lowering recurses once per nested term; the kernel allows terms thousands deep. Runs
/// `f` with a big stack: directly on a big-stack thread (`vow_core::stack`, shared with
/// the kernel so its calls made from here do not spawn again), otherwise on a new one
/// while the caller waits.
fn on_big_stack<R>(f: impl FnOnce() -> R) -> R {
    // SAFETY: the closures passed here read an `Env` and build IR (`Rc` data only); they
    // touch no thread-local state and hold no locks.
    unsafe { vow_core::stack::on_big_stack(f) }
}
