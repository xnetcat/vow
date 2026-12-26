//! What a program reaches of the system it runs on (`vow effects`), and the limits that a `vow.pkg`
//! sets for it (LANGUAGE.md 4.4).
//!
//! Only a proc can reach the system, and only through a `builtin proc` of the library, an
//! `extern proc`, a `par let` or a `spawn`. So a proc reaches what the procs reach that it
//! mentions anywhere: called, given to another one, or in a branch that is never taken. A proc that
//! comes in as an argument counts where it is mentioned, not where it is called, because only
//! there it is known which one it is. The answer can therefore say too much, never too little.
//!
//! What is done with an open file or connection counts where it was opened: nothing else makes a
//! handle, and the system refuses to write to a file that was opened for reading.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::rc::Rc;

use vow_core::builtins::IO_PRINT_I64;
use vow_core::{Arm, Decl, Diag, FnDecl, FnKind, Link, Name, Run, Span, Term};
use vow_kernel::Env;
use vow_syntax::Derived;

use crate::pkg::manifest::MANIFEST;
use crate::{codes, load, Checked, FIRST_USER_FILE};

/// A way to reach the system.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Kind {
    ReadFiles,
    WriteFiles,
    Network,
    Environment,
    Arguments,
    Clock,
    Random,
    Threads,
    Input,
    Output,
    Wait,
    Host,
    Programs,
    Window,
}

/// What a window can do for a program, which asks for it with values such as `ui.fetch` and calls no proc.
const WINDOW: &str = "has a window (`--window`), which connects to any address for `ui.fetch`, reads and writes files, \
    uses the clipboard and starts other programs, such as the browser for a link";

impl Kind {
    /// Every kind with its word in `vow.pkg` and what it means.
    pub const ALL: [(Kind, &str, &str); 14] = [
        (Kind::ReadFiles, "read-files", "reads files or directories, or what the system says about them"),
        (Kind::WriteFiles, "write-files", "makes, changes or removes files or directories"),
        (Kind::Network, "network", "opens or accepts connections"),
        (Kind::Environment, "environment", "reads environment variables"),
        (Kind::Arguments, "arguments", "reads the arguments of the program"),
        (Kind::Clock, "clock", "reads a clock"),
        (Kind::Random, "random", "asks the system for random numbers"),
        (Kind::Threads, "threads", "starts threads: `par let`, `spawn`"),
        (Kind::Input, "input", "opens the standard input"),
        (Kind::Output, "output", "prints, or opens the standard output or error"),
        (Kind::Wait, "wait", "sleeps"),
        (Kind::Host, "host", "calls an `extern proc`, which can do anything"),
        (Kind::Programs, "programs", "starts, signals or ends programs, this one too; those that it starts can do anything"),
        (Kind::Window, "window", WINDOW),
    ];

    pub fn word(self) -> &'static str {
        Kind::ALL[self as usize].1
    }
}

/// A set of kinds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Kinds(u16);

impl Kinds {
    pub const NONE: Kinds = Kinds(0);

    pub fn of(kinds: &[Kind]) -> Kinds {
        Kinds(kinds.iter().fold(0, |s, k| s | 1 << *k as u16))
    }

    pub fn every() -> Kinds {
        Kinds::of(&Kind::ALL.map(|(k, ..)| k))
    }

    pub fn has(self, k: Kind) -> bool {
        self.0 & 1 << k as u16 != 0
    }

    pub fn with(self, other: Kinds) -> Kinds {
        Kinds(self.0 | other.0)
    }

    pub fn without(self, other: Kinds) -> Kinds {
        Kinds(self.0 & !other.0)
    }

    pub fn iter(self) -> impl Iterator<Item = Kind> {
        Kind::ALL.into_iter().map(|(k, ..)| k).filter(move |k| self.has(*k))
    }

    /// The kinds that a word in `vow.pkg` stands for.
    pub fn named(word: &str) -> Option<Kinds> {
        if word == "files" {
            return Some(Kinds::of(&[Kind::ReadFiles, Kind::WriteFiles]));
        }
        Kind::ALL.iter().find(|(_, w, _)| *w == word).map(|(k, ..)| Kinds::of(&[*k]))
    }

    /// The words for the set, as `vow.pkg` has them.
    pub fn words(self) -> String {
        match self {
            Kinds::NONE => "none".into(),
            _ => self.iter().map(Kind::word).collect::<Vec<_>>().join(" "),
        }
    }
}

/// What each `builtin proc` of the library reaches. One that is missing here counts as everything;
/// a test sees to it that none is.
const BUILTIN_PROCS: &[(&str, &[Kind])] = &[
    ("io.print_str", &[Kind::Output]),
    ("io.flush", &[Kind::Output]),
    ("io.standard", &[Kind::Input, Kind::Output]),
    ("io.read_once", &[]),
    ("io.read_text_once", &[]),
    ("io.write_once", &[]),
    ("io.write_text_once", &[]),
    ("io.close", &[]),
    ("fs.open_once", &[Kind::ReadFiles, Kind::WriteFiles]),
    ("fs.stat_once", &[Kind::ReadFiles]),
    ("fs.lstat_once", &[Kind::ReadFiles]),
    ("fs.fstat_once", &[Kind::ReadFiles]),
    ("fs.entries_once", &[Kind::ReadFiles]),
    ("fs.current_once", &[Kind::ReadFiles]),
    ("fs.read_link_once", &[Kind::ReadFiles]),
    ("fs.seek_once", &[]),
    ("fs.sync_once", &[]),
    ("fs.resize_once", &[]),
    ("fs.lock_once", &[]),
    ("fs.find_lock_once", &[]),
    ("fs.set_mode_once", &[Kind::WriteFiles]),
    ("fs.set_owner_once", &[Kind::WriteFiles]),
    ("fs.rename_once", &[Kind::WriteFiles]),
    ("fs.mkdir_once", &[Kind::WriteFiles]),
    ("fs.rmdir_once", &[Kind::WriteFiles]),
    ("fs.unlink_once", &[Kind::WriteFiles]),
    ("net.socket_once", &[Kind::Network]),
    ("net.bind_once", &[Kind::Network]),
    ("net.connect_once", &[Kind::Network]),
    ("net.listen_once", &[Kind::Network]),
    ("net.accept_once", &[Kind::Network]),
    ("net.shutdown_once", &[Kind::Network]),
    ("net.option_once", &[Kind::Network]),
    ("net.near_once", &[Kind::Network]),
    ("net.far_once", &[Kind::Network]),
    ("net.send_to_once", &[Kind::Network]),
    ("net.receive_from_once", &[Kind::Network]),
    ("net.share_once", &[Kind::Network]),
    ("time.clock_once", &[Kind::Clock]),
    ("time.wait_once", &[Kind::Wait]),
    ("random.fill_once", &[Kind::Random]),
    // Channels and stored functions stay in the program; the threads that use a channel count where
    // they are started.
    ("chan.new", &[]),
    ("chan.clone_sender", &[]),
    ("chan.clone_receiver", &[]),
    ("chan.send", &[]),
    ("chan.recv", &[]),
    ("chan.close", &[]),
    ("chan.stop", &[]),
    ("fun.new", &[]),
    ("fun.call", &[]),
    ("fun.drop", &[]),
    ("fun.once", &[]),
    ("fun.run", &[]),
    ("fun.drop_once", &[]),
    // The files that `vow test` gives to a test with parameters.
    ("gen.requests_once", &[Kind::Input]),
    ("gen.replies_once", &[Kind::Output]),
    // A token stays in the program, too. To wait with one is no more than `chan.recv` does, but for the time.
    ("task.make", &[]),
    ("task.sprout", &[]),
    ("task.share", &[]),
    ("task.stop", &[]),
    ("task.drop", &[]),
    ("task.flag", &[]),
    ("task.until", &[]),
    ("task.ticket", &[]),
    ("task.pause_once", &[Kind::Wait]),
    ("task.recv_once", &[]),
    ("task.send_once", &[]),
    ("task.ready_once", &[]),
    ("task.threads", &[Kind::Threads]),
    ("task.mask_once", &[]),
    ("task.signal_once", &[Kind::Wait]),
    ("net.blocking_once", &[Kind::Network]),
    ("process.pipe_once", &[]),
    ("process.share", &[]),
    ("process.start_once", &[Kind::Programs]),
    ("process.wait_once", &[Kind::Wait]),
    ("process.signal_once", &[Kind::Programs]),
    ("process.id_once", &[]),
    ("process.end", &[Kind::Programs]),
    ("pty.open_once", &[]),
    ("term.screen_once", &[]),
    ("term.hold_once", &[]),
    ("term.release_once", &[]),
    ("net.number", &[]),
    ("net.watch_once", &[Kind::Network]),
    ("hard.processor_once", &[]),
    ("hard.cipher_once", &[]),
    ("hard.multiply_once", &[]),
    ("hard.digest_once", &[]),
    ("hard.digest_text_once", &[]),
];

/// Those that no kind is about, since they do nothing to anybody, but whose answer is that of the system or of the machine and can be another
/// one the next time.
pub const ANSWERS: &[&str] = &[
    "fs.lock_once",
    "fs.find_lock_once",
    "process.pipe_once",
    "process.id_once",
    "pty.open_once",
    "term.screen_once",
    "term.hold_once",
    "term.release_once",
    "net.number",
    "hard.processor_once",
];

/// Procs of the library whose call says more than their body: the kinds of `env.args` and `env.var`,
/// which read files of Linux for it, and those that a number in the call decides.
fn library_proc(name: &str, args: &[&Term]) -> Option<Kinds> {
    let number = |i: usize| match args.get(i) {
        Some(Term::Int { value, .. }) => Some(*value),
        _ => None,
    };
    match name {
        "env.args" => Some(Kinds::of(&[Kind::Arguments])),
        "env.var" => Some(Kinds::of(&[Kind::Environment])),
        "io.standard" => Some(Kinds::of(match number(0)? {
            0 => &[Kind::Input],
            1 | 2 => &[Kind::Output],
            _ => return None,
        })),
        "fs.open_with" => {
            // The access mode, and the flags that make, empty or hide a file.
            let flags = number(1)?;
            const CHANGES: i64 = 0o100 | 0o1000 | 0o20000000;
            Some(Kinds::of(match flags & 3 {
                0 if flags & CHANGES == 0 => &[Kind::ReadFiles],
                1 => &[Kind::WriteFiles],
                _ => return None,
            }))
        }
        _ => None,
    }
}

/// Something that a proc mentions.
struct Use {
    name: Name,
    /// What it reaches by itself.
    kinds: Kinds,
    /// Whether what it mentions counts, too.
    enter: bool,
    span: Span,
}

/// One step on the way to the system.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    /// A proc, `par let` or `spawn`.
    pub name: String,
    /// Where the step before mentions it; of the first one, its declaration.
    pub span: Span,
    /// The `derive` of a program that made it.
    pub by: Option<String>,
}

impl Step {
    /// `T.show`, or `T.show (made by lib.derive)`.
    pub fn shown(&self) -> String {
        match &self.by {
            Some(by) => format!("{} (made by {by})", self.name),
            None => self.name.clone(),
        }
    }
}

/// `a -> b -> c`
pub fn shown(way: &[Step]) -> String {
    way.iter().map(Step::shown).collect::<Vec<_>>().join(" -> ")
}

/// What the `derive`s of a program made: the function that made it, and the file that declares this one.
pub type MadeBy = HashMap<Name, (String, u32)>;

/// [`MadeBy`] for what the front end gives.
pub fn made_by<'d>(derived: impl IntoIterator<Item = &'d Derived>) -> MadeBy {
    let of = |d: &'d Derived| d.by.iter().flat_map(|by| d.names().map(|n| (n.clone(), by.clone()))).collect::<Vec<_>>();
    derived.into_iter().flat_map(of).collect()
}

/// A shortest way from a proc to the system, for each kind it reaches.
pub type Ways = BTreeMap<Kind, Vec<Step>>;

/// What the procs of a checked program reach.
pub struct Effects<'a> {
    env: &'a Env,
    loaded: &'a load::Loaded,
    /// The number in `loaded` of a file as the declarations have it.
    number: &'a dyn Fn(u32) -> Option<u32>,
    made: &'a MadeBy,
    uses: RefCell<HashMap<Name, Rc<Vec<Use>>>>,
}

/// The function `name` in `d`, the declaration that `Env::decl` gives for it.
pub fn function<'d>(d: &'d Decl, name: &str) -> Option<&'d FnDecl> {
    d.fns().find(|f| &*f.name == name)
}

/// Something in the text of a function.
pub enum Mention<'t, 'm> {
    /// A global, with the arguments that follow it. Those are mentioned by themselves, too.
    Global(&'t Name, &'m [&'t Term]),
    /// `par let` or `spawn`.
    Threads(&'static str),
    /// A match on a value of this data type, or an access to a field of it: the arms, and whether each binds
    /// an equation (`with`).
    Opened(&'t Name, &'t [Arm], bool),
}

/// Everything in `f` that matters here, in source order. Without recursion: the terms can be deep.
pub fn mentions<'t>(f: &'t FnDecl, found: &mut dyn FnMut(Mention<'t, '_>, Span)) {
    let mut todo: Vec<&'t Term> = vec![&*f.body, &*f.ret];
    todo.extend(f.params.iter().rev().map(|p| &*p.ty));
    let mut args: Vec<&'t Term> = Vec::new();
    while let Some(t) = todo.pop() {
        match t {
            Term::Global { name, span } => found(Mention::Global(name, &[]), *span),
            Term::Var { .. }
            | Term::Type { .. }
            | Term::Int { .. }
            | Term::Hole { .. }
            | Term::Own { .. }
            | Term::Str { .. }
            | Term::Auto { .. }
            | Term::LeftOut { .. }
            | Term::Float { .. } => {}
            Term::App { .. } => {
                args.clear();
                let mut head = t;
                while let Term::App { fun, arg, .. } = head {
                    args.push(arg);
                    head = fun;
                }
                todo.extend(&args);
                args.reverse();
                match head {
                    Term::Global { name, span } => found(Mention::Global(name, &args), *span),
                    other => todo.push(other),
                }
            }
            Term::Pi { dom, cod: body, .. } | Term::Lam { dom, body, .. } => todo.extend([&**body, dom]),
            Term::Let { ty, val, body, run, span, .. } => {
                match run {
                    Run::Here => {}
                    Run::WithNext => found(Mention::Threads("par let"), *span),
                    Run::Spawn => found(Mention::Threads("spawn"), *span),
                }
                todo.extend([&**body, val]);
                todo.extend(ty.as_deref());
            }
            Term::Eq { ty, lhs, rhs, .. } => todo.extend([&**rhs, lhs, ty]),
            Term::Refl { ty, val, .. } => todo.extend([&**val, ty]),
            Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => todo.extend([&**base, proof, motive, rhs, lhs, ty]),
            Term::Match { scrut, scrut_ty, motive, arms, eq_name, span, .. } => {
                let mut ty = scrut_ty.as_deref();
                while let Some(Term::App { fun, .. }) = ty {
                    ty = Some(fun);
                }
                if let Some(Term::Global { name, .. }) = ty {
                    found(Mention::Opened(name, arms, eq_name.is_some()), *span);
                }
                todo.extend(arms.iter().rev().map(|a| &*a.body));
                todo.extend(motive.iter().map(|m| &*m.body));
                todo.extend(scrut_ty.as_deref());
                todo.push(scrut);
            }
            Term::Loop { vars, ret, body, .. } => {
                todo.extend([&**body, ret]);
                todo.extend(vars.iter().rev().flat_map(|v| [&*v.init, &*v.ty]));
            }
            Term::Continue { args, .. } => todo.extend(args.iter().rev().map(|a| &**a)),
            Term::Break { value, .. } => todo.push(value),
            // These two and `LeftOut` are gone in a checked declaration: the kernel replaces them, and
            // `vow_recheck` refuses one that is left. So no call stays unseen here.
            Term::Field { scrut, .. } => todo.push(scrut),
            Term::ByType { args, .. } => todo.extend(args.iter().rev().map(|a| &**a)),
        }
    }
}

/// The procs that are reached from some, with the way to each and to each kind.
pub struct Reached {
    /// In the order in which they were found, the nearest first.
    pub procs: Vec<Name>,
    /// Who mentions a proc first, and where; `None` for those at the start.
    from: HashMap<Name, (Option<Name>, Span)>,
    /// For each kind the last proc on the way, what it mentions there and where.
    last: BTreeMap<Kind, (Name, Name, Span)>,
    /// The `derive`s that made some of `procs`.
    by: HashMap<Name, String>,
}

impl Reached {
    pub fn kinds(&self) -> Kinds {
        Kinds::of(&self.last.keys().copied().collect::<Vec<_>>())
    }

    /// The way to the proc `name`.
    pub fn way(&self, name: &Name) -> Vec<Step> {
        let mut steps = Vec::new();
        let mut at = Some(name.clone());
        while let Some(n) = at {
            let Some((from, span)) = self.from.get(&n) else { break };
            steps.push(Step { name: n.to_string(), span: *span, by: self.by.get(&n).cloned() });
            at = from.clone();
        }
        steps.reverse();
        steps
    }

    pub fn ways(&self) -> Ways {
        let whole = |(proc, what, span): &(Name, Name, Span)| {
            let mut way = self.way(proc);
            way.push(Step { name: what.to_string(), span: *span, by: None });
            way
        };
        self.last.iter().map(|(k, last)| (*k, whole(last))).collect()
    }
}

impl<'a> Effects<'a> {
    pub fn new(checked: &'a Checked, loaded: &'a load::Loaded) -> Effects<'a> {
        Effects::numbered(checked.checker.env(), loaded, &Some, &checked.made_by)
    }

    /// For declarations whose files are not numbered as in `loaded`.
    pub fn numbered(env: &'a Env, loaded: &'a load::Loaded, number: &'a dyn Fn(u32) -> Option<u32>, made: &'a MadeBy) -> Effects<'a> {
        Effects { env, loaded, number, made, uses: RefCell::default() }
    }

    fn file(&self, file: u32) -> Option<&'a load::LoadedFile> {
        self.loaded.file((self.number)(file)?)
    }

    /// Whether the file is one of the standard library.
    pub fn is_library(&self, file: u32) -> bool {
        file < FIRST_USER_FILE || self.file(file).is_some_and(|f| f.library)
    }

    /// The dependency that the file belongs to.
    fn dependency(&self, file: u32) -> Option<&str> {
        self.file(file)?.package.as_ref().filter(|p| p.dependency).map(|p| p.name.as_str())
    }

    fn span_of(&self, name: &str) -> Option<Span> {
        self.env.decl(name).and_then(|d| function(d, name)).map(|f| f.span)
    }

    fn use_of(&self, name: &Name, args: &[&Term], span: Span) -> Option<Use> {
        let make = |kinds, enter| Some(Use { name: name.clone(), kinds, enter, span });
        if &**name == IO_PRINT_I64 {
            return make(Kinds::of(&[Kind::Output]), false);
        }
        let d = self.env.decl(name)?;
        if self.is_library(d.span().file) {
            if let Some(kinds) = library_proc(name, args) {
                return make(kinds, false);
            }
        }
        match d {
            Decl::Extern(e) if e.kind == FnKind::Proc => {
                let known = BUILTIN_PROCS.iter().find(|(n, _)| **n == **name);
                make(
                    match (&e.link, known) {
                        (Link::Import { .. } | Link::C(_), _) => Kinds::of(&[Kind::Host]),
                        (Link::Builtin, Some((_, kinds))) => Kinds::of(kinds),
                        (Link::Builtin, None) => Kinds::every(),
                    },
                    false,
                )
            }
            Decl::Fn(_) | Decl::Rec(_) if !self.env.is_derived(name) => make(Kinds::NONE, true),
            _ => None,
        }
    }

    fn uses_of(&self, name: &Name) -> Rc<Vec<Use>> {
        if let Some(u) = self.uses.borrow().get(name) {
            return u.clone();
        }
        let mut uses: Vec<Use> = Vec::new();
        let mut entered = HashSet::new();
        if let Some(f) = self.env.decl(name).and_then(|d| function(d, name)) {
            mentions(f, &mut |what, span| {
                let u = match what {
                    Mention::Global(name, args) => self.use_of(name, args, span),
                    Mention::Threads(what) => Some(Use { name: what.into(), kinds: Kinds::of(&[Kind::Threads]), enter: false, span }),
                    Mention::Opened(..) => None,
                };
                let new = u.filter(|u| u.kinds != Kinds::NONE || (u.enter && entered.insert(u.name.clone())));
                uses.extend(new);
            });
        }
        let uses = Rc::new(uses);
        self.uses.borrow_mut().insert(name.clone(), uses.clone());
        uses
    }

    /// What `roots` reach, without what a proc reaches through another one, for which `skip` of the two holds.
    pub fn reach(&self, roots: &[Name], skip: &dyn Fn(&str, &str) -> bool) -> Reached {
        let mut r = Reached { procs: Vec::new(), from: HashMap::new(), last: BTreeMap::new(), by: HashMap::new() };
        let mut todo: VecDeque<Name> = VecDeque::new();
        for n in roots {
            if !r.from.contains_key(n) {
                r.from.insert(n.clone(), (None, self.span_of(n).unwrap_or(Span::NONE)));
                todo.push_back(n.clone());
            }
        }
        while let Some(at) = todo.pop_front() {
            for u in self.uses_of(&at).iter().filter(|u| !skip(&at, &u.name)) {
                for k in u.kinds.iter() {
                    r.last.entry(k).or_insert_with(|| (at.clone(), u.name.clone(), u.span));
                }
                if u.enter && !r.from.contains_key(&u.name) {
                    r.from.insert(u.name.clone(), (Some(at.clone()), u.span));
                    todo.push_back(u.name.clone());
                }
            }
            r.by.extend(self.made.get(&at).map(|(by, _)| (at.clone(), by.clone())));
            r.procs.push(at);
        }
        r
    }

    /// The file that has to answer for `name`: the one that declares it, or the `derive` that made it.
    fn owner(&self, name: &str) -> Option<u32> {
        self.made.get(name).map(|(_, file)| *file).or_else(|| Some(self.span_of(name)?.file))
    }

    /// What the declarations of each dependency reach that a program reaches, by the name of the package. What a `derive` of a
    /// package made is a declaration of that package.
    /// The ways start where the program does. An `extern proc` is a declaration of its package, whoever calls it.
    /// `skip` is as in `reach`.
    pub fn by_package(&self, program: &Reached, skip: &dyn Fn(&str, &str) -> bool) -> BTreeMap<String, Ways> {
        let mut own: BTreeMap<String, Vec<Name>> = BTreeMap::new();
        for n in &program.procs {
            if let Some(p) = self.owner(n).and_then(|file| self.dependency(file)) {
                own.entry(p.to_string()).or_default().push(n.clone());
            }
        }
        let whole = |mut way: Vec<Step>| {
            let mut start = program.way(&Name::from(way[0].name.as_str()));
            way.splice(..1, start.drain(..));
            way
        };
        let mut found: BTreeMap<String, Ways> = own
            .into_iter()
            .map(|(p, procs)| (p, self.reach(&procs, skip).ways().into_iter().map(|(k, w)| (k, whole(w))).collect()))
            .collect();
        for n in &program.procs {
            for u in self.uses_of(n).iter() {
                let Some(Decl::Extern(e)) = self.env.decl(&u.name) else { continue };
                let Some(p) = self.dependency(e.span.file) else { continue };
                let ways = found.entry(p.to_string()).or_default();
                for k in u.kinds.iter() {
                    ways.entry(k).or_insert_with(|| {
                        let mut way = program.way(n);
                        way.push(Step { name: u.name.to_string(), span: u.span, by: None });
                        way
                    });
                }
            }
        }
        found
    }

    /// The way to what a program in a window reaches through it. It begins in the file that shows the window, not in the program.
    pub fn window(&self) -> Option<(Kind, Vec<Step>)> {
        let start = Step { name: load::WINDOW_START.into(), span: Span::NONE, by: None };
        self.loaded.is_window().then(|| (Kind::Window, vec![start]))
    }

    /// Where a program starts: `main` and every `export`. A file with neither is a library or has
    /// tests, and what counts are its procs for which `callable` holds.
    pub fn starts(&self, callable: &dyn Fn(&str) -> bool) -> Vec<Name> {
        let mut all: Vec<&FnDecl> = self.env.decls().into_iter().filter(|d| !self.is_library(d.span().file)).flat_map(Decl::fns).collect();
        // In the order of the text.
        all.sort_by_key(|f| (f.span.file, f.span.start));
        let names = |which: &dyn Fn(&FnDecl) -> bool| all.iter().filter(|f| which(f)).map(|f| f.name.clone()).collect::<Vec<Name>>();
        let starts = names(&|f| f.export || &*f.name == "main");
        if !starts.is_empty() {
            return starts;
        }
        let first = Some(self.loaded.first_file);
        names(&|f| (self.number)(f.span.file) == first && f.kind == FnKind::Proc && callable(&f.name))
    }
}

/// `E5050` for each kind that the program, or one of its dependencies, reaches and that an `allow`
/// of a `vow.pkg` leaves out.
pub fn check_limits(effects: &Effects) -> Vec<Diag> {
    let loaded = effects.loaded;
    let Some(own) = loaded.files.first().and_then(|f| f.package.as_ref()).filter(|_| !loaded.limits.is_empty()) else {
        return Vec::new();
    };
    // Other packages can call only what has the name of this one.
    let callable = |n: &str| n.split('.').next() == Some(own.name.as_str());
    let program = effects.reach(&effects.starts(&callable), &|_, _| false);
    let packages = effects.by_package(&program, &|_, _| false);
    let mut out = Vec::new();
    for limit in &loaded.limits {
        let whole;
        let ways = if limit.package == own.name {
            whole = program.ways().into_iter().chain(effects.window()).collect();
            &whole
        } else {
            match packages.get(&limit.package) {
                Some(w) => w,
                None => continue,
            }
        };
        for (kind, way) in ways.iter().filter(|(k, _)| !limit.kinds.has(**k)) {
            // The last place in the text of the package itself; none when the program calls its `extern proc`.
            let its = |s: &&Step| effects.file(s.span.file).and_then(|f| f.package.as_ref()).is_some_and(|p| p.name == limit.package);
            let at = way.iter().rev().find(its).or(way.last()).map_or(Span::NONE, |s| s.span);
            let (file, line) = loaded.file(limit.span.file).map_or((MANIFEST, 0), |f| {
                (f.path.as_str(), f.text.as_bytes().iter().take(limit.span.start as usize).filter(|b| **b == b'\n').count() + 1)
            });
            let what = if *kind == Kind::Window { format!("a program with this kind {WINDOW}") } else { shown(way) };
            out.push(
                Diag::new(codes::E_NOT_ALLOWED, at, format!("package `{}` reaches `{}`, which is not allowed", limit.package, kind.word()))
                    .note(what)
                    .note(format!("{file}:{line} says `allow {}`; add `{}` there if it is meant", limit.kinds.words(), kind.word())),
            );
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A `builtin proc` that is missing would count as everything, and a name that is wrong as nothing.
    #[test]
    fn every_builtin_proc_of_the_library_is_known() {
        let mut declared: Vec<&str> = Vec::new();
        let always = [crate::STD_BUILTINS_SOURCE, crate::STD_SOURCE];
        for text in crate::STD_MODULES.iter().map(|(_, text)| *text).chain(always) {
            let after = text.lines().filter_map(|l| l.strip_prefix("builtin proc "));
            declared.extend(after.map(|l| l.split('(').next().unwrap_or(l)));
        }
        let mut known: Vec<&str> = BUILTIN_PROCS.iter().map(|(n, _)| *n).collect();
        declared.sort_unstable();
        known.sort_unstable();
        assert_eq!(declared, known);
    }

    /// A new operation without a kind has to be put on one side: does a test that calls it end the same way each time?
    #[test]
    fn what_has_no_kind_is_an_answer_or_stays_in_the_program() {
        let stays = |n: &str| {
            // Stored functions, channels and tokens. Files that are open need something that opened them. Ciphers and sums only count.
            let own = ["fun.", "chan.", "task.", "io."].iter().any(|m| n.starts_with(m));
            own || ["fs.seek_once", "fs.sync_once", "fs.resize_once", "process.share"].contains(&n)
                || (n.starts_with("hard.") && n != "hard.processor_once")
        };
        for (n, kinds) in BUILTIN_PROCS {
            match kinds.is_empty() {
                true => assert_ne!(stays(n), ANSWERS.contains(n), "{n}: one of the two"),
                false => assert!(!ANSWERS.contains(n), "{n} has a kind, which says it already"),
            }
        }
        assert!(ANSWERS.iter().all(|a| BUILTIN_PROCS.iter().any(|(n, _)| n == a)));
    }

    #[test]
    fn the_words_are_in_the_order_of_the_kinds() {
        for (i, (kind, word, _)) in Kind::ALL.into_iter().enumerate() {
            assert_eq!((kind as usize, kind.word(), Kinds::named(word)), (i, word, Some(Kinds::of(&[kind]))));
        }
        assert_eq!(Kinds::every().words().split(' ').count(), Kind::ALL.len());
        assert_eq!((Kinds::named("files").map(Kinds::words), Kinds::named("none")), (Some("read-files write-files".into()), None));
    }
}
