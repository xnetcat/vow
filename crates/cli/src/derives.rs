//! Runs a `derive` of the program while the program is parsed (docs/DERIVE.md, `vow_syntax::Derives`).
//!
//! What it needs of the program is its own file and what that imports, never the file that uses it. These are parsed and checked
//! here, once more and on their own, with the cache of the program: so the front end stays the first step of every
//! command, and a `derive` means the same for `vow check`, `vow fmt`, `vow expand` and an editor.
//!
//! **It ends, and it always says the same.** It runs in the reference interpreter of `vow-backend`. All that a program runs has so
//! many steps together ([`Budget`]), which an answer that is known costs, too, and each so much memory ([`MOST_MEMORY`]). A proc that could reach the system, start a thread or wait is refused
//! before it runs, by what it mentions; the interpreter has no system to reach either, only one in its own memory. The secret of
//! the hash functions is a constant there. So its answer depends on the text of those files and on the type, and that is the key
//! under which the answer is kept in the cache.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::path::PathBuf;
use std::rc::{Rc, Weak};

use vow_backend::{Exit, Interpreter, ValidProgram};
use vow_cache::{Cache, CachedEnv};
use vow_core::shown::written;
use vow_core::{Diag, Name, Overflow, Span};
use vow_kernel::sha256;
use vow_syntax::{
    check_made, codes, not_a_derive, parse_file_expanding, Budget, DeriveCall, DeriveFile, Derives, Globals, ParseOptions, ProgramFile,
    DERIVE_MODULE, MOST_MADE, MOST_STEPS,
};

use crate::effects::{Effects, Kind, MadeBy};
use crate::{library_overflow, load, place_in, render, FIRST_USER_FILE, STD_FILES};

/// What a byte of what is made costs, which is read and checked after that, in steps.
const STEPS_A_BYTE: u64 = 16;
/// The most memory, in bytes.
pub const MOST_MEMORY: i64 = 64 << 20;

/// Changes when the same files and the same type may give another answer.
const VERSION: &str = concat!("derive/3 ", env!("CARGO_PKG_VERSION"));

/// The proc that runs one, and the one that gives it the type. Their names belong to the library, so that no file has them.
const START: &str = "std.derive_main";
const INPUT: &str = "std.derive_input";
/// The file number of its text.
const START_FILE: u32 = u32::MAX - 2;

type Hash = [u8; 32];

/// What is known after a file with a `derive` in it, or why it cannot be used.
type Ready = Rc<Result<Checked, Vec<String>>>;

struct Checked {
    globals: Globals,
    checker: CachedEnv,
    /// The programs that run a function of the file, or why it cannot run.
    programs: RefCell<HashMap<String, Built>>,
}

type Built = Rc<Result<ValidProgram, Refusal>>;

#[derive(Clone)]
struct Refusal {
    code: &'static str,
    message: String,
    notes: Vec<String>,
}

impl Refusal {
    fn new(code: &'static str, message: String, notes: Vec<String>) -> Refusal {
        Refusal { code, message, notes }
    }

    fn at(self, span: Span) -> Vec<Diag> {
        vec![self.notes.into_iter().fold(Diag::new(self.code, span, self.message), |d, n| d.note(n))]
    }
}

pub struct Runner {
    /// In the order in which they are checked.
    files: Vec<DeriveFile>,
    cache: Option<Cache>,
    budget: Rc<Budget>,
    hashes: RefCell<HashMap<u32, Hash>>,
    /// Itself, for a `derive` in a file with a `derive`.
    me: Weak<Runner>,
}

/// What is known of a question.
#[derive(Clone)]
enum Known {
    /// The answer, or why there is none, and the steps that it took.
    Ended(Result<String, Vec<Diag>>, u64),
    /// It did not end within so many steps.
    Endless(u64),
}

impl Known {
    /// For the cache on disk. What is wrong is not kept there.
    fn text(&self) -> Option<String> {
        match self {
            Known::Ended(Ok(text), steps) => Some(format!("{steps}\n{text}")),
            Known::Ended(Err(_), _) => None,
            Known::Endless(steps) => Some(format!("{steps}")),
        }
    }

    fn read(kept: &[u8]) -> Option<Known> {
        let kept = std::str::from_utf8(kept).ok()?;
        match kept.split_once('\n') {
            Some((steps, text)) => Some(Known::Ended(Ok(text.to_string()), steps.parse().ok()?)),
            None => Some(Known::Endless(kept.parse().ok()?)),
        }
    }
}

type Answer = Rc<Known>;

/// The answers of this process, the oldest first: an editor asks for the same ones after every change of a text.
#[derive(Default)]
struct Answers {
    known: HashMap<Hash, Answer>,
    order: VecDeque<Hash>,
    size: usize,
}

const MOST_ANSWERS: usize = 16 << 20;
/// How many files with a `derive` stay checked: an editor has the same ones after every change of a type.
const MOST_READY: usize = 4;

thread_local! {
    static ANSWERS: RefCell<Answers> = RefCell::default();
    static READY: RefCell<VecDeque<(Hash, Ready)>> = RefCell::default();
}

fn size(a: &Answer) -> usize {
    match &**a {
        Known::Ended(Ok(text), _) => text.len(),
        _ => 1024,
    }
}

impl Answers {
    fn keep(&mut self, key: Hash, answer: Answer) {
        self.size += size(&answer);
        match self.known.insert(key, answer) {
            Some(old) => self.size -= size(&old),
            None => self.order.push_back(key),
        }
        while self.size > MOST_ANSWERS {
            let Some(old) = self.order.pop_front() else { break };
            self.size -= self.known.remove(&old).map_or(0, |a| size(&a));
        }
    }
}

impl Runner {
    pub fn new(files: Vec<DeriveFile>, cache: Option<Cache>, budget: Rc<Budget>) -> Rc<Runner> {
        Rc::new_cyclic(|me| Runner { files, cache, budget, hashes: RefCell::default(), me: me.clone() })
    }

    /// For the program `loaded`. `None` when it has no `derive`: `std/derive.vow` is not in it.
    pub fn of(loaded: &load::Loaded, cache: impl FnOnce() -> Option<Cache>) -> Option<Rc<dyn Derives>> {
        loaded.files.iter().find(|f| f.library && f.path == DERIVE_MODULE)?;
        let file = |n: &u32| {
            let f = loaded.file(*n)?;
            let sees = loaded.transitive_imports(*n);
            Some(DeriveFile {
                number: *n,
                path: f.path.clone(),
                text: Rc::from(f.text.as_str()),
                library: f.library,
                overflow: f.overflow(),
                imports: f.imports.clone(),
                sees,
            })
        };
        Some(Runner::new(loaded.order.iter().filter_map(file).collect(), cache(), Budget::new()))
    }

    fn file(&self, number: u32) -> Option<&DeriveFile> {
        self.files.iter().find(|f| f.number == number)
    }

    /// The files that a `derive` in `file` depends on, itself the last.
    fn needed<'a>(&'a self, file: &'a DeriveFile) -> Vec<&'a DeriveFile> {
        let sees: HashSet<u32> = file.sees.iter().copied().collect();
        self.files
            .iter()
            .filter(|f| f.number != file.number && sees.contains(&f.number))
            .chain([self.file(file.number).unwrap_or(file)])
            .collect()
    }

    /// The names that are kept apart in the program that `file` is the root of.
    fn apart(&self, file: &DeriveFile) -> HashMap<u32, vow_syntax::Apart> {
        let needed = self.needed(file);
        let files =
            needed.iter().map(|f| ProgramFile { number: f.number, path: &f.path, text: &f.text, library: f.library, imports: &f.imports });
        let mut all = vow_syntax::apart(&files.collect::<Vec<_>>());
        // What is written to start a function sees what the file does.
        let own = all.get(&file.number).cloned();
        all.extend(own.map(|names| (START_FILE, names)));
        all
    }

    fn hash(&self, file: &DeriveFile) -> Hash {
        *self.hashes.borrow_mut().entry(file.number).or_insert_with(|| {
            // The same text with another setting is another program.
            sha256(&[&[file.overflow as u8][..], file.text.as_bytes()].concat())
        })
    }

    fn key(&self, call: &DeriveCall, file: &DeriveFile) -> Hash {
        let mut all = Vec::new();
        for part in [VERSION, vow_kernel::KERNEL_VERSION, vow_cache::RECHECK_VERSION, call.function, call.given] {
            all.extend((part.len() as u64).to_le_bytes());
            all.extend(part.as_bytes());
        }
        all.extend(prelude_hash());
        self.needed(file).iter().for_each(|f| all.extend(self.hash(f)));
        sha256(&all)
    }

    /// Parses and checks `file` and what it needs.
    fn prepare(&self, file: &DeriveFile) -> Ready {
        let mut all = Vec::new();
        for f in self.needed(file) {
            all.extend(f.number.to_le_bytes());
            all.extend(self.hash(f));
            all.extend(sha256(f.path.as_bytes()));
        }
        let key = sha256(&all);
        if let Some(r) = READY.with_borrow(|r| r.iter().find(|(k, _)| *k == key).map(|(_, r)| r.clone())) {
            return r;
        }
        let ready = Rc::new(self.checked(file));
        if ready.is_err() && self.budget.is_short() {
            // Another time a `derive` in it may end.
            return ready;
        }
        READY.with_borrow_mut(|r| {
            r.truncate(MOST_READY - 1);
            r.push_front((key, ready.clone()));
        });
        ready
    }

    fn checked(&self, file: &DeriveFile) -> Result<Checked, Vec<String>> {
        let mut globals = Globals::with_builtins();
        globals.run_derives_with(self.me.upgrade().map(|me| me as Rc<dyn Derives>));
        globals.keep_apart(self.apart(file));
        let mut checker = CachedEnv::with_recheck(self.cache.clone());
        let mut add = |number: u32, path: &str, text: &str, overflow: Overflow, options: &ParseOptions| {
            globals.set_overflow(number, overflow);
            let told = |ds: Vec<Diag>| ds.iter().take(1).map(|d| self.told(d, number, path, text)).collect::<Vec<_>>();
            let (decls, derived) = parse_file_expanding(&mut globals, number, text, options).map_err(told)?;
            for d in decls {
                let from = derived.iter().find(|m| m.span == d.span());
                check_made(&d, from, &mut checker, CachedEnv::check_decl, CachedEnv::place).map_err(told)?;
            }
            Ok::<_, Vec<String>>(())
        };
        for (i, (path, text)) in STD_FILES.iter().enumerate() {
            let options = ParseOptions { allow_builtin: true, visible: None };
            add(i as u32, path, text, library_overflow(path), &options)?;
        }
        for f in self.needed(file) {
            let visible: HashSet<u32> = (0..STD_FILES.len() as u32).chain(f.sees.iter().copied()).collect();
            add(f.number, &f.path, &f.text, f.overflow, &ParseOptions { allow_builtin: f.library, visible: Some(&visible) })?;
        }
        Ok(Checked { globals, checker, programs: RefCell::default() })
    }

    /// `d` in one line. It is in the text at `path`, which has the number `number`.
    fn told(&self, d: &Diag, number: u32, path: &str, text: &str) -> String {
        if d.span.file != number {
            return format!("{path}: {}: {}", d.code, d.message);
        }
        let at = render::position(text, d.span.start as usize);
        format!("{path}:{}:{}: {}: {}", at.line, at.col, d.code, d.message)
    }

    /// The program that runs `function` for the type that its host gives it.
    fn program(&self, ready: &Checked, function: &str) -> Built {
        if let Some(b) = ready.programs.borrow().get(function) {
            return b.clone();
        }
        let built = Rc::new(self.build(ready, function));
        ready.programs.borrow_mut().insert(function.to_string(), built.clone());
        built
    }

    fn build(&self, ready: &Checked, function: &str) -> Result<ValidProgram, Refusal> {
        let cannot = |notes| Refusal::new(codes::DERIVE_RUN, format!("`{function}` cannot run"), notes);
        if let Some((kind, way)) = self.reaches(&ready.checker, &ready.globals.core_name_in(function, START_FILE)) {
            let message = format!("`{function}` reaches the system (`{}`), which a `derive` cannot", kind.word());
            return Err(Refusal::new(codes::DERIVE_SYSTEM, message, vec![way]));
        }
        let text = format!(
            "extern proc {INPUT}(i: i64) -> i64 = \"derive\" \"input\";\n\
             proc {START}() -> Bool {{ derive.start(proc(i: i64) => {INPUT}(i), proc(ref d: derive.Data) => {function}(d)); true }}\n"
        );
        // Who calls it with a type that is another one sees that here.
        let wrong = || Refusal::new(codes::DERIVE_NOT_ONE, not_a_derive(function), Vec::new());
        let options = ParseOptions { allow_builtin: false, visible: None };
        let (decls, _) = parse_file_expanding(&mut ready.globals.clone(), START_FILE, &text, &options).map_err(|_| wrong())?;
        let mut env = ready.checker.env().clone();
        for d in &decls {
            env.check_decl(d).map_err(|_| wrong())?;
        }
        // Where a sum did not fit.
        let place = |at: Span| match STD_FILES.get(at.file as usize) {
            Some((path, text)) => place_in(path, text, at),
            None => self.file(at.file).map_or_else(|| "vow".into(), |f| place_in(&f.path, &f.text, at)),
        };
        let program = vow_lower::lower_test(vow_lower::Given { env: &env, own: None, at: Some(&place) }, START, 0, 1)
            .map_err(|ds| cannot(ds.iter().take(1).map(|d| format!("{}: {}", d.code, d.message)).collect()))?;
        ValidProgram::new(program).map_err(|e| cannot(vec![e.message]))
    }

    fn answer(&self, call: &DeriveCall, file: &DeriveFile) -> Known {
        let function = call.function;
        let ready = self.prepare(file);
        let refusal = |why: String, notes| Refusal::new(codes::DERIVE_RUN, format!("`{function}` {why}"), notes).at(call.span);
        let ready = match &*ready {
            Ok(r) => r,
            Err(notes) => return Known::Ended(Err(refusal("cannot run: its file does not check".into(), notes.clone())), 0),
        };
        let program = self.program(ready, function);
        let program = match &*program {
            Ok(p) => p,
            Err(r) => return Known::Ended(Err(r.clone().at(call.span)), 0),
        };
        let most = self.budget.left();
        let mut machine = Interpreter::of(program);
        machine.set_steps(most);
        machine.set_max_memory(MOST_MEMORY);
        if let Some(stop) = self.budget.stop.clone() {
            machine.stop_when(move || stop());
        }
        let given: Vec<u8> = call.given.bytes().collect();
        machine.set_host(move |c| match (c.module, c.name, c.args) {
            ("derive", "input", [i]) => Ok(usize::try_from(*i).map_or(given.len() as i64, |i| given.get(i).map_or(0, |b| i64::from(*b)))),
            _ => Err("a `derive` has no host".into()),
        });
        let end = machine.run_main();
        if machine.steps() == 0 {
            return Known::Endless(most);
        }
        if machine.was_stopped() {
            self.budget.give_up();
        }
        let failed = |why: String| Err(refusal(why, Vec::new()));
        let answer = match end {
            Ok(Exit::Return(0)) => String::from_utf8(machine.take_output()).or_else(|_| failed("made a text that is not UTF-8".into())),
            Ok(Exit::Abort(134)) => failed(format!("needs more than {} MiB of memory", MOST_MEMORY >> 20)),
            Ok(Exit::Abort(n)) if n & 255 == 134 => failed(format!("stopped: {}", program.program().message(n >> 8))),
            Ok(Exit::Return(n) | Exit::Abort(n)) => failed(format!("stopped with the status {n}")),
            Err(e) => failed(format!("stopped: {}", e.message)),
        };
        // What is longer is refused without a look at it.
        let bytes = answer.as_ref().map_or(0, |a| a.len().min(MOST_MADE) as u64);
        let steps = most - machine.steps() + bytes * STEPS_A_BYTE;
        if steps < most {
            Known::Ended(answer, steps)
        } else {
            Known::Endless(most)
        }
    }

    /// Why there is no answer when `left` steps are not enough.
    fn endless(&self, call: &DeriveCall, left: u64) -> Vec<Diag> {
        let (function, budget) = (call.function, &self.budget);
        let most = budget.most / 1_000_000;
        let message = if left == budget.most {
            format!("`{function}` did not end within {most} million steps")
        } else {
            format!("`{function}` did not end within the {most} million steps that all `derive`s of a program have together")
        };
        let mut notes = Vec::new();
        if left < budget.most {
            notes.push(format!("those before it took {} million", (budget.most - left) / 1_000_000));
        }
        if budget.known_is_free {
            let more = MOST_STEPS / 1_000_000;
            notes.push(format!("this is the limit of an editor: `vow check` gives them {more} million and keeps what they make"));
        }
        Refusal::new(codes::DERIVE_RUN, message, notes).at(call.span)
    }

    /// Something of the system that `function` reaches, and the way there.
    fn reaches(&self, checker: &CachedEnv, function: &str) -> Option<(Kind, String)> {
        // As the walk wants it: the files in a row, and which are the library's.
        let of = |f: &DeriveFile| load::LoadedFile {
            path: f.path.clone(),
            text: String::new(),
            canon: PathBuf::new(),
            library: f.library,
            package: None,
            imports: Vec::new(),
            verified: false,
        };
        let loaded = load::Loaded {
            first_file: FIRST_USER_FILE,
            files: self.files.iter().map(of).collect(),
            order: Vec::new(),
            diags: Vec::new(),
            limits: Vec::new(),
            ffi: BTreeMap::new(),
        };
        let number = |n: u32| match n < FIRST_USER_FILE {
            true => Some(n),
            false => self.files.iter().position(|f| f.number == n).map(|i| FIRST_USER_FILE + i as u32),
        };
        let made = MadeBy::new();
        let found: BTreeMap<_, _> =
            Effects::numbered(checker.env(), &loaded, &number, &made).reach(&[Name::from(function)], &|_, _| false).ways();
        let (kind, way) = found.into_iter().next()?;
        Some((kind, way.iter().map(|s| written(&s.name)).collect::<Vec<_>>().join(" -> ")))
    }
}

impl Derives for Runner {
    fn run(&self, call: &DeriveCall) -> Result<String, Vec<Diag>> {
        let Some(file) = self.file(call.file) else {
            let message = format!("`{}` cannot run: its file is not known (a bug in vow)", call.function);
            return Err(vec![Diag::new(codes::DERIVE_RUN, call.span, message)]);
        };
        let key = self.key(call, file);
        let (budget, left) = (&self.budget, self.budget.left());
        let kept = || self.cache.as_ref()?.text(&key).and_then(|t| Known::read(&t)).map(Rc::new);
        let known = ANSWERS.with_borrow(|a| a.known.get(&key).cloned()).or_else(|| {
            let known = kept()?;
            ANSWERS.with_borrow_mut(|a| a.keep(key, known.clone()));
            Some(known)
        });
        // One that did not end can end with more steps.
        let known = known.filter(|k| !matches!(**k, Known::Endless(steps) if steps < left));
        let answer = match &known {
            Some(k) => {
                let good = match &**k {
                    Known::Ended(_, steps) => budget.known_is_free || budget.pay(key, *steps),
                    Known::Endless(steps) => {
                        budget.pay(key, *steps);
                        false
                    }
                };
                if good {
                    k.clone()
                } else {
                    Rc::new(Known::Endless(left))
                }
            }
            // An editor asks for the same after each change, so nothing is tried that cannot end.
            None if left == 0 => Rc::new(Known::Endless(0)),
            None => {
                let new = Rc::new(self.answer(call, file));
                if budget.gave_up() {
                    return Err(vec![Diag::new(codes::DERIVE_RUN, call.span, format!("`{}` was stopped", call.function))]);
                }
                let steps = match &*new {
                    Known::Ended(_, steps) | Known::Endless(steps) => *steps,
                };
                budget.pay(key, steps);
                if !(budget.is_short() && matches!(&*new, Known::Ended(Err(_), _))) {
                    if let (Some(c), Some(text)) = (&self.cache, new.text()) {
                        c.keep_text(&key, text.as_bytes());
                    }
                    ANSWERS.with_borrow_mut(|a| a.keep(key, new.clone()));
                }
                new
            }
        };
        match &*answer {
            Known::Ended(Ok(text), _) => Ok(text.clone()),
            Known::Ended(Err(ds), _) => Err(ds.iter().map(|d| Diag { span: call.span, ..d.clone() }).collect()),
            Known::Endless(_) => Err(self.endless(call, left)),
        }
    }
}

/// The hash of what every program has.
fn prelude_hash() -> Hash {
    static HASH: std::sync::OnceLock<Hash> = std::sync::OnceLock::new();
    *HASH.get_or_init(|| sha256(&STD_FILES.iter().flat_map(|(_, text)| sha256(text.as_bytes())).collect::<Vec<u8>>()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn answers_have_a_limit() {
        let mut a = Answers::default();
        for i in 0..40u8 {
            a.keep([i; 32], Rc::new(Known::Ended(Ok("x".repeat(1 << 20)), 1)));
        }
        assert!(
            a.size <= MOST_ANSWERS && a.known.len() == a.order.len() && a.known.contains_key(&[39; 32]) && !a.known.contains_key(&[0; 32])
        );
        a.keep([39; 32], Rc::new(Known::Endless(1)));
        assert_eq!(a.known.len(), a.order.len());
    }
}
