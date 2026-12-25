//! Runs a `derive` of the program while the program is parsed (docs/DERIVE.md, `vow_syntax::Derives`).
//!
//! What it needs of the program is its own file and what that imports, never the file that uses it. These are parsed and checked
//! here, once more and on their own, with the cache of the program: so the front end stays the first step of every
//! command, and a `derive` means the same for `vow check`, `vow fmt`, `vow expand` and an editor.
//!
//! **It ends, and it always says the same.** It runs in the reference interpreter of `vow-backend` with so many calls and
//! so much memory ([`MOST_CALLS`], [`MOST_MEMORY`]). A proc that could reach the system, start a thread or wait is refused
//! before it runs, by what it mentions; the interpreter has no system to reach either, only one in its own memory. The secret of
//! the hash functions is a constant there. So its answer depends on the text of those files and on the type, and that is the key
//! under which the answer is kept in the cache.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::path::PathBuf;
use std::rc::{Rc, Weak};

use vow_backend::{Exit, Interpreter};
use vow_cache::{Cache, CachedEnv};
use vow_core::{Diag, Name};
use vow_kernel::sha256;
use vow_syntax::{codes, not_a_derive, parse_file, DeriveCall, Derives, Globals, ParseOptions};

use crate::effects::{Effects, Kind};
use crate::{load, render, FIRST_USER_FILE, STD_FILES};

/// The most calls of functions, which rounds of loops are, too.
pub const MOST_CALLS: u64 = 20_000_000;
/// The most memory, in bytes.
pub const MOST_MEMORY: i64 = 64 << 20;

/// Changes when the same files and the same type may give another answer.
const VERSION: &str = concat!("derive/1 ", env!("CARGO_PKG_VERSION"));

/// The proc that runs one. Its name belongs to the library, so that no file has it.
const START: &str = "std.derive_main";
/// The file number of its text.
const START_FILE: u32 = u32::MAX - 2;

type Hash = [u8; 32];

/// A file of a program.
#[derive(Clone)]
pub struct DeriveFile {
    pub number: u32,
    pub path: String,
    pub text: Rc<str>,
    pub library: bool,
    /// The files that it sees, besides those that every program has.
    pub sees: Vec<u32>,
}

/// What is known after a file with a `derive` in it, or why it cannot be used.
type Ready = Rc<Result<(Globals, CachedEnv), Vec<String>>>;

pub struct Runner {
    /// In the order in which they are checked.
    files: Vec<DeriveFile>,
    cache: Option<Cache>,
    hashes: RefCell<HashMap<u32, Hash>>,
    ready: RefCell<HashMap<u32, Ready>>,
    /// Itself, for a `derive` in a file with a `derive`.
    me: Weak<Runner>,
}

/// The answers of this process, the oldest first: an editor asks for the same ones after every change of a text.
#[derive(Default)]
struct Answers {
    known: HashMap<Hash, Rc<str>>,
    order: VecDeque<Hash>,
    size: usize,
}

const MOST_ANSWERS: usize = 16 << 20;

thread_local! {
    static ANSWERS: RefCell<Answers> = RefCell::default();
}

impl Answers {
    fn keep(&mut self, key: Hash, answer: Rc<str>) {
        self.size += answer.len();
        match self.known.insert(key, answer) {
            Some(old) => self.size -= old.len(),
            None => self.order.push_back(key),
        }
        while self.size > MOST_ANSWERS {
            let Some(old) = self.order.pop_front() else { break };
            self.size -= self.known.remove(&old).map_or(0, |a| a.len());
        }
    }
}

impl Runner {
    pub fn new(files: Vec<DeriveFile>, cache: Option<Cache>) -> Rc<Runner> {
        Rc::new_cyclic(|me| Runner { files, cache, hashes: RefCell::default(), ready: RefCell::default(), me: me.clone() })
    }

    /// For the program `loaded`.
    pub fn of(loaded: &load::Loaded, cache: Option<Cache>) -> Rc<Runner> {
        let file = |n: &u32| {
            let f = loaded.file(*n)?;
            let sees = loaded.transitive_imports(*n);
            Some(DeriveFile { number: *n, path: f.path.clone(), text: Rc::from(f.text.as_str()), library: f.library, sees })
        };
        Runner::new(loaded.order.iter().filter_map(file).collect(), cache)
    }

    fn file(&self, number: u32) -> Option<&DeriveFile> {
        self.files.iter().find(|f| f.number == number)
    }

    /// The files that a `derive` in `file` depends on, itself the last.
    fn needed(&self, file: &DeriveFile) -> Vec<&DeriveFile> {
        let sees: HashSet<u32> = file.sees.iter().copied().collect();
        self.files.iter().filter(|f| f.number != file.number && sees.contains(&f.number)).chain([self.file(file.number).unwrap_or(file)]).collect()
    }

    fn hash(&self, file: &DeriveFile) -> Hash {
        *self.hashes.borrow_mut().entry(file.number).or_insert_with(|| sha256(file.text.as_bytes()))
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
        if let Some(r) = self.ready.borrow().get(&file.number) {
            return r.clone();
        }
        let ready = Rc::new(self.checked(file));
        self.ready.borrow_mut().insert(file.number, ready.clone());
        ready
    }

    fn checked(&self, file: &DeriveFile) -> Result<(Globals, CachedEnv), Vec<String>> {
        let mut globals = Globals::with_builtins();
        if let Some(me) = self.me.upgrade() {
            globals.run_derives_with(me);
        }
        let mut checker = CachedEnv::with_recheck(self.cache.clone());
        let mut add = |number: u32, path: &str, text: &str, options: &ParseOptions| {
            let told = |ds: Vec<Diag>| ds.iter().take(1).map(|d| self.told(d, number, path, text)).collect::<Vec<_>>();
            for d in parse_file(&mut globals, number, text, options).map_err(told)? {
                checker.check_decl(&d).map_err(told)?;
            }
            Ok(())
        };
        for (i, (path, text)) in STD_FILES.iter().enumerate() {
            add(i as u32, path, text, &ParseOptions { allow_builtin: true, visible: None })?;
        }
        for f in self.needed(file) {
            let visible: HashSet<u32> = (0..STD_FILES.len() as u32).chain(f.sees.iter().copied()).collect();
            add(f.number, &f.path, &f.text, &ParseOptions { allow_builtin: f.library, visible: Some(&visible) })?;
        }
        Ok((globals, checker))
    }

    /// `d` in one line. It is in the text at `path`, which has the number `number`.
    fn told(&self, d: &Diag, number: u32, path: &str, text: &str) -> String {
        if d.span.file != number {
            return format!("{path}: {}: {}", d.code, d.message);
        }
        let at = render::position(text, d.span.start as usize);
        format!("{path}:{}:{}: {}: {}", at.line, at.col, d.code, d.message)
    }

    fn answer(&self, call: &DeriveCall, file: &DeriveFile) -> Result<String, Vec<Diag>> {
        let refuse = |code, message: String, notes: Vec<String>| {
            Err(vec![notes.into_iter().fold(Diag::new(code, call.span, message), |d, n| d.note(n))])
        };
        let function = call.function;
        let ready = self.prepare(file);
        let (globals, checker) = match &*ready {
            Ok(r) => r,
            Err(notes) => return refuse(codes::DERIVE_RUN, format!("`{function}` cannot run: its file does not check"), notes.clone()),
        };
        if let Some((kind, way)) = self.reaches(checker, function) {
            let message = format!("`{function}` reaches the system (`{}`), which a `derive` cannot", kind.word());
            return refuse(codes::DERIVE_SYSTEM, message, vec![way]);
        }
        let text = format!(
            "proc {START}() -> Bool {{ derive.start(\"{}\", proc(ref d: derive.Type) => {function}(d)); true }}\n",
            literal(call.given)
        );
        // Who calls it with a type that is another one sees that here.
        let wrong = || refuse(codes::DERIVE_NOT_ONE, not_a_derive(function), Vec::new());
        let mut globals = globals.clone();
        let Ok(decls) = parse_file(&mut globals, START_FILE, &text, &ParseOptions { allow_builtin: false, visible: None }) else {
            return wrong();
        };
        let mut env = checker.env().clone();
        for d in &decls {
            if env.check_decl(d).is_err() {
                return wrong();
            }
        }
        let program = match vow_lower::lower_test(&env, START, 0, 1) {
            Ok(p) => p,
            Err(ds) => {
                let notes = ds.iter().take(1).map(|d| format!("{}: {}", d.code, d.message)).collect();
                return refuse(codes::DERIVE_RUN, format!("`{function}` cannot run"), notes);
            }
        };
        let mut machine = match Interpreter::new(&program) {
            Ok(m) => m,
            Err(e) => return refuse(codes::DERIVE_RUN, format!("`{function}` cannot run"), vec![e.message]),
        };
        machine.set_fuel(MOST_CALLS);
        machine.set_max_memory(MOST_MEMORY);
        let end = machine.run_main();
        let failed = |why: String| refuse(codes::DERIVE_RUN, format!("`{function}` {why}"), Vec::new());
        match end {
            Ok(Exit::Return(0)) => {}
            Ok(Exit::Abort(134)) => return failed(format!("needs more than {} MiB of memory", MOST_MEMORY >> 20)),
            Ok(Exit::Return(n) | Exit::Abort(n)) => return failed(format!("stopped with the status {n}")),
            Err(_) if machine.fuel() == 0 => return failed(format!("did not end within {MOST_CALLS} calls")),
            Err(e) => return failed(format!("stopped: {}", e.message)),
        }
        String::from_utf8(machine.take_output()).or_else(|_| failed("made a text that is not UTF-8".into()))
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
        };
        let number = |n: u32| match n < FIRST_USER_FILE {
            true => Some(n),
            false => self.files.iter().position(|f| f.number == n).map(|i| FIRST_USER_FILE + i as u32),
        };
        let found: BTreeMap<_, _> = Effects::numbered(checker.env(), &loaded, &number).reach(&[Name::from(function)], &|_, _| false).ways();
        let (kind, way) = found.into_iter().next()?;
        Some((kind, way.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join(" -> ")))
    }
}

impl Derives for Runner {
    fn run(&self, call: &DeriveCall) -> Result<String, Vec<Diag>> {
        let Some(file) = self.file(call.file) else {
            let message = format!("`{}` cannot run: its file is not known (a bug in vow)", call.function);
            return Err(vec![Diag::new(codes::DERIVE_RUN, call.span, message)]);
        };
        let key = self.key(call, file);
        if let Some(a) = ANSWERS.with_borrow(|a| a.known.get(&key).cloned()) {
            return Ok(a.to_string());
        }
        let kept = self.cache.as_ref().and_then(|c| c.text(&key)).and_then(|t| String::from_utf8(t).ok());
        let answer = match kept {
            Some(a) => a,
            None => {
                let a = self.answer(call, file)?;
                if let Some(c) = &self.cache {
                    c.keep_text(&key, a.as_bytes());
                }
                a
            }
        };
        ANSWERS.with_borrow_mut(|a| a.keep(key, Rc::from(answer.as_str())));
        Ok(answer)
    }
}

/// The hash of what every program has.
fn prelude_hash() -> Hash {
    static HASH: std::sync::OnceLock<Hash> = std::sync::OnceLock::new();
    *HASH.get_or_init(|| sha256(&STD_FILES.iter().flat_map(|(_, text)| sha256(text.as_bytes())).collect::<Vec<u8>>()))
}

/// `text` as what stands between the quotes of a string literal.
fn literal(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 64);
    for b in text.bytes() {
        match b {
            b'"' | b'\\' | 0..=31 | 127.. => out += &format!("\\x{b:02x}"),
            _ => out.push(char::from(b)),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_literal_stands_for_its_text() {
        assert_eq!(literal("a\"b\\c\n{é}"), "a\\x22b\\x5cc\\x0a{\\xc3\\xa9}");
    }

    #[test]
    fn answers_have_a_limit() {
        let mut a = Answers::default();
        for i in 0..40u8 {
            a.keep([i; 32], Rc::from("x".repeat(1 << 20)));
        }
        assert!(a.size <= MOST_ANSWERS && a.known.len() == a.order.len() && a.known.contains_key(&[39; 32]) && !a.known.contains_key(&[0; 32]));
        a.keep([39; 32], Rc::from("y"));
        assert_eq!(a.known.len(), a.order.len());
    }
}
