//! The functions of the module, for `site/play/worker.js`.
//!
//! A request is JSON: `reserve` makes room for its bytes, `request` does it and gives the length of the
//! answer, which is at `answer`. A request about a program is made of `open`, `step` until it is 0,
//! and what is wanted of it.
//!
//! When the engine ends the module in the middle (its stack is too small, or the compiler panicked),
//! nothing here can be called any more, but the memory can be read: `blame` has what identifies the declaration
//! that was being checked, and `said` the message of the panic. Both are written before.

use std::cell::RefCell;

use vow_cli::json::{parse, Json, Value};

use crate::{Files, Options, Play, Reason};

/// A text for JavaScript: its address and its length.
#[repr(C)]
struct Shared {
    at: *const u8,
    length: usize,
}

/// The answer, the module that was built, the declaration that is being checked, its name, and what a panic said.
#[no_mangle]
static mut SHARED: [Shared; 5] = [const { Shared { at: std::ptr::null(), length: 0 } }; 5];
const ANSWER: usize = 0;
const MODULE: usize = 1;
const BLAMED: usize = 2;
const NAME: usize = 3;
const SAID: usize = 4;

thread_local! {
    static PLAY: RefCell<Option<Play>> = const { RefCell::new(None) };
    static INPUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    /// What `SHARED` points to.
    static KEPT: RefCell<[Vec<u8>; 5]> = const { RefCell::new([const { Vec::new() }; 5]) };
}

fn share(which: usize, bytes: Vec<u8>) {
    let (at, length) = (bytes.as_ptr(), bytes.len());
    // SAFETY: there is one thread, and no reference to `SHARED` anywhere. The bytes live in `KEPT` until the
    // next call for `which`, which changes the address first.
    unsafe {
        SHARED[which] = Shared { at, length };
    }
    KEPT.with(|k| k.borrow_mut()[which] = bytes);
}

fn play<T>(f: impl FnOnce(&mut Play) -> T) -> T {
    PLAY.with(|p| f(p.borrow_mut().get_or_insert_with(Play::new)))
}

/// Where the texts for JavaScript are: `SHARED`, pairs of an address and a length.
#[no_mangle]
extern "C" fn shared() -> *const u8 {
    (&raw const SHARED).cast()
}

/// Room for a request of `length` bytes.
#[no_mangle]
extern "C" fn reserve(length: usize) -> *mut u8 {
    INPUT.with(|i| {
        let mut i = i.borrow_mut();
        i.clear();
        i.resize(length, 0);
        i.as_mut_ptr()
    })
}

/// Before anything else: a panic leaves its message.
#[no_mangle]
extern "C" fn start() {
    std::panic::set_hook(Box::new(|info| share(SAID, info.to_string().into_bytes())));
    play(|_| ());
}

/// Takes the pack of proofs of the library that was put where `reserve` said. The answer is `null`, or why it is
/// not used.
#[no_mangle]
extern "C" fn proofs() {
    let pack = INPUT.with(|i| std::mem::take(&mut *i.borrow_mut()));
    let done = play(|p| p.use_proofs(pack));
    share(ANSWER, done.map_or_else(|e| Json::Str(e), |()| Json::Null).encode().into_bytes());
}

/// Says which declaration the next `step` checks: what identifies it, and its name. Both are empty when it does
/// something else.
#[no_mangle]
extern "C" fn next() {
    let (key, name) = play(|p| p.next()).unwrap_or_default();
    share(BLAMED, key.into_bytes());
    share(NAME, name.into_bytes());
}

/// Does a step for the open program. 1 when there is more to do.
#[no_mangle]
extern "C" fn step() -> u32 {
    next();
    let more = play(Play::step);
    share(BLAMED, Vec::new());
    share(NAME, Vec::new());
    u32::from(more)
}

fn files(v: &Value) -> Files {
    let text = |v: &Value| v.as_str().unwrap_or_default().to_string();
    let texts = match v.get("files") {
        Value::Obj(all) => all.iter().map(|(name, t)| (name.clone(), text(t))).collect(),
        _ => Default::default(),
    };
    Files { root: text(v.get("root")), texts }
}

fn answer(v: &Value) -> Json {
    let at = || v.get("at").as_int().and_then(|n| usize::try_from(n).ok()).unwrap_or(0);
    let text = || v.get("text").as_str().unwrap_or_default();
    match v.get("op").as_str().unwrap_or_default() {
        "open" => play(|p| p.open(files(v))),
        "refuse" => play(|p| {
            let reason = Reason::of(v.get("reason").as_str().unwrap_or_default());
            p.refuse(v.get("key").as_str().unwrap_or_default().into(), v.get("name").as_str().unwrap_or_default(), reason);
        }),
        "panics" => play(|p| p.panic_at(v.get("name").as_str().unwrap_or_default())),
        "wants" => return Json::Arr(play(|p| p.wants()).into_iter().map(Json::str).collect()),
        "check" => return play(Play::check),
        "proved" => return play(Play::proved),
        "build" => {
            let flag = |name: &str| v.get(name).as_bool() == Some(true);
            let pages = v.get("pages").as_int().and_then(|n| u32::try_from(n).ok());
            let (said, module) = play(|p| p.build(flag("page"), &Options { vectors: flag("vectors"), pages }));
            share(MODULE, module.unwrap_or_default());
            return said;
        }
        "format" => return play(|p| p.format(text())),
        "expand" => return play(|p| p.expand(&files(v))),
        "paint" => return play(|p| p.paint(text())),
        "hover" => return play(|p| p.hover(at())),
        "complete" => return play(|p| p.complete(at())),
        _ => {}
    }
    Json::Null
}

/// Does the request that was put where `reserve` said.
#[no_mangle]
extern "C" fn request() {
    let input = INPUT.with(|i| std::mem::take(&mut *i.borrow_mut()));
    let value = std::str::from_utf8(&input).ok().and_then(|t| parse(t).ok()).unwrap_or(Value::Null);
    drop(input);
    let said = answer(&value).encode();
    share(ANSWER, said.into_bytes());
}
