//! How much stack a native program needs.
//!
//! The emitters write down what each function they made takes ([`Frames`]); [`StackUse`] adds it up along
//! the calls. A program whose calls go in no circle has an answer by itself. For a recursion somebody has to know how deep it
//! goes: whoever lowered the program says so in [`Options::nested`](crate::Options::nested), for the
//! functions of the program that it gives to the backend.
//!
//! # Why the sum is an upper bound
//!
//! `nested[f]` is how many calls of `f` may be active at the same time on one stack, in the program as it was given. The passes
//! keep that: inlining `f` into a caller takes activations of `f` away and leaves those of every other
//! function, and a recursion that becomes a loop has one. None copies a function so that a call of the copy comes on top of
//! one of the original. So in the finished code a group of functions that call each other takes at most
//! the sum of `nested[f] * frame(f)` over its members, whatever the order of the calls. Groups do not call back, so a
//! stack takes at most the largest such sum on a way through them.
//!
//! A `Par` may run a call of another thread while it waits. That call is a part of the one it waits
//! for (`x86par.rs`), so it is no deeper than that one would be here; what comes on top is the routine that runs a
//! record, which is counted with each function that waits.
//!
//! # Functions of C
//!
//! Nobody knows how much stack a function of C takes, or how often it calls back. So a function that calls one has no bound,
//! nor has one that calls it, and what C calls back is on top of that. A program that calls C leaves
//! `main` on the stack that the system gave it, which is the one that C counts on.
//!
//! A library for C has no `main`: what its functions take comes on top of whatever the caller has used of its own stack.
//!
//! # What it is used for
//!
//! If the need of all threads is known, each gets as much, and `main` gets a stack of its own if the
//! system gives it less. A program with a bound does not overflow its stack then. The guard page is below every stack
//! in any case: a bound that is wrong ends the program with a message, as a recursion without one does.

use crate::mir::{Fun, Inst, RtFn};
use crate::opt;
use crate::x86par::{self, Routine};
use crate::{a64par, x86mac, BackendError};
use vow_ir::{Expr, FuncId, ImportId, Program};

/// More than the routines of the runtime push, in all that call each other, before one of them touches the stack for the last time
/// (`probe` in `a64par.rs` and `x86par.rs`), or without that. The largest things are a set of 1024 bytes, for the processors, and the text that `Hold`
/// writes at the end of the program, with less than 512 bytes beside it.
pub(crate) const PUSHED: u64 = 2 << 10;
const _: () = assert!(vow_ir::HOLD_TEXT as u64 + 512 <= PUSHED);
/// What the runtime takes below a function that calls it. A routine that takes a lock first touches the stack `ROOM` bytes further
/// down, whatever it needs itself, so a stack has to have these, too, below all that was pushed before.
pub(crate) const ROUTINES_X86: u64 = x86par::ROOM as u64 + PUSHED;
pub(crate) const ROUTINES_ARM64: u64 = a64par::ROOM as u64 + PUSHED;
/// On macOS, and in a library for C, they call functions of the system. (On Windows, too: `needs` in `x86win.rs`.)
pub(crate) const ROUTINES_SYSTEM: u64 = 64 << 10;
const _: () = assert!(ROUTINES_SYSTEM >= 2 * (a64par::ROOM as u64 + PUSHED) && x86mac::PROBE as i64 <= a64par::ROOM);

/// The most that a stack is made for. A program that may need more gets the usual one.
pub(crate) const MOST_MAIN: u64 = 64 << 30;
pub(crate) const MOST_THREAD: u64 = 1 << 30;
/// What the system gives to `main` in any case: a program that needs no more does not ask how much it is.
const ALWAYS: u64 = 64 << 10;
const PAGE: u64 = 16 << 10;
/// A stack that usually is not the reason why a thread does not start.
const LARGE: u64 = 1 << 20;

/// An executable, and how much stack it needs.
pub(crate) type Native = (Vec<u8>, StackUse);

/// [`Options::nested`](crate::Options::nested), for an emitter: `origin` has the number that each of its functions had.
pub(crate) struct Nested<'a> {
    pub(crate) origin: Vec<u32>,
    pub(crate) by: &'a [u64],
    /// The bytes of the stack that `main` gets if the system gives it less; 0: no code for that.
    pub(crate) main: u64,
}

impl Nested<'_> {
    /// What `emit` makes. How much `main` needs is known when all code is there. Few programs need so much that they have to look whether they have it, so
    /// the code for that is not in the others: `emit` runs again for those that do.
    pub(crate) fn emit(self, emit: impl Fn(&Nested) -> Result<Native, BackendError>) -> Result<Native, BackendError> {
        let made = emit(&self)?;
        match made.1.for_main() {
            0 => Ok(made),
            main => emit(&Nested { main, ..self }),
        }
    }

    pub(crate) fn need(&self, frames: &Frames, program: &Program, routines: u64) -> StackUse {
        let mut need = StackUse::of(frames, program.main, &self.origin, self.by, routines);
        if program.calls_c() {
            need.leave_main(self.origin.get(program.main.0 as usize).map(|f| FuncId(*f)));
        }
        need
    }
}

/// What an emitter knows about one function when its code is there.
#[derive(Clone, Debug, Default)]
pub(crate) struct Made {
    /// The bytes from the stack pointer of the caller to that of this function, with the return address.
    frame: u64,
    calls: Vec<u32>,
    /// It may run the call of another thread while it waits.
    waits: bool,
    /// It calls a function of C.
    calls_c: bool,
}

/// What an emitter knows about all functions. The one behind those of the program runs the calls of
/// other threads, if there are any.
pub(crate) struct Frames {
    made: Vec<Option<Made>>,
    /// The bytes that the routines for vector loops take at most.
    pub(crate) kernels: u64,
    /// In the graph, a call of the function `first_stub + k` is one of the import `k`, a function of C (`foreign.rs`).
    first_stub: usize,
    /// For each import whether nobody knows how much stack it takes.
    unknown: Vec<bool>,
}

impl Frames {
    pub(crate) fn new(program: &Program, first_stub: usize) -> Frames {
        let unknown = program.imports.iter().map(crate::foreign::takes_any_stack).collect();
        Frames { made: vec![None; program.funcs.len() + 1], kernels: 0, first_stub, unknown }
    }

    /// For a test of `count` functions that call only each other.
    #[cfg(all(test, any(debug_assertions, all(target_os = "linux", target_arch = "x86_64"))))]
    pub(crate) fn of(count: usize) -> Frames {
        Frames { made: vec![None; count + 1], kernels: 0, first_stub: count + 1, unknown: Vec::new() }
    }

    /// Function `index` has this frame and the calls of `f`. One with two versions is added twice.
    pub(crate) fn add(&mut self, index: usize, frame: u64, f: &Fun) {
        let more = self.made(frame, f);
        self.join(index, more);
    }

    /// What [`Frames::add`] adds, for who makes the code of several functions at a time.
    pub(crate) fn made(&self, frame: u64, f: &Fun) -> Made {
        let mut made = Made { frame, ..Made::default() };
        crate::middle::call_sites(f, |g| match (g as usize).checked_sub(self.first_stub) {
            None => made.calls.push(g),
            Some(k) => made.calls_c |= self.unknown[k],
        });
        let insts = || f.blocks.iter().flat_map(|b| &b.insts);
        made.waits |= insts().any(|i| matches!(i, Inst::Rt { f: RtFn::Thread(Routine::Await), .. }));
        made
    }

    /// Function `index` has what `more` says, too.
    pub(crate) fn join(&mut self, index: usize, more: Made) {
        let made = self.made[index].get_or_insert_with(Made::default);
        made.frame = made.frame.max(more.frame);
        made.calls.extend(more.calls);
        made.calls_c |= more.calls_c;
        made.waits |= more.waits;
    }

    /// The same for the emitter that works on the IR.
    pub(crate) fn add_plain(&mut self, index: usize, frame: u64, program: &Program) {
        let mut made = Made { frame, ..Made::default() };
        if let Some(f) = program.funcs.get(index) {
            calls(&f.body, FuncId(index as u32), &mut |c| match c {
                Called::Here(g) => made.calls.push(g.0),
                Called::Beside(g) => {
                    made.calls.push(g.0);
                    made.waits = true;
                }
                Called::Thread(_) => {}
                Called::Import(k) => made.calls_c |= self.unknown[k.0 as usize],
            });
        }
        self.made[index] = Some(made);
    }

    /// The function that runs the calls of other threads calls all of these.
    pub(crate) fn add_run(&mut self, frame: u64, targets: &[FuncId]) {
        let calls = targets.iter().map(|f| f.0).collect();
        let last = self.made.len() - 1;
        self.made[last] = Some(Made { frame, calls, ..Made::default() });
    }
}

/// How a function is called by another one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Called {
    /// On top of the caller.
    Here(FuncId),
    /// As one of a `Par`: on top of the caller, or by another thread.
    Beside(FuncId),
    /// By a thread of its own.
    Thread(FuncId),
    /// A function of the host or of C.
    Import(ImportId),
}

/// Every call in the body `e` of `me`, but those that are loops: of `me` in tail position.
pub fn calls(e: &Expr, me: FuncId, found: &mut dyn FnMut(Called)) {
    fn walk(e: &Expr, tail: bool, me: FuncId, found: &mut dyn FnMut(Called)) {
        // A chain of `Let`s may be long.
        let mut e = e;
        while let Expr::Let { val, body, .. } = e {
            walk(val, false, me, found);
            e = body;
        }
        match e {
            Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) | Expr::Let { .. } => {}
            Expr::Call { func, args } => {
                args.iter().for_each(|a| walk(a, false, me, found));
                if !tail || *func != me {
                    found(Called::Here(*func));
                }
            }
            Expr::Spawn { func, args } => {
                args.iter().for_each(|a| walk(a, false, me, found));
                found(Called::Thread(*func));
            }
            Expr::CallImport { import, args } => {
                args.iter().for_each(|a| walk(a, false, me, found));
                found(Called::Import(*import));
            }
            Expr::Prim { args, .. } | Expr::Ctor { args, .. } => {
                args.iter().for_each(|a| walk(a, false, me, found));
            }
            Expr::If { cond, then, els, .. } => {
                walk(cond, false, me, found);
                walk(then, tail, me, found);
                walk(els, tail, me, found);
            }
            Expr::Match { scrut, arms, .. } => {
                walk(scrut, false, me, found);
                arms.iter().for_each(|a| walk(&a.body, tail, me, found));
            }
            Expr::Par { calls, body } => {
                calls.iter().flat_map(|c| &c.args).for_each(|a| walk(a, false, me, found));
                calls.iter().for_each(|c| found(Called::Beside(c.func)));
                walk(body, tail, me, found);
            }
        }
    }
    walk(e, true, me, found);
}

/// The functions that call each other, by `succ`, which has for each the ones it calls: groups with callees first. One that is
/// in no circle is a group of its own.
pub fn circles(succ: &[Vec<u32>]) -> Vec<Vec<usize>> {
    opt::sccs(succ)
}

/// What one function of the finished program takes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    /// Its number in the program that was given; `None` for the one that runs the calls of other threads.
    pub func: Option<FuncId>,
    /// The bytes of one activation, with the return address.
    pub bytes: u64,
    /// The bytes from its caller on, for all that it calls; `None`: no bound is known.
    pub need: Option<u64>,
    /// Which function that it calls needs the most.
    pub next: Option<FuncId>,
    /// The functions that call each other with this one, if they do, by their numbers in the program that was given.
    pub circle: Vec<FuncId>,
    /// It calls a function of C, which may take any amount.
    pub calls_c: bool,
}

/// How much stack a finished program needs.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StackUse {
    /// For `main`; `None`: no bound is known.
    pub main: Option<u64>,
    /// For any thread that the program starts, if it starts one.
    pub threads: Option<Option<u64>>,
    /// What the runtime may take on top of the need of a frame.
    pub runtime: u64,
    /// The functions that are left, in no particular order.
    pub frames: Vec<Frame>,
    /// How many functions were too large to be compared with what they were before the passes ([`crate::Options::validate`]). It has nothing to do with the
    /// stack, and is here since whoever keeps the code has to know it, also without [`crate::Options::counts`].
    pub not_compared: usize,
}

impl StackUse {
    /// `origin`: the number that each function had in the program that was given. `routines`: what the runtime takes.
    pub(crate) fn of(frames: &Frames, main: FuncId, origin: &[u32], nested: &[u64], routines: u64) -> StackUse {
        let n = frames.made.len();
        let nobody = Made::default();
        let made = |i: usize| frames.made[i].as_ref().unwrap_or(&nobody);
        let succ: Vec<Vec<u32>> = (0..n).map(|i| made(i).calls.clone()).collect();
        let origins = |i: usize| origin.get(i).map(|f| FuncId(*f));
        // Whatever is not in the program that was given is in no circle.
        let nested = |i: usize| origin.get(i).and_then(|f| nested.get(*f as usize)).copied().filter(|n| *n > 0);
        let runs = made(n - 1).frame;
        let cost = |i: usize| made(i).frame + if made(i).waits { runs + routines } else { 0 };
        let mut out: Vec<Option<Frame>> = vec![None; n];
        // Callees come first.
        for group in opt::sccs(&succ) {
            let circle = group.len() > 1 || succ[group[0]].contains(&(group[0] as u32));
            let own = match circle {
                _ if group.iter().any(|&i| made(i).calls_c) => None,
                false => Some(cost(group[0])),
                true => group.iter().try_fold(0u64, |sum, &i| sum.checked_add(cost(i).checked_mul(nested(i)?)?)),
            };
            let need = |i: usize| out[i].as_ref().map_or(Some(0), |f| f.need);
            let outside = group.iter().flat_map(|&i| &succ[i]).map(|g| *g as usize).filter(|g| !group.contains(g));
            // One without a bound counts as the largest.
            let most = outside.max_by_key(|&g| need(g).map_or((1, 0), |b| (0, b)));
            let below = most.map_or(Some(0), need);
            let total = own.and_then(|o| o.checked_add(below?));
            let numbers: Vec<FuncId> = if circle { group.iter().filter_map(|&i| origins(i)).collect() } else { Vec::new() };
            // The way ends at a call of C, unless something below has no bound for another reason.
            let next = most.filter(|&g| own.is_some() || circle || need(g).is_none()).and_then(origins);
            for &i in &group {
                out[i] = Some(Frame {
                    func: origins(i),
                    bytes: made(i).frame,
                    need: total,
                    next,
                    circle: numbers.clone(),
                    calls_c: made(i).calls_c,
                });
            }
        }
        let runtime = routines + frames.kernels;
        let with = |i: usize| out[i].as_ref().and_then(|f| f.need).and_then(|b| b.checked_add(runtime));
        let threads = frames.made[n - 1].is_some().then(|| with(n - 1));
        let main = with(main.0 as usize);
        let frames = out.into_iter().enumerate().filter(|(i, _)| frames.made[*i].is_some()).filter_map(|(_, f)| f).collect();
        StackUse { main, threads, runtime, frames, not_compared: 0 }
    }

    /// The stack of `main` stays the one that the system gave it: the program calls C, also if none of its code that is left does.
    fn leave_main(&mut self, main: Option<FuncId>) {
        if self.main.take().is_some() {
            for f in self.frames.iter_mut().filter(|f| f.func == main) {
                (f.need, f.next, f.calls_c) = (None, None, true);
            }
        }
    }

    /// The bytes that a function needs which C calls, `func` in the program that was given; `None`: no bound is known.
    pub fn of_entry(&self, func: FuncId) -> Option<u64> {
        self.frames.iter().find(|f| f.func == Some(func))?.need?.checked_add(self.runtime)
    }

    /// The bytes that the stack of `main` has to have, a number of whole pages; 0: as many as there are, because nobody knows or
    /// because any stack has them.
    pub(crate) fn for_main(&self) -> u64 {
        self.main.map(whole).filter(|b| (ALWAYS + 1..=MOST_MAIN).contains(b)).unwrap_or(0)
    }

    /// The same for the other threads; 0: as many as for the first one.
    pub(crate) fn for_threads(&self) -> u64 {
        self.threads.flatten().map(whole).filter(|b| *b <= MOST_THREAD).unwrap_or(0)
    }

    /// What the code reads: [`StackUse::for_threads`], and the length and the text of what a program says that cannot start one.
    /// Nobody gets a smaller stack than was promised, so a large one is named: it may be the reason.
    pub(crate) fn for_the_code(&self) -> Vec<u8> {
        let size = self.for_threads();
        let text = match size {
            0..=LARGE => "cannot start a thread\n".to_string(),
            _ => format!("cannot start a thread with a stack of {size} bytes\n"),
        };
        [&size.to_le_bytes()[..], &(text.len() as u64).to_le_bytes(), text.as_bytes()].concat()
    }
}

fn whole(bytes: u64) -> u64 {
    bytes.saturating_add(PAGE - 1) & !(PAGE - 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn frames(of: &[(u64, &[u32])]) -> Frames {
        let made = |(frame, calls): &(u64, &[u32])| Some(Made { frame: *frame, calls: calls.to_vec(), ..Made::default() });
        let mut made: Vec<Option<Made>> = of.iter().map(made).collect();
        // Nothing runs the calls of other threads.
        made.push(None);
        Frames { made, kernels: 0, first_stub: usize::MAX, unknown: Vec::new() }
    }

    fn need(of: &[(u64, &[u32])], nested: &[u64]) -> Option<u64> {
        let origin: Vec<u32> = (0..of.len() as u32).collect();
        StackUse::of(&frames(of), FuncId(0), &origin, nested, 1000).main
    }

    #[test]
    fn the_deepest_way_counts() {
        assert_eq!(need(&[(16, &[1, 2]), (100, &[3]), (200, &[]), (150, &[])], &[]), Some(1000 + 16 + 100 + 150));
    }

    #[test]
    fn a_circle_needs_to_be_told_how_deep_it_goes() {
        let program: &[(u64, &[u32])] = &[(16, &[1]), (100, &[1, 2]), (50, &[])];
        assert_eq!(need(program, &[]), None);
        assert_eq!(need(program, &[1, 0, 1]), None);
        assert_eq!(need(program, &[1, 11, 1]), Some(1000 + 16 + 1100 + 50));
        let two: &[(u64, &[u32])] = &[(16, &[1]), (100, &[2]), (50, &[1, 3]), (7, &[])];
        assert_eq!(need(two, &[1, 5, 0, 1]), None);
        assert_eq!(need(two, &[1, 5, 6, 1]), Some(1000 + 16 + 500 + 300 + 7));
        // A number that does not fit is no bound.
        assert_eq!(need(program, &[1, u64::MAX, 1]), None);
    }

    #[test]
    fn a_circle_that_is_not_reached_does_not_count() {
        assert_eq!(need(&[(16, &[]), (100, &[1])], &[]), Some(1016));
    }

    #[test]
    fn what_calls_c_has_no_bound() {
        // main calls 1 and 3; 1 calls C.
        let mut f = frames(&[(16, &[1, 3]), (100, &[2]), (5000, &[]), (7, &[])]);
        f.made[1].as_mut().unwrap().calls_c = true;
        let s = StackUse::of(&f, FuncId(0), &[0, 1, 2, 3], &[], 1000);
        assert_eq!((s.main, s.for_main()), (None, 0));
        assert_eq!((s.of_entry(FuncId(1)), s.of_entry(FuncId(3))), (None, Some(1007)));
        let frame = |i: u32| s.frames.iter().find(|f| f.func == Some(FuncId(i))).unwrap();
        assert_eq!((frame(0).next, frame(0).calls_c), (Some(FuncId(1)), false));
        assert_eq!((frame(1).next, frame(1).calls_c), (None, true));
    }

    /// While a function waits for a `Par`, the one behind all others may run a call of another thread on top of it.
    #[test]
    fn who_waits_needs_room_for_the_call_of_another_thread() {
        let mut f = frames(&[(16, &[1]), (100, &[])]);
        f.made[2] = Some(Made { frame: 48, calls: vec![1], ..Made::default() });
        let need = |f: &Frames| StackUse::of(f, FuncId(0), &[0, 1], &[], 1000);
        assert_eq!(need(&f).main, Some(1000 + 16 + 100));
        f.made[0].as_mut().unwrap().waits = true;
        assert_eq!(need(&f).main, Some(1000 + 16 + (48 + 1000) + 100));
    }

    #[test]
    fn a_thread_starts_in_the_function_that_runs_calls() {
        let mut f = frames(&[(16, &[]), (100, &[])]);
        assert_eq!(StackUse::of(&f, FuncId(0), &[0, 1], &[], 1000).threads, None);
        f.made[2] = Some(Made { frame: 48, calls: vec![1], ..Made::default() });
        assert_eq!(StackUse::of(&f, FuncId(0), &[0, 1], &[], 1000).threads, Some(Some(1000 + 48 + 100)));
    }

    #[test]
    fn the_routines_for_vectors_count_everywhere() {
        let mut f = frames(&[(16, &[]), (100, &[])]);
        f.made[2] = Some(Made { frame: 48, calls: vec![1], ..Made::default() });
        f.kernels = 700;
        let s = StackUse::of(&f, FuncId(0), &[0, 1], &[], 1000);
        assert_eq!((s.main, s.threads, s.of_entry(FuncId(1))), (Some(1716), Some(Some(1848)), Some(1800)));
    }

    #[test]
    fn a_program_that_cannot_start_a_thread_names_a_large_stack() {
        let said = |threads| {
            let code = StackUse { threads, ..StackUse::default() }.for_the_code();
            let word = |at: usize| u64::from_le_bytes(code[at..at + 8].try_into().unwrap());
            assert_eq!(word(8) as usize, code.len() - 16);
            (word(0), String::from_utf8(code[16..].to_vec()).unwrap())
        };
        assert_eq!(said(Some(None)), (0, "cannot start a thread\n".into()));
        assert_eq!(said(Some(Some(5000))), (PAGE, "cannot start a thread\n".into()));
        assert_eq!(said(Some(Some(3 << 20))), (3 << 20, "cannot start a thread with a stack of 3145728 bytes\n".into()));
    }

    #[test]
    fn functions_keep_the_number_they_were_given() {
        // Function 1 of the program is gone.
        let f = frames(&[(16, &[1]), (100, &[1])]);
        let s = StackUse::of(&f, FuncId(0), &[0, 2], &[1, 0, 3], 0);
        assert_eq!(s.main, Some(316));
        assert_eq!(s.frames[1].func, Some(FuncId(2)));
        assert_eq!(s.frames[1].circle, [FuncId(2)]);
        assert_eq!((s.for_main(), s.for_threads()), (0, 0));
        let large = StackUse { main: Some(ALWAYS + 1), ..s };
        assert_eq!(large.for_main(), ALWAYS + PAGE);
    }
}
