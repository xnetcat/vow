//! The reference interpreter: a direct reading of the semantics in `vow-ir`.
//!
//! It works on structured values, independent of the flattened layout the emitters use,
//! so that comparing it with them tests the layout too. Self tail calls are run by a loop
//! in [`Interp::call`] rather than by recursion, matching the emitters' guarantee.
//!
//! The linear memory is a byte vector that starts as the program's data says, 0 elsewhere, and
//! every access is bounds-checked: the IR promises in-bounds accesses, so a violation is
//! reported as a runtime error. `MemGrow` grows it byte-exactly up to a configurable
//! maximum, beyond which it yields -1. Output from `PrintI64` and
//! `PrintBytes` is collected, in order, as bytes. `Sys` acts on a [`World`] in memory.
//!
//! Only programs that passed `validate` reach this module. Running out of fuel, nesting
//! calls too deep for the interpreter, dividing by zero and accessing memory out of
//! bounds (which the IR contract rules out) are reported as errors.

use crate::heapwatch::{Act, Watch};
use crate::schedule::{self, Acts, Op, Places, Plan, What};
use crate::simd::meaning::{self, Half, Num};
use crate::threads::{Shared, Stop, Threads, Turn};
use crate::{check, float, on_big_stack, BackendError, World, STACK_BYTES};
use std::rc::Rc;
use std::sync::{Mutex, PoisonError};
use std::thread::Scope;
use std::time::Instant;
use vow_ir::{
    Expr, Extent, Func, FuncId, ImportId, ParCall, PrimOp, Program, Simd, SimdOp, SysArg, SysOp, Ty, CONSTANTS, MAX_SYS_ARGS, SECRET_WORDS,
};

/// Bounds the interpreter's own recursion (one level per nested expression or call).
/// The caller runs it on a thread with `STACK_BYTES` of stack, enough for this many.
pub(crate) const MAX_EVAL_DEPTH: u32 = 100_000;

/// The default largest size of the interpreter's memory: 1 GiB.
pub const DEFAULT_MAX_MEMORY: i64 = 1 << 30;

/// How a run (of `main` or of an export) ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exit {
    /// The function returned this value: an `I64` as is, a `Bool` as 0 or 1, `Unit` as 0
    /// (the values a WebAssembly host sees), and an `F64` as its bits, canonical for a NaN.
    Return(i64),
    /// The program executed `Abort(code)`.
    Abort(i64),
}

impl Exit {
    /// The value returned or the abort code.
    pub fn code(self) -> i64 {
        match self {
            Exit::Return(n) | Exit::Abort(n) => n,
        }
    }

    /// The exit status a Linux process ending this way has: the low eight bits.
    pub fn status(self) -> i32 {
        (self.code() & 0xFF) as i32
    }
}

/// The outcome of [`interpret`]: everything written to standard output, and how `main`
/// ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Run {
    pub output: Vec<u8>,
    pub exit: Exit,
}

/// One call of a host import, given to the host function installed with
/// [`Interpreter::set_host`].
pub struct HostCall<'a> {
    pub import: ImportId,
    pub module: &'a str,
    pub name: &'a str,
    /// The arguments as a WebAssembly host sees them: `Bool` as 0 or 1. An `F64` is given as
    /// its bits, canonical for a NaN.
    pub args: &'a [i64],
    /// The program's linear memory, as the exported `memory` is in WebAssembly.
    pub memory: &'a mut [u8],
    /// The run's standard output, for a host that prints: what it appends appears after
    /// everything the program printed before the call.
    pub output: &'a mut Vec<u8>,
}

/// A host function: returns the import's result (`Bool`: any non-zero value is true, as
/// in the Wasm module; `F64`: its bits; `Unit`: ignored), or an error message that ends the
/// run.
type HostFn<'h> = Box<dyn FnMut(HostCall<'_>) -> Result<i64, String> + Send + 'h>;

/// Runs `main` with at most `fuel` calls (tail calls included), so that tests cannot
/// hang. Fails if the program calls a host import; use [`Interpreter`] to provide them.
pub fn interpret(program: &Program, fuel: u64) -> Result<Run, BackendError> {
    let mut interpreter = Interpreter::new(program)?;
    interpreter.set_fuel(fuel);
    let exit = interpreter.run_main()?;
    Ok(Run { output: interpreter.take_output(), exit })
}

/// A program that was validated, for more than one [`Interpreter`].
pub struct ValidProgram {
    program: Program,
    spawns: bool,
}

impl ValidProgram {
    pub fn new(program: Program) -> Result<ValidProgram, BackendError> {
        let uses = on_big_stack(|| check::validate(&program).map(|v| v.uses))?;
        Ok(ValidProgram { program, spawns: uses.spawn })
    }

    pub fn program(&self) -> &Program {
        &self.program
    }
}

/// A program instance for the reference semantics, keeping its memory and output across
/// calls, as a WebAssembly instance does.
pub struct Interpreter<'p, 'h> {
    program: &'p Program,
    /// Whether the program can start a thread.
    spawns: bool,
    state: State<'h>,
}

type StopFn<'h> = Box<dyn FnMut() -> bool + Send + 'h>;

/// So many steps come between two questions whether to give up: a few milliseconds.
const STEPS_BETWEEN: u64 = 1 << 16;
/// The bytes that are filled or added to the memory in one step.
const BYTES_IN_A_STEP: u64 = 256;

pub(crate) struct State<'h> {
    fuel: u64,
    /// What is left of `set_steps`.
    steps: u64,
    /// Asked now and then whether to give up.
    stop: Option<StopFn<'h>>,
    stopped: bool,
    /// When the program is to end, which is looked at now and then.
    until: Option<Instant>,
    max_memory: i64,
    pub(crate) memory: Vec<u8>,
    output: Vec<u8>,
    pub(crate) threads: Threads,
    /// How the program ended, when a thread other than `main` ended it.
    ended: Option<Result<i64, BackendError>>,
    host: Option<HostFn<'h>>,
    world: World,
    /// Set once the program aborted; it then accepts no more calls.
    aborted: Option<i64>,
    /// For each function how many of its calls are active, and how many were at most, if somebody asked.
    active: Option<Vec<(u64, u64)>>,
    secret: [i64; SECRET_WORDS as usize],
    /// Set by [`Interpreter::watch_heap`].
    watch: Option<Box<Watch>>,
}

/// The secret of an interpreter that was given no other: the first digits of pi.
pub const DEFAULT_SECRET: [i64; SECRET_WORDS as usize] =
    [0x243f_6a88_85a3_08d3, 0x1319_8a2e_0370_7344, -0x5bf6_c7dd_d660_ce30, 0x082e_fa98_ec4e_6c89, 0x4528_21e6_38d0_1377];

/// The memory of a valid program at its start.
fn initial_memory(program: &Program) -> Vec<u8> {
    let mut memory = vec![0; program.initial_memory() as usize];
    for (at, bytes) in &program.data {
        memory[*at as usize..][..bytes.len()].copy_from_slice(bytes);
    }
    memory
}

impl State<'_> {
    /// Takes `n` steps of those that are left.
    fn step(&mut self, n: u64) -> Result<(), BackendError> {
        let before = self.steps;
        self.steps = before.saturating_sub(n);
        if self.steps == 0 {
            return Err(BackendError::runtime("out of steps"));
        }
        if before / STEPS_BETWEEN != self.steps / STEPS_BETWEEN && self.stop.as_mut().is_some_and(|s| s()) {
            self.stopped = true;
            return Err(BackendError::runtime("asked to stop"));
        }
        Ok(())
    }

    pub(crate) fn world_mut(&mut self) -> &mut World {
        &mut self.world
    }

    pub(crate) fn threads_and_world(&mut self) -> (&mut Threads, &mut World) {
        (&mut self.threads, &mut self.world)
    }
}

impl<'p, 'h> Interpreter<'p, 'h> {
    /// Validates `program` (target independently) and creates an instance with fresh
    /// memory, unlimited fuel and the default maximum memory.
    pub fn new(program: &'p Program) -> Result<Self, BackendError> {
        let uses = on_big_stack(|| check::validate(program).map(|v| v.uses))?;
        Ok(Interpreter::valid(program, uses.spawn))
    }

    /// [`Interpreter::new`] for a program that was validated before.
    pub fn of(program: &'p ValidProgram) -> Self {
        Interpreter::valid(&program.program, program.spawns)
    }

    /// [`Interpreter::new`] for a program that is known to be valid.
    fn valid(program: &'p Program, spawns: bool) -> Self {
        Interpreter {
            program,
            spawns,
            state: State {
                fuel: u64::MAX,
                steps: u64::MAX,
                stop: None,
                stopped: false,
                until: None,
                max_memory: DEFAULT_MAX_MEMORY,
                memory: initial_memory(program),
                output: Vec::new(),
                threads: Threads::default(),
                ended: None,
                host: None,
                world: World::new(),
                aborted: None,
                active: None,
                secret: DEFAULT_SECRET,
                watch: None,
            },
        }
    }

    /// Bounds the number of calls (tail calls included) from now on.
    pub fn set_fuel(&mut self, fuel: u64) {
        self.state.fuel = fuel;
    }

    /// The calls that are left of what `set_fuel` gave, which measures the work done.
    pub fn fuel(&self) -> u64 {
        self.state.fuel
    }

    /// Counts from now on how many calls of each function are active at once, for [`Interpreter::deepest`].
    pub fn count_active(&mut self) {
        self.state.active = Some(vec![(0, 0); self.program.funcs.len()]);
    }

    /// The most calls of each function that were active at once, those of all threads together.
    pub fn deepest(&self) -> Vec<u64> {
        self.state.active.iter().flatten().map(|a| a.1).collect()
    }

    /// Bounds the work from now on. Every call, every round of a loop and every primitive operation is a step, so copying costs what
    /// it takes; filling memory and making it larger costs a step for each [`BYTES_IN_A_STEP`] bytes.
    pub fn set_steps(&mut self, steps: u64) {
        self.state.steps = steps;
    }

    /// The steps that are left of what `set_steps` gave.
    pub fn steps(&self) -> u64 {
        self.state.steps
    }

    /// Ends a run with an error soon after `stop` gives true.
    pub fn stop_when(&mut self, stop: impl FnMut() -> bool + Send + 'h) {
        self.state.stop = Some(Box::new(stop));
    }

    /// Whether `stop_when` ended a run.
    pub fn was_stopped(&self) -> bool {
        self.state.stopped
    }

    /// Lets threads that `Spawn` started run in an order that `seed` decides, interrupting
    /// one another at any memory access. With 0, the default, a thread runs until it waits.
    pub fn set_schedule(&mut self, seed: u64) {
        self.state.threads.seed = seed;
    }

    /// The secret of the process (`PrimOp::Secret`), which is always the same without this.
    pub fn set_secret(&mut self, words: [i64; SECRET_WORDS as usize]) {
        self.state.secret = words;
    }

    /// The size in bytes beyond which `MemGrow` yields -1. Default [`DEFAULT_MAX_MEMORY`].
    pub fn set_max_memory(&mut self, bytes: i64) {
        self.state.max_memory = bytes;
    }

    /// Ends a run with an error when the program touches memory that is not allocated or frees what is not (see
    /// `heapwatch.rs`). A program that starts threads is not watched.
    pub fn watch_heap(&mut self) {
        self.state.watch = (!self.spawns).then(Box::default);
    }

    /// With [`Interpreter::watch_heap`], the number of blocks that are allocated now.
    pub fn live_blocks(&self) -> Option<usize> {
        self.state.watch.as_ref().map(|w| w.count())
    }

    /// Installs the implementation of the program's host imports.
    pub fn set_host(&mut self, host: impl FnMut(HostCall<'_>) -> Result<i64, String> + Send + 'h) {
        self.state.host = Some(Box::new(host));
    }

    /// The world the program's `Sys` operations act on.
    pub fn world(&self) -> &World {
        &self.state.world
    }

    /// The world, to set it up.
    pub fn world_mut(&mut self) -> &mut World {
        &mut self.state.world
    }

    /// Runs `main`.
    pub fn run_main(&mut self) -> Result<Exit, BackendError> {
        self.run(self.program.main, Vec::new())
    }

    /// Calls the export named `name` with `args`, as a WebAssembly host calls an exported
    /// function. Any non-zero value for a `Bool` parameter is true; an `F64` is given as its
    /// bits.
    pub fn call_export(&mut self, name: &str, args: &[i64]) -> Result<Exit, BackendError> {
        let export = self
            .program
            .exports
            .iter()
            .find(|e| e.name == name)
            .ok_or_else(|| BackendError::runtime(format!("the program has no export named {:?}", name)))?;
        let func = &self.program.funcs[export.func.0 as usize];
        let params = &func.locals[..func.params as usize];
        if args.len() != params.len() {
            return Err(BackendError::runtime(format!("export {} takes {} arguments, given {}", name, params.len(), args.len())));
        }
        self.run(export.func, args.to_vec())
    }

    /// Everything the program has written to standard output so far.
    pub fn output(&self) -> &[u8] {
        &self.state.output
    }

    /// Takes the output written so far, leaving it empty.
    pub fn take_output(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.state.output)
    }

    /// The program's linear memory.
    pub fn memory(&self) -> &[u8] {
        &self.state.memory
    }

    /// The same, for a host that writes to it between calls, as it may in WebAssembly.
    pub fn memory_mut(&mut self) -> &mut [u8] {
        &mut self.state.memory
    }

    /// Calls `fid` with `args` (scalars, as a host passes them; `validate` restricted the
    /// parameters of `main` and of exports to `I64`, `F64` and `Bool`). A `Bool` is
    /// `arg != 0`, an `F64` has the bits `arg`.
    fn run(&mut self, fid: FuncId, args: Vec<i64>) -> Result<Exit, BackendError> {
        if let Some(code) = self.state.aborted {
            return Err(BackendError::runtime(format!("the program has ended (Abort({}))", code)));
        }
        let program = self.program;
        let spawns = self.spawns;
        let state = &mut self.state;
        let exit = on_big_stack(move || {
            let func = &program.funcs[fid.0 as usize];
            let args = args
                .iter()
                .zip(&func.locals)
                .map(|(&a, ty)| match ty {
                    Ty::Bool => Value::Bool(a != 0),
                    Ty::F64 => Value::float(a as u64),
                    _ => Value::Int(a),
                })
                .collect();
            if spawns {
                return run_with_threads(program, None, state, fid, args);
            }
            let mut interp = Interp::new(program, None, Turn::Alone(state), None);
            outcome(interp.call(fid, args)).unwrap_or_else(|| Err(bug("a thread that ended")))
        })?;
        if let Exit::Abort(code) = exit {
            self.state.aborted = Some(code);
        }
        Ok(exit)
    }
}

/// Runs a valid program whose threads do what `plan` says: how it ended, what it printed, and the plan.
pub(crate) fn run_planned(
    program: &Program,
    acts: &Acts,
    plan: Plan,
    limits: &schedule::Limits,
) -> (Result<Exit, BackendError>, Vec<u8>, Plan) {
    let mut it = Interpreter::valid(program, true);
    it.set_fuel(limits.fuel);
    it.state.until = Instant::now().checked_add(limits.time);
    it.set_max_memory(limits.memory);
    it.state.threads.plan = Some(Box::new(plan));
    it.state.world.stand_still();
    let state = &mut it.state;
    let exit = on_big_stack(move || run_with_threads(program, Some(acts), state, program.main, Vec::new()));
    let plan = it.state.threads.plan.take().expect("the plan of the run");
    (exit, it.take_output(), *plan)
}

/// How the program ended, when what a thread ran decides that.
fn outcome(r: R<Value>) -> Option<Result<Exit, BackendError>> {
    match r {
        Ok(v) => Some(host_value(&v).map(Exit::Return)),
        Err(Halt::Abort(code)) => Some(Ok(Exit::Abort(code))),
        Err(Halt::Error(e)) => Some(Err(e)),
        Err(Halt::Over) => None,
    }
}

/// Calls `fid` as `main` of a program that may start threads. `acts` belongs to a plan for them.
fn run_with_threads(
    program: &Program,
    acts: Option<&Acts>,
    state: &mut State,
    fid: FuncId,
    args: Vec<Value>,
) -> Result<Exit, BackendError> {
    let seed = state.threads.seed;
    let empty = State {
        fuel: 0,
        steps: 0,
        stop: None,
        stopped: false,
        until: None,
        max_memory: 0,
        memory: Vec::new(),
        output: Vec::new(),
        threads: Threads::default(),
        ended: None,
        host: None,
        world: World::new(),
        aborted: None,
        active: None,
        secret: state.secret,
        watch: None,
    };
    let mutex = Mutex::new(std::mem::replace(state, empty));
    let shared = Shared { state: &mutex };
    let main = std::thread::scope(|scope| {
        let mut interp = Interp::new(program, acts, Turn::main(shared), Some(scope));
        let mut r = outcome(interp.call(fid, args));
        if matches!(r, Some(Ok(Exit::Return(_)))) {
            r = match interp.state.close() {
                Ok(()) => r,
                Err(Stop::Over) => None,
                Err(Stop::Error(e)) => Some(Err(e)),
            };
        }
        interp.state.finish();
        r
    });
    *state = mutex.into_inner().unwrap_or_else(PoisonError::into_inner);
    let plan = state.threads.plan.take();
    state.threads = Threads::new(seed);
    state.threads.plan = plan;
    match (main, state.ended.take()) {
        (Some(r), _) => r,
        (None, Some(r)) => r.map(Exit::Abort),
        (None, None) => Err(bug("a program that ended without a result")),
    }
}

/// Runs `func` as the thread `me`.
fn run_thread<'s, 'p: 's, 'h>(
    program: &'p Program,
    acts: Option<&'p Acts>,
    scope: &'s Scope<'s, 'p>,
    shared: Shared<'s, 'h>,
    me: usize,
    func: FuncId,
    args: Vec<Sent>,
) where
    'h: 'p,
{
    let Some(state) = Turn::thread(shared, me) else { return };
    let args = args.into_iter().map(Sent::value).collect();
    let mut interp = Interp::new(program, acts, state, Some(scope));
    let end = match interp.call(func, args) {
        // Only a call of a `par let` has somebody who wants the result.
        Ok(v) => match interp.state.end(acts.map(|_| Sent::new(&v))) {
            Ok(()) | Err(Stop::Over) => return,
            Err(Stop::Error(e)) => {
                let mut s = shared.state.lock().unwrap_or_else(PoisonError::into_inner);
                s.ended.get_or_insert(Err(e));
                return shared.over(s);
            }
        },
        Err(Halt::Over) => return,
        Err(Halt::Abort(code)) => Ok(code),
        Err(Halt::Error(e)) => Err(e),
    };
    interp.state.ended.get_or_insert(end);
    interp.state.finish();
}

/// A value on its way to another thread.
pub(crate) enum Sent {
    Int(i64),
    Bool(bool),
    Unit,
    Float(u64),
    Data(u32, Vec<Sent>),
    Vector(Half),
    Wide([Half; 2]),
}

impl Sent {
    fn new(v: &Value) -> Sent {
        match v {
            Value::Int(n) => Sent::Int(*n),
            Value::Bool(b) => Sent::Bool(*b),
            Value::Unit => Sent::Unit,
            Value::Float(b) => Sent::Float(*b),
            Value::Data(c, fields) => Sent::Data(*c, fields.iter().map(Sent::new).collect()),
            Value::Vector(x) => Sent::Vector(*x),
            Value::Wide(x) => Sent::Wide(**x),
        }
    }

    fn value(self) -> Value {
        match self {
            Sent::Int(n) => Value::Int(n),
            Sent::Bool(b) => Value::Bool(b),
            Sent::Unit => Value::Unit,
            Sent::Float(b) => Value::Float(b),
            Sent::Data(c, fields) => Value::Data(c, fields.into_iter().map(Sent::value).collect()),
            Sent::Vector(x) => Value::Vector(x),
            Sent::Wide(x) => Value::Wide(Rc::new(x)),
        }
    }
}

/// A value as a host sees it. Only `I64`, `F64`, `Bool` and `Unit` cross the host interface.
fn host_value(v: &Value) -> Result<i64, BackendError> {
    match v {
        Value::Int(n) => Ok(*n),
        Value::Bool(b) => Ok(i64::from(*b)),
        Value::Unit => Ok(0),
        Value::Float(bits) => Ok(*bits as i64),
        Value::Data(..) | Value::Vector(_) | Value::Wide(_) => Err(bug("a data value or a vector crossing the host interface")),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Value {
    Int(i64),
    Bool(bool),
    Unit,
    /// A constructor number and its fields.
    Data(u32, Rc<[Value]>),
    /// An `F64` by its bits, canonical for a NaN: equal exactly when the value is the same.
    Float(u64),
    /// A `V128`, and the halves of a `V256`.
    Vector(Half),
    Wide(Rc<[Half; 2]>),
}

impl Value {
    /// The `F64` with these bits, whatever NaN they are.
    fn float(bits: u64) -> Value {
        Value::Float(float::bits(f64::from_bits(bits)))
    }
}

/// The result of an operation on vectors that does not touch the memory. `None`: there is no such
/// operation, or it has no such lane.
fn computed(simd: Simd, args: &[Value]) -> Option<Value> {
    let Simd { op, lanes, .. } = simd;
    let number = |v: &Value| match v {
        Value::Int(n) => Some(Num::Int(*n)),
        Value::Float(x) => Some(Num::Float(*x)),
        _ => None,
    };
    let value = |n: Num| match n {
        Num::Int(n) => Value::Int(n),
        Num::Float(x) => Value::Float(x),
    };
    let n = lanes.count() as usize;
    // Which half lane `k` is in, and which one of that it is.
    let place = |k: i64, halves: usize| usize::try_from(k).ok().filter(|k| *k < halves * n).map(|k| (k / n, k % n));
    let wide = |x: Half, y: Half| Value::Wide(Rc::new([x, y]));
    Some(match (op, args) {
        (SimdOp::Splat, [x]) => {
            let half = meaning::splat(lanes, number(x)?);
            if simd.wide {
                wide(half, half)
            } else {
                Value::Vector(half)
            }
        }
        (SimdOp::Get, [Value::Vector(x), Value::Int(k)]) => value(meaning::get(lanes, x, place(*k, 1)?.1)),
        (SimdOp::Get, [Value::Wide(x), Value::Int(k)]) => {
            let (half, k) = place(*k, 2)?;
            value(meaning::get(lanes, &x[half], k))
        }
        (SimdOp::Set, [Value::Vector(x), Value::Int(k), v]) => {
            let mut x = *x;
            meaning::set(lanes, &mut x, place(*k, 1)?.1, number(v)?);
            Value::Vector(x)
        }
        (SimdOp::Set, [Value::Wide(x), Value::Int(k), v]) => {
            let mut x = **x;
            let (half, k) = place(*k, 2)?;
            meaning::set(lanes, &mut x[half], k, number(v)?);
            wide(x[0], x[1])
        }
        (SimdOp::Bits, [Value::Vector(x)]) => Value::Int(meaning::bits(lanes, x)),
        (SimdOp::Bits, [Value::Wide(x)]) => Value::Int(meaning::bits(lanes, &x[0]) | meaning::bits(lanes, &x[1]) << n),
        (SimdOp::Low, [Value::Wide(x)]) => Value::Vector(x[0]),
        (SimdOp::High, [Value::Wide(x)]) => Value::Vector(x[1]),
        (SimdOp::Join, [Value::Vector(x), Value::Vector(y)]) => wide(*x, *y),
        (SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS, [Value::Vector(x), Value::Int(k)]) => Value::Vector(meaning::shift(op, lanes, x, *k)?),
        (SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS, [Value::Wide(x), Value::Int(k)]) => {
            wide(meaning::shift(op, lanes, &x[0], *k)?, meaning::shift(op, lanes, &x[1], *k)?)
        }
        (SimdOp::Select, [Value::Vector(m), Value::Vector(x), Value::Vector(y)]) => Value::Vector(meaning::select(lanes, m, x, y)),
        (SimdOp::Select, [Value::Wide(m), Value::Wide(x), Value::Wide(y)]) => {
            wide(meaning::select(lanes, &m[0], &x[0], &y[0]), meaning::select(lanes, &m[1], &x[1], &y[1]))
        }
        (_, [Value::Vector(x)]) => Value::Vector(meaning::unary(op, lanes, x)?),
        (_, [Value::Wide(x)]) => wide(meaning::unary(op, lanes, &x[0])?, meaning::unary(op, lanes, &x[1])?),
        (_, [Value::Vector(x), Value::Vector(y)]) => Value::Vector(meaning::binary(op, lanes, x, y)?),
        (_, [Value::Wide(x), Value::Wide(y)]) => wide(meaning::binary(op, lanes, &x[0], &y[0])?, meaning::binary(op, lanes, &x[1], &y[1])?),
        _ => return None,
    })
}

/// What evaluating an expression produced: a value, or a self tail call's arguments.
enum Flow {
    Value(Value),
    SelfTail(Vec<Value>),
}

/// Why evaluation stopped early.
enum Halt {
    Error(BackendError),
    /// `Abort(code)`: the program ends with this result.
    Abort(i64),
    /// Another thread ended the program.
    Over,
}

impl From<Stop> for Halt {
    fn from(s: Stop) -> Halt {
        match s {
            Stop::Over => Halt::Over,
            Stop::Error(e) => Halt::Error(e),
        }
    }
}

impl From<BackendError> for Halt {
    fn from(e: BackendError) -> Halt {
        Halt::Error(e)
    }
}

/// One thread of the program.
struct Interp<'p, 's, 'h> {
    program: &'p Program,
    state: Turn<'s, 'h>,
    /// Where new threads go, in a program that starts some.
    scope: Option<&'s Scope<'s, 'p>>,
    depth: u32,
    /// The word that belongs to this thread.
    own: i64,
    /// With a plan for the threads: which functions have something for it.
    acts: Option<&'p Acts>,
    /// The same: what each function that runs has announced last.
    announced: Vec<Announced>,
}

#[derive(Clone, Copy, Default)]
struct Announced {
    at: Option<u32>,
    op: Option<Op>,
}

type Env = [Option<Value>];

fn bug(what: &str) -> BackendError {
    BackendError::new(format!("interpreter reached an ill-typed state ({}); validate should have rejected the program", what))
}

type R<T> = Result<T, Halt>;

impl<'p, 's, 'h> Interp<'p, 's, 'h>
where
    'h: 'p,
{
    fn new(program: &'p Program, acts: Option<&'p Acts>, state: Turn<'s, 'h>, scope: Option<&'s Scope<'s, 'p>>) -> Self {
        Interp { program, state, scope, depth: 0, own: 0, acts, announced: Vec::new() }
    }

    fn burn_fuel(&mut self) -> Result<(), BackendError> {
        if self.state.fuel == 0 {
            return Err(BackendError::runtime("out of fuel"));
        }
        self.state.step(1)?;
        self.state.fuel -= 1;
        // The clock costs more than a call.
        if self.state.fuel.is_multiple_of(4096) && self.state.until.is_some_and(|u| Instant::now() >= u) {
            return Err(BackendError::runtime(schedule::OUT_OF_TIME));
        }
        Ok(())
    }

    fn call(&mut self, fid: FuncId, args: Vec<Value>) -> R<Value> {
        let f = fid.0 as usize;
        if let Some(a) = self.state.active.as_mut().map(|a| &mut a[f]) {
            *a = (a.0 + 1, a.1.max(a.0 + 1));
        }
        let r = self.call_announced(fid, args);
        if let Some(a) = self.state.active.as_mut().map(|a| &mut a[f]) {
            a.0 -= 1;
        }
        r
    }

    fn call_announced(&mut self, fid: FuncId, args: Vec<Value>) -> R<Value> {
        if self.state.watch.as_ref().is_some_and(|w| !w.inside) {
            if let Some(act) = Act::of(&self.program.funcs[fid.0 as usize].name) {
                return self.call_allocator(act, fid, args);
            }
        }
        if self.acts.is_none() {
            return self.call_here(fid, args);
        }
        self.announced.push(Announced::default());
        let r = self.call_here(fid, args);
        self.announced.pop();
        r
    }

    /// A call of a function of the allocator from the rest of the program, with a watch on the heap.
    fn call_allocator(&mut self, act: Act, fid: FuncId, args: Vec<Value>) -> R<Value> {
        let block = match args.first() {
            Some(Value::Int(p)) => *p,
            _ => 0,
        };
        let state = &mut *self.state;
        let Some(watch) = state.watch.as_mut() else { return self.call_here(fid, args) };
        if act == Act::Free {
            watch.free(block)?;
        }
        watch.inside = true;
        let result = self.call_here(fid, args)?;
        let state = &mut *self.state;
        if let Some(watch) = state.watch.as_mut() {
            watch.inside = false;
            match (act, &result) {
                (Act::New, Value::Int(p)) => watch.add(&state.memory, *p),
                (Act::Extend, Value::Bool(true)) => watch.add(&state.memory, block),
                _ => {}
            }
        }
        Ok(result)
    }

    fn call_here(&mut self, fid: FuncId, args: Vec<Value>) -> R<Value> {
        let func: &'p Func = &self.program.funcs[fid.0 as usize];
        let mut env: Vec<Option<Value>> = vec![None; func.locals.len()];
        let mut args = args;
        loop {
            self.burn_fuel()?;
            env.iter_mut().for_each(|slot| *slot = None);
            for (slot, arg) in env.iter_mut().zip(args) {
                *slot = Some(arg);
            }
            match self.eval(fid, &func.body, &mut env, true)? {
                Flow::Value(v) => return Ok(v),
                Flow::SelfTail(next) => args = next,
            }
        }
    }

    /// Evaluates `e` in a position that is not a tail position.
    fn value(&mut self, fid: FuncId, e: &Expr, env: &mut Env) -> R<Value> {
        match self.eval(fid, e, env, false)? {
            Flow::Value(v) => Ok(v),
            Flow::SelfTail(_) => Err(bug("tail call outside tail position").into()),
        }
    }

    fn int(&mut self, fid: FuncId, e: &Expr, env: &mut Env) -> R<i64> {
        match self.value(fid, e, env)? {
            Value::Int(n) => Ok(n),
            _ => Err(bug("expected an integer").into()),
        }
    }

    /// Evaluates `e` in function `fid`. When `tail` holds, a call to `fid` itself returns
    /// its arguments instead of recursing.
    fn eval(&mut self, fid: FuncId, e: &Expr, env: &mut Env, tail: bool) -> R<Flow> {
        if self.depth >= MAX_EVAL_DEPTH {
            return Err(BackendError::runtime("calls nest too deep for the interpreter").into());
        }
        self.depth += 1;
        let flow = self.eval_inner(fid, e, env, tail);
        self.depth -= 1;
        flow
    }

    fn eval_inner(&mut self, fid: FuncId, mut e: &Expr, env: &mut Env, tail: bool) -> R<Flow> {
        // A `Let` chain is walked in a loop, so its length does not consume stack.
        loop {
            match e {
                Expr::Let { local, val, body } => {
                    let v = self.value(fid, val, env)?;
                    env[local.0 as usize] = Some(v);
                    e = body;
                }
                Expr::Par { calls, body } => {
                    self.par(fid, calls, env)?;
                    e = body;
                }
                _ => break,
            }
        }
        let v = match e {
            Expr::Let { .. } | Expr::Par { .. } => return Err(bug("let after let chain").into()),
            Expr::Spawn { func, args } => {
                let args = args.iter().map(|a| self.value(fid, a, env).map(|v| Sent::new(&v))).collect::<R<Vec<_>>>()?;
                self.spawn(*func, args)?;
                Value::Unit
            }
            Expr::Local(l) => env[l.0 as usize].clone().ok_or_else(|| bug("unassigned local"))?,
            Expr::Int(n) => Value::Int(*n),
            Expr::Bool(b) => Value::Bool(*b),
            Expr::Unit => Value::Unit,
            Expr::F64(bits) => Value::float(*bits),
            Expr::Call { func, args } => {
                let mut values = Vec::with_capacity(args.len());
                for arg in args {
                    values.push(self.value(fid, arg, env)?);
                }
                if tail && *func == fid {
                    return Ok(Flow::SelfTail(values));
                }
                self.call(*func, values)?
            }
            Expr::CallImport { import, args } => {
                let mut values = Vec::with_capacity(args.len());
                for arg in args {
                    values.push(host_value(&self.value(fid, arg, env)?)?);
                }
                self.call_import(*import, &values)?
            }
            Expr::Prim { op, args } => self.prim(fid, *op, args, env)?,
            Expr::Ctor { ctor, args, .. } => {
                let mut values = Vec::with_capacity(args.len());
                for arg in args {
                    values.push(self.value(fid, arg, env)?);
                }
                Value::Data(*ctor, values.into())
            }
            Expr::If { cond, then, els, .. } => {
                let branch = match self.value(fid, cond, env)? {
                    Value::Bool(true) => then,
                    Value::Bool(false) => els,
                    _ => return Err(bug("non-boolean condition").into()),
                };
                return self.eval(fid, branch, env, tail);
            }
            Expr::Match { scrut, arms, .. } => {
                let Value::Data(ctor, fields) = self.value(fid, scrut, env)? else {
                    return Err(bug("matching a non-data value").into());
                };
                let arm = arms.get(ctor as usize).ok_or_else(|| bug("no arm for constructor"))?;
                for (binder, field) in arm.binders.iter().zip(fields.iter()) {
                    env[binder.0 as usize] = Some(field.clone());
                }
                return self.eval(fid, &arm.body, env, tail);
            }
        };
        Ok(Flow::Value(v))
    }

    /// The arguments of all calls, then the calls, in order.
    fn par(&mut self, fid: FuncId, calls: &[ParCall], env: &mut Env) -> R<()> {
        let mut args = Vec::with_capacity(calls.len());
        for c in calls {
            args.push(c.args.iter().map(|a| self.value(fid, a, env)).collect::<R<Vec<_>>>()?);
        }
        if self.acts.is_some_and(|acts| calls.iter().any(|c| acts.has(c.func))) {
            return self.par_with_plan(calls, args, env);
        }
        for (c, args) in calls.iter().zip(args) {
            env[c.local.0 as usize] = Some(self.call(c.func, args)?);
        }
        Ok(())
    }

    /// Each call but the first is there for any thread to take, and this one runs what is left when it comes to it.
    fn par_with_plan(&mut self, calls: &[ParCall], args: Vec<Vec<Value>>, env: &mut Env) -> R<()> {
        let places = self.places();
        let mut offered = Vec::with_capacity(calls.len());
        for (c, args) in calls.iter().zip(&args).skip(1) {
            let thread = self.state.offer(places);
            self.start(thread, c.func, args.iter().map(Sent::new).collect())?;
            offered.push(thread);
        }
        for ((c, args), thread) in calls.iter().zip(args).zip(std::iter::once(None).chain(offered.into_iter().map(Some))) {
            let result = match thread {
                Some(t) => self.state.take_back(t, places)?.map(Sent::value),
                None => None,
            };
            env[c.local.0 as usize] = Some(match result {
                Some(v) => v,
                None => self.call(c.func, args)?,
            });
        }
        Ok(())
    }

    /// Where the user's code is.
    fn places(&self) -> Places {
        let mut all = self.announced.iter().rev().filter_map(|a| a.at);
        [all.next(), all.next(), all.next()]
    }

    fn spawn(&mut self, func: FuncId, args: Vec<Sent>) -> R<()> {
        let me = self.state.start();
        let places = self.places();
        self.state.note(What::Starts { thread: me, places });
        self.start(me, func, args)?;
        Ok(self.state.preempt()?)
    }

    /// Starts the thread `me`, which has its number already.
    fn start(&mut self, me: usize, func: FuncId, args: Vec<Sent>) -> R<()> {
        let (Some(scope), Some(shared)) = (self.scope, self.state.others()) else {
            return Err(bug("a program that starts a thread unexpectedly").into());
        };
        let (program, acts) = (self.program, self.acts);
        std::thread::Builder::new()
            .stack_size(STACK_BYTES)
            .spawn_scoped(scope, move || run_thread(program, acts, scope, shared, me, func, args))
            .map_err(|e| BackendError::runtime(format!("cannot start a thread: {e}")))?;
        Ok(())
    }

    /// Tells the plan in which operation this thread is about to wait. That need not be the one it announced last: a
    /// group of threads waits for them after what it has done itself.
    fn waits(&mut self) {
        if let Some(op) = self.announced.iter().rev().find_map(|a| a.op) {
            self.state.waits_in(op);
        }
    }

    /// What the program says about itself for the plan.
    fn announce(&mut self, name: &str, args: &[i64]) -> R<Value> {
        let site = args.first().and_then(|n| u32::try_from(*n).ok());
        let op = |places, object, token| Op { site, places, object, token };
        match (name, args) {
            (schedule::AT, [_]) => {
                if let Some(a) = self.announced.last_mut() {
                    a.at = site;
                }
            }
            (schedule::OP, [_, object, token]) => {
                let op = op(self.places(), *object, *token);
                if let Some(a) = self.announced.last_mut() {
                    a.op = Some(op);
                }
                self.state.before(op)?;
            }
            (schedule::MADE, [_, object]) => {
                let places = self.places();
                self.state.note(What::Makes(op(places, *object, schedule::NO_TOKEN)));
            }
            _ => return Err(bug("an announcement that is none").into()),
        }
        Ok(Value::Unit)
    }

    fn call_import(&mut self, id: ImportId, args: &[i64]) -> R<Value> {
        let import = &self.program.imports[id.0 as usize];
        if self.acts.is_some() && import.module == schedule::MODULE {
            return self.announce(&import.name, args);
        }
        let state = &mut *self.state;
        let Some(host) = state.host.as_mut() else {
            return Err(BackendError::runtime(format!(
                "the program calls import {}.{}, but no host functions were given \
                 (use Interpreter::set_host)",
                import.module, import.name
            ))
            .into());
        };
        let call =
            HostCall { import: id, module: &import.module, name: &import.name, args, memory: &mut state.memory, output: &mut state.output };
        let result = host(call)
            .map_err(|message| BackendError::runtime(format!("host import {}.{} failed: {}", import.module, import.name, message)))?;
        if let Some(bytes) = self.program.constants() {
            let now = state.memory.get(CONSTANTS as usize..).and_then(|m| m.get(..bytes.len()));
            if now != Some(bytes) {
                let text =
                    format!("the host import {}.{} writes to a constant (the IR promises that nothing does)", import.module, import.name);
                return Err(BackendError::runtime(text).into());
            }
        }
        Ok(match import.ret {
            Ty::I64 => Value::Int(result),
            // As in the Wasm module: any non-zero result is true.
            Ty::Bool => Value::Bool(result != 0),
            Ty::F64 => Value::float(result as u64),
            _ => Value::Unit,
        })
    }

    /// The range as [`Interp::range`] gives it, for an operation that writes to it. There must be no byte of a constant in it.
    fn writes(&self, op: PrimOp, addr: i64, len: i64) -> Result<std::ops::Range<usize>, BackendError> {
        let end = CONSTANTS + self.program.constants().map_or(0, |c| c.len() as i64);
        if len > 0 && addr < end && addr.saturating_add(len) > CONSTANTS && end > CONSTANTS {
            return Err(BackendError::runtime(format!(
                "{op:?} writes to a constant at address {addr} (the IR promises that nothing does)"
            )));
        }
        self.range(op, addr, len)
    }

    /// The memory range `addr..addr + len`, checked against the memory's size.
    fn range(&self, op: PrimOp, addr: i64, len: i64) -> Result<std::ops::Range<usize>, BackendError> {
        if let Some(watch) = &self.state.watch {
            watch.touch(addr, len)?;
        }
        let size = self.state.memory.len();
        match (usize::try_from(addr), usize::try_from(len)) {
            (Ok(start), Ok(len)) if start.checked_add(len).is_some_and(|end| end <= size) => Ok(start..start + len),
            _ => Err(BackendError::runtime(format!(
                "{:?} accesses {} bytes at address {}, outside the memory of {} bytes \
                 (the IR promises in-bounds accesses)",
                op, len, addr, size
            ))),
        }
    }

    fn grow(&mut self, n: i64) -> R<Value> {
        let state = &mut *self.state;
        let memory = &mut state.memory;
        let size = memory.len() as i64;
        if n == 0 {
            return Ok(Value::Int(size));
        }
        let new = match size.checked_add(n) {
            Some(new) if n > 0 && new <= state.max_memory => new,
            _ => return Ok(Value::Int(-1)),
        };
        if memory.try_reserve_exact(n as usize).is_err() {
            return Ok(Value::Int(-1));
        }
        memory.resize(new as usize, 0);
        state.step(n as u64 / BYTES_IN_A_STEP)?;
        Ok(Value::Int(size))
    }

    fn float(&mut self, fid: FuncId, e: &Expr, env: &mut Env) -> R<u64> {
        match self.value(fid, e, env)? {
            Value::Float(bits) => Ok(bits),
            _ => Err(bug("expected a float").into()),
        }
    }

    /// The primitives on `F64`, or `None` for any other.
    fn float_prim(&mut self, fid: FuncId, op: PrimOp, args: &[Expr], env: &mut Env) -> R<Option<Value>> {
        Ok(Some(match op {
            PrimOp::FAdd
            | PrimOp::FSub
            | PrimOp::FMul
            | PrimOp::FDiv
            | PrimOp::FMin
            | PrimOp::FMax
            | PrimOp::FEq
            | PrimOp::FLt
            | PrimOp::FLe => {
                let [a, b] = args else { return Err(bug("primitive arity").into()) };
                let (a, b) = (self.float(fid, a, env)?, self.float(fid, b, env)?);
                match (float::binary(op, a, b), float::compare(op, a, b)) {
                    (Some(r), _) => Value::Float(r),
                    (_, Some(r)) => Value::Bool(r),
                    _ => return Err(bug("float primitive").into()),
                }
            }
            PrimOp::FSqrt
            | PrimOp::FAbs
            | PrimOp::FNeg
            | PrimOp::FFloor
            | PrimOp::FCeil
            | PrimOp::FTrunc
            | PrimOp::FNearest
            | PrimOp::FRound32
            | PrimOp::FToI64
            | PrimOp::FToBits => {
                let [a] = args else { return Err(bug("primitive arity").into()) };
                let a = self.float(fid, a, env)?;
                match op {
                    PrimOp::FToI64 => Value::Int(float::to_i64(a)),
                    // The bits held are canonical.
                    PrimOp::FToBits => Value::Int(a as i64),
                    _ => Value::Float(float::unary(op, a).ok_or_else(|| bug("float primitive"))?),
                }
            }
            PrimOp::FFromI64 | PrimOp::FFromBits | PrimOp::FLoad | PrimOp::FLoad32 => {
                let [a] = args else { return Err(bug("primitive arity").into()) };
                let a = self.int(fid, a, env)?;
                match op {
                    PrimOp::FFromI64 => Value::Float(float::from_i64(a)),
                    PrimOp::FFromBits => Value::float(a as u64),
                    PrimOp::FLoad32 => {
                        let r = self.range(op, a, 4)?;
                        let mut bytes = [0u8; 4];
                        bytes.copy_from_slice(&self.state.memory[r]);
                        Value::float(float::from_f32(u32::from_le_bytes(bytes)))
                    }
                    _ => {
                        let r = self.range(op, a, 8)?;
                        let mut bytes = [0u8; 8];
                        bytes.copy_from_slice(&self.state.memory[r]);
                        Value::float(u64::from_le_bytes(bytes))
                    }
                }
            }
            PrimOp::FStore => {
                let [a, v] = args else { return Err(bug("primitive arity").into()) };
                let (a, v) = (self.int(fid, a, env)?, self.float(fid, v, env)?);
                let r = self.writes(op, a, 8)?;
                self.state.memory[r].copy_from_slice(&v.to_le_bytes());
                Value::Unit
            }
            PrimOp::FStore32 => {
                let [a, v] = args else { return Err(bug("primitive arity").into()) };
                let (a, v) = (self.int(fid, a, env)?, self.float(fid, v, env)?);
                let r = self.writes(op, a, 4)?;
                self.state.memory[r].copy_from_slice(&float::to_f32(v).to_le_bytes());
                Value::Unit
            }
            _ => return Ok(None),
        }))
    }

    /// An operation of the outside world, once its ranges are known to lie in the memory.
    fn sys(&mut self, op: SysOp, args: &[i64]) -> Result<i64, BackendError> {
        let prim = PrimOp::Sys(op);
        for (arg, &addr) in op.row().args.iter().zip(args) {
            let extent = match arg {
                SysArg::Short if i32::try_from(addr).is_err() => return Ok(-22), // EINVAL
                SysArg::Int | SysArg::Short | SysArg::Is(_) => continue,
                SysArg::Text => {
                    let start = self.range(prim, addr, 1)?.start;
                    if !self.state.memory[start..].contains(&0) {
                        return Err(BackendError::runtime(format!("{:?} reads text without an end at address {}", prim, addr)));
                    }
                    continue;
                }
                SysArg::Reads(e) | SysArg::Writes(e) | SysArg::Updates(e) => e,
            };
            let len = match extent {
                Extent::Bytes(n) => *n,
                Extent::Operand(i) => args[*i as usize],
                Extent::At(i) => {
                    let r = self.range(prim, args[*i as usize], 4)?;
                    let m = &self.state.memory[r];
                    i64::from(u32::from_le_bytes([m[0], m[1], m[2], m[3]]))
                }
            };
            match arg {
                SysArg::Writes(_) | SysArg::Updates(_) => self.writes(prim, addr, len)?,
                _ => self.range(prim, addr, len)?,
            };
        }
        let state = &mut *self.state;
        Ok(state.world.perform(op, args, &mut state.memory, &mut state.output))
    }

    /// An operation on vectors (`simd/meaning.rs`).
    fn simd(&mut self, fid: FuncId, simd: Simd, args: &[Expr], env: &mut Env) -> R<Value> {
        let op = PrimOp::Simd(simd);
        let args = args.iter().map(|a| self.value(fid, a, env)).collect::<R<Vec<Value>>>()?;
        if let [Value::Int(addr), rest @ ..] = &args[..] {
            let r = match simd.op {
                SimdOp::Load | SimdOp::Store => {
                    self.state.preempt()?;
                    let len = if simd.wide { 32 } else { 16 };
                    if simd.op == SimdOp::Store {
                        self.writes(op, *addr, len)?
                    } else {
                        self.range(op, *addr, len)?
                    }
                }
                _ => 0..0,
            };
            let half = |r: &[u8]| -> Half { std::array::from_fn(|k| r[k]) };
            match (simd.op, rest) {
                (SimdOp::Load, []) => {
                    let m = &self.state.memory[r];
                    return Ok(if simd.wide { Value::Wide(Rc::new([half(m), half(&m[16..])])) } else { Value::Vector(half(m)) });
                }
                (SimdOp::Store, [Value::Vector(x)]) => {
                    self.state.memory[r].copy_from_slice(x);
                    return Ok(Value::Unit);
                }
                (SimdOp::Store, [Value::Wide(x)]) => {
                    self.state.memory[r].copy_from_slice(&x.concat());
                    return Ok(Value::Unit);
                }
                _ => {}
            }
        }
        computed(simd, &args).ok_or_else(|| bug("an operation on vectors").into())
    }

    /// Sleeping with a plan, so that others run meanwhile.
    fn sleeps(&mut self, args: &[i64]) -> R<i64> {
        let before = self.state.world.monotonic();
        let result = self.sys(SysOp::Sleep, args)?;
        let ns = self.state.world.take_back(before);
        if result == 0 {
            self.waits();
            self.state.rest(ns)?;
        }
        Ok(result)
    }

    /// Waiting for many files. When nothing came, others run for that long: one of them may be what this thread waits for, and a thread that
    /// waits in a loop would never let them.
    fn watches(&mut self, args: &[i64]) -> R<i64> {
        let before = self.state.world.monotonic();
        let result = self.sys(SysOp::Watch, args)?;
        if result == 0 {
            let ns = self.state.world.take_back(before);
            self.waits();
            self.state.rest(ns)?;
        }
        Ok(result)
    }

    fn prim(&mut self, fid: FuncId, op: PrimOp, args: &[Expr], env: &mut Env) -> R<Value> {
        self.state.step(1)?;
        if let PrimOp::Simd(simd) = op {
            return self.simd(fid, simd, args, env);
        }
        if let Some(v) = self.float_prim(fid, op, args, env)? {
            return Ok(v);
        }
        let mut ints = [0i64; MAX_SYS_ARGS];
        if args.len() > ints.len() {
            return Err(bug("primitive arity").into());
        }
        for (slot, arg) in ints.iter_mut().zip(args) {
            *slot = self.int(fid, arg, env)?;
        }
        let [a, b, c, ..] = ints;
        let narrow = matches!(op, PrimOp::Load16 | PrimOp::Load32 | PrimOp::Store16 | PrimOp::Store32)
            || matches!(op, PrimOp::Load8S | PrimOp::Load16U | PrimOp::Load32U);
        let word = matches!(op, PrimOp::LoadWord | PrimOp::StoreWord);
        if word && a & 7 != 0 {
            return Err(bug("a word that threads share at an address that is no multiple of 8").into());
        }
        if narrow || word || matches!(op, PrimOp::Load64 | PrimOp::LoadLen | PrimOp::Load8 | PrimOp::Store64 | PrimOp::Store8) {
            self.state.preempt()?;
        }
        Ok(match op {
            PrimOp::Lock | PrimOp::Unlock | PrimOp::Wait | PrimOp::Wake => {
                // Taking a lock and giving it back write to its word, though not here.
                if matches!(op, PrimOp::Lock | PrimOp::Unlock) {
                    self.writes(op, a, 8)?
                } else {
                    self.range(op, a, 8)?
                };
                if a % 8 != 0 {
                    return Err(bug("a lock or an event at an address that is not a multiple of 8").into());
                }
                match op {
                    PrimOp::Lock => self.state.lock(a)?,
                    PrimOp::Unlock => self.state.unlock(a)?,
                    PrimOp::Wait => {
                        self.waits();
                        self.state.sleep(a, b, ints[2])?;
                    }
                    _ => self.state.wake(a, b)?,
                }
                Value::Unit
            }
            PrimOp::Own => Value::Int(self.own),
            PrimOp::Secret(k) => Value::Int(*self.state.secret.get(usize::from(k)).ok_or_else(|| bug("a word beyond the secret"))?),
            PrimOp::SetOwn => {
                self.own = a;
                Value::Unit
            }
            PrimOp::Add => Value::Int(a.wrapping_add(b)),
            PrimOp::Sub => Value::Int(a.wrapping_sub(b)),
            PrimOp::Mul => Value::Int(a.wrapping_mul(b)),
            PrimOp::AddOrStop | PrimOp::SubOrStop | PrimOp::MulOrStop => {
                let exact = match op {
                    PrimOp::AddOrStop => a.checked_add(b),
                    PrimOp::SubOrStop => a.checked_sub(b),
                    _ => a.checked_mul(b),
                };
                Value::Int(exact.ok_or(Halt::Abort(134 + 256 * c))?)
            }
            PrimOp::MulHigh => Value::Int(crate::wide::mul_high(a, b)),
            PrimOp::DivWide => Value::Int(
                crate::wide::div_wide(a, b, c)
                    .ok_or_else(|| BackendError::runtime("a quotient of more than 64 bits (the IR promises that it fits)"))?,
            ),
            PrimOp::Ctz => Value::Int(i64::from(a.trailing_zeros())),
            // Truncating division; `wrapping_*` gives MIN / -1 = MIN and MIN % -1 = 0.
            PrimOp::Div | PrimOp::Rem if b == 0 => {
                return Err(BackendError::runtime("division by zero (the IR promises a non-zero divisor)").into())
            }
            PrimOp::Div => Value::Int(a.wrapping_div(b)),
            PrimOp::Rem => Value::Int(a.wrapping_rem(b)),
            PrimOp::And => Value::Int(a & b),
            PrimOp::Or => Value::Int(a | b),
            PrimOp::Xor => Value::Int(a ^ b),
            // `wrapping_sh*` takes the count modulo 64.
            PrimOp::Shl => Value::Int(a.wrapping_shl(b as u32)),
            PrimOp::ShrU => Value::Int((a as u64).wrapping_shr(b as u32) as i64),
            PrimOp::ShrS => Value::Int(a.wrapping_shr(b as u32)),
            PrimOp::Eq => Value::Bool(a == b),
            PrimOp::Lt => Value::Bool(a < b),
            PrimOp::Le => Value::Bool(a <= b),
            PrimOp::PrintI64 => {
                self.state.output.extend_from_slice(format!("{}\n", a).as_bytes());
                Value::Unit
            }
            PrimOp::Load64 | PrimOp::LoadLen | PrimOp::LoadWord => {
                let r = self.range(op, a, 8)?;
                let mut bytes = [0u8; 8];
                bytes.copy_from_slice(&self.state.memory[r]);
                let x = i64::from_le_bytes(bytes);
                if op == PrimOp::LoadLen && !(0..=vow_ir::MAX_LEN).contains(&x) {
                    return Err(bug("a length that no block of memory has").into());
                }
                Value::Int(x)
            }
            PrimOp::Load8 => {
                let r = self.range(op, a, 1)?;
                Value::Int(i64::from(self.state.memory[r.start]))
            }
            PrimOp::Store64 | PrimOp::StoreWord => {
                let r = self.writes(op, a, 8)?;
                self.state.memory[r].copy_from_slice(&b.to_le_bytes());
                Value::Unit
            }
            PrimOp::Store8 => {
                let r = self.writes(op, a, 1)?;
                self.state.memory[r.start] = b as u8;
                Value::Unit
            }
            PrimOp::Load8S => {
                let r = self.range(op, a, 1)?;
                Value::Int(i64::from(self.state.memory[r.start] as i8))
            }
            PrimOp::Load16 | PrimOp::Load16U => {
                let r = self.range(op, a, 2)?;
                let m = &self.state.memory[r];
                let x = u16::from_le_bytes([m[0], m[1]]);
                Value::Int(if op == PrimOp::Load16 { i64::from(x as i16) } else { i64::from(x) })
            }
            PrimOp::Load32 | PrimOp::Load32U => {
                let r = self.range(op, a, 4)?;
                let m = &self.state.memory[r];
                let x = u32::from_le_bytes([m[0], m[1], m[2], m[3]]);
                Value::Int(if op == PrimOp::Load32 { i64::from(x as i32) } else { i64::from(x) })
            }
            PrimOp::Store16 => {
                let r = self.writes(op, a, 2)?;
                self.state.memory[r].copy_from_slice(&(b as i16).to_le_bytes());
                Value::Unit
            }
            PrimOp::Store32 => {
                let r = self.writes(op, a, 4)?;
                self.state.memory[r].copy_from_slice(&(b as i32).to_le_bytes());
                Value::Unit
            }
            PrimOp::Fill64 => {
                if b > 0 {
                    // It takes as long as so many calls: what has a limit for these has to end.
                    self.state.fuel = self.state.fuel.saturating_sub(b as u64 / 1024);
                    self.state.step((b as u64).saturating_mul(8) / BYTES_IN_A_STEP)?;
                    // Too many words for an `i64` of bytes are outside every memory.
                    let r = self.writes(op, a, b.saturating_mul(8))?;
                    self.state.memory[r].as_chunks_mut::<8>().0.fill(c.to_le_bytes());
                }
                Value::Unit
            }
            PrimOp::MemSize => Value::Int(self.state.memory.len() as i64),
            PrimOp::MemGrow => return self.grow(a),
            PrimOp::PrintBytes => {
                let r = self.range(op, a, b)?;
                let state = &mut *self.state;
                state.output.extend_from_slice(&state.memory[r]);
                Value::Unit
            }
            PrimOp::Abort => return Err(Halt::Abort(a)),
            PrimOp::Sys(SysOp::Sleep) if self.acts.is_some() => Value::Int(self.sleeps(&ints[..args.len()])?),
            PrimOp::Sys(SysOp::Watch) => Value::Int(self.watches(&ints[..args.len()])?),
            PrimOp::Sys(op) => Value::Int(self.sys(op, &ints[..args.len()])?),
            _ => return Err(bug("float primitive").into()),
        })
    }
}
