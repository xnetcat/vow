//! `validate`: the IR invariants of `vow-ir`, plus this backend's implementation limits.
//!
//! Checked, in order:
//!
//! 1. Every type has at least one constructor, and a field of type `Data(u)` inside type
//!    `t` has `u < t` (types are acyclic and in range).
//! 2. Every type flattens to at most `MAX_VALUE_SLOTS` slots.
//! 3. `main` exists, takes no parameters and returns `I64`.
//! 4. Imports: at most `MAX_IMPORTS`, parameters `I64`, `F64` or `Bool` (at most
//!    `MAX_PARAM_SLOTS`), result `I64`, `F64`, `Bool` or `Unit`.
//! 5. For every function: `params <= locals.len()`, every type it mentions is in range,
//!    and its parameter and local slots are within the limits.
//! 6. Exports: at most `MAX_EXPORTS`; each names an existing function whose parameters
//!    are `I64`, `F64` or `Bool` and whose result is one of these or `Unit`; names are distinct
//!    and are neither `main` nor `memory` (the names the Wasm module uses itself).
//! 7. Data: pieces in ascending order of their addresses, which are not negative, without
//!    overlap; the last ends at `MAX_PROGRAM_BYTES` or before.
//! 8. Every body nests at most `MAX_NESTING` deep (a `Let` body does not count).
//! 9. Every body has the function's return type, where each expression has the type the
//!    IR documents. Each non-parameter local is assigned by exactly one `Let` or match
//!    binder, and a `Local` is used only inside the scope of its binder (or is a
//!    parameter). A `Match` has one arm per constructor and one binder per field. A
//!    `CallImport` names an existing import and passes arguments of its parameter types. An
//!    operand of a `Sys` that the table gives a value (`SysArg::Is`) is that literal.
//!    An `F64` constant that is a NaN has the canonical bits.
//! 10. The resources each function needs (see `resources`) are within the limits: its x86
//!     frame and its Wasm locals each take at most `MAX_FRAME_SLOTS` slots, its Wasm body at
//!     most `MAX_WASM_FUNCTION_BYTES`, and the whole program's code and data on either target at
//!     most `MAX_PROGRAM_BYTES`.
//!
//! In 8, a `Par` has at least two calls. The arguments of all of them are outside the scope of
//! every result, and the results are assigned like that of a `Let`. A `Spawn` calls a function
//! that returns `Unit`.
//!
//! `validate_for` adds the target's restriction: Linux rejects any import.

use crate::float;
use crate::foreign;
use crate::layout::Layout;
use crate::limits::{MAX_EXPORTS, MAX_FRAME_SLOTS, MAX_IMPORTS, MAX_NESTING, MAX_PARAM_SLOTS, MAX_PROGRAM_BYTES, MAX_WASM_FUNCTION_BYTES};
use crate::resources::{self, Resources};
use crate::simd::scalar::scalar;
use crate::wasm::{ENTRY_BYTES, ENTRY_BYTES_PER_PARAM, THREAD_EXPORT, THREAD_IMPORT};
use crate::{BackendError, ErrorKind, Target, Workers};
use vow_core::workers;
use vow_ir::{Expr, Func, FuncId, LocalId, PrimOp, Program, SimdOp, SysArg, SysOp, Ty, TypeId, SECRET_WORDS};

/// What validation learned that the emitters need.
pub(crate) struct Validated {
    pub(crate) layout: Layout,
    /// Indexed by `FuncId`.
    pub(crate) resources: Vec<Resources>,
    /// Which runtime features the program's code uses.
    pub(crate) uses: Uses,
}

/// Which primitive operations occur anywhere in the program.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Uses {
    /// Any memory operation (loads, stores, fills, `MemSize`, `MemGrow`, `PrintBytes`, `Sys`).
    pub(crate) memory: bool,
    pub(crate) grow: bool,
    pub(crate) fill: bool,
    pub(crate) print_i64: bool,
    pub(crate) print_bytes: bool,
    pub(crate) abort: bool,
    /// Sums that end the program when they do not fit.
    pub(crate) stops: bool,
    /// The operations of the outside world, one bit each: bit `op as u8`.
    pub(crate) sys: u128,
    pub(crate) par: bool,
    pub(crate) spawn: bool,
    /// Locks, sleeping and the word of a thread.
    pub(crate) sync: bool,
    /// The words of the secret, one bit each.
    pub(crate) secret: u8,
    /// Operations on vectors.
    pub(crate) simd: bool,
    /// The host can end the program (`Options::stoppable`): not from the program, but from who builds it.
    pub(crate) turns: bool,
    /// Calls of C.
    pub(crate) foreign: bool,
}

impl Uses {
    pub(crate) fn union(self, other: Uses) -> Uses {
        Uses {
            memory: self.memory || other.memory,
            grow: self.grow || other.grow,
            fill: self.fill || other.fill,
            print_i64: self.print_i64 || other.print_i64,
            print_bytes: self.print_bytes || other.print_bytes,
            abort: self.abort || other.abort,
            stops: self.stops || other.stops,
            sys: self.sys | other.sys,
            par: self.par || other.par,
            spawn: self.spawn || other.spawn,
            sync: self.sync || other.sync,
            secret: self.secret | other.secret,
            simd: self.simd || other.simd,
            turns: self.turns || other.turns,
            foreign: self.foreign || other.foreign,
        }
    }

    /// Whether the program writes to standard output through `PrintI64` or `PrintBytes`.
    pub(crate) fn prints(&self) -> bool {
        self.print_i64 || self.print_bytes
    }

    /// Whether more than one thread may run.
    pub(crate) fn threads(&self) -> bool {
        self.par || self.spawn
    }

    pub(crate) fn has_sys(&self, op: SysOp) -> bool {
        self.sys >> op as u8 & 1 != 0
    }

    /// Whether the program may hold a terminal (`SysOp::Hold`).
    pub(crate) fn holds(&self) -> bool {
        self.has_sys(SysOp::Hold) || self.has_sys(SysOp::Release)
    }

    /// Whether the program asks what the processor has.
    pub(crate) fn crypt(&self) -> bool {
        vow_ir::SYS_TABLE.iter().any(|r| crate::crypt::is(r.op) && self.has_sys(r.op))
    }

    fn note(&mut self, op: PrimOp) {
        match op {
            PrimOp::Load64
            | PrimOp::LoadLen
            | PrimOp::Store64
            | PrimOp::Load8
            | PrimOp::Store8
            | PrimOp::MemSize
            | PrimOp::FLoad
            | PrimOp::FStore
            | PrimOp::Load16
            | PrimOp::Load32
            | PrimOp::Load8S
            | PrimOp::Load16U
            | PrimOp::Load32U
            | PrimOp::Store16
            | PrimOp::Store32
            | PrimOp::FLoad32
            | PrimOp::FStore32 => self.memory = true,
            PrimOp::MemGrow => {
                self.memory = true;
                self.grow = true;
            }
            PrimOp::Fill64 => {
                self.memory = true;
                self.fill = true;
            }
            PrimOp::PrintBytes => {
                self.memory = true;
                self.print_bytes = true;
            }
            PrimOp::PrintI64 => self.print_i64 = true,
            PrimOp::Abort => self.abort = true,
            PrimOp::AddOrStop | PrimOp::SubOrStop | PrimOp::MulOrStop => {
                self.memory = true;
                self.stops = true;
            }
            PrimOp::Sys(op) => {
                self.memory = true;
                self.sys |= 1 << op as u8;
            }
            PrimOp::Lock | PrimOp::Unlock | PrimOp::Wait | PrimOp::Wake => {
                self.memory = true;
                self.sync = true;
            }
            PrimOp::Own | PrimOp::SetOwn => self.sync = true,
            PrimOp::LoadWord | PrimOp::StoreWord => self.memory = true,
            // A word that does not exist is refused elsewhere.
            PrimOp::Secret(k) => self.secret |= 1u8.checked_shl(k.into()).unwrap_or(0),
            PrimOp::Simd(s) => {
                self.simd = true;
                self.memory |= matches!(s.op, SimdOp::Load | SimdOp::Store);
            }
            PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Rem
            | PrimOp::And
            | PrimOp::Or
            | PrimOp::Xor
            | PrimOp::Shl
            | PrimOp::ShrU
            | PrimOp::ShrS
            | PrimOp::Eq
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::FAdd
            | PrimOp::FSub
            | PrimOp::FMul
            | PrimOp::FDiv
            | PrimOp::FMin
            | PrimOp::FMax
            | PrimOp::FSqrt
            | PrimOp::FAbs
            | PrimOp::FNeg
            | PrimOp::FFloor
            | PrimOp::FCeil
            | PrimOp::FTrunc
            | PrimOp::FNearest
            | PrimOp::FRound32
            | PrimOp::FEq
            | PrimOp::FLt
            | PrimOp::FLe
            | PrimOp::FFromI64
            | PrimOp::FToI64
            | PrimOp::FFromBits
            | PrimOp::FToBits
            | PrimOp::MulHigh
            | PrimOp::DivWide
            | PrimOp::Ctz => {}
        }
    }
}

/// The parameter and result types of a primitive operation.
pub(crate) fn prim_signature(op: PrimOp) -> (&'static [Ty], Ty) {
    match op {
        PrimOp::Add
        | PrimOp::Sub
        | PrimOp::Mul
        | PrimOp::Div
        | PrimOp::Rem
        | PrimOp::And
        | PrimOp::Or
        | PrimOp::Xor
        | PrimOp::Shl
        | PrimOp::ShrU
        | PrimOp::ShrS
        | PrimOp::MulHigh => (&[Ty::I64, Ty::I64], Ty::I64),
        PrimOp::AddOrStop | PrimOp::SubOrStop | PrimOp::MulOrStop | PrimOp::DivWide => (&[Ty::I64, Ty::I64, Ty::I64], Ty::I64),
        PrimOp::Eq | PrimOp::Lt | PrimOp::Le => (&[Ty::I64, Ty::I64], Ty::Bool),
        PrimOp::PrintI64 | PrimOp::Abort => (&[Ty::I64], Ty::Unit),
        PrimOp::Load64 | PrimOp::LoadLen | PrimOp::Load8 | PrimOp::Load16 | PrimOp::Load32 | PrimOp::MemGrow | PrimOp::Ctz => {
            (&[Ty::I64], Ty::I64)
        }
        PrimOp::Load8S | PrimOp::Load16U | PrimOp::Load32U => (&[Ty::I64], Ty::I64),
        PrimOp::Store64 | PrimOp::Store8 | PrimOp::Store16 | PrimOp::Store32 | PrimOp::PrintBytes => (&[Ty::I64, Ty::I64], Ty::Unit),
        PrimOp::Fill64 => (&[Ty::I64, Ty::I64, Ty::I64], Ty::Unit),
        PrimOp::MemSize => (&[], Ty::I64),
        PrimOp::FAdd | PrimOp::FSub | PrimOp::FMul | PrimOp::FDiv | PrimOp::FMin | PrimOp::FMax => (&[Ty::F64, Ty::F64], Ty::F64),
        PrimOp::FSqrt
        | PrimOp::FAbs
        | PrimOp::FNeg
        | PrimOp::FFloor
        | PrimOp::FCeil
        | PrimOp::FTrunc
        | PrimOp::FNearest
        | PrimOp::FRound32 => (&[Ty::F64], Ty::F64),
        PrimOp::FEq | PrimOp::FLt | PrimOp::FLe => (&[Ty::F64, Ty::F64], Ty::Bool),
        PrimOp::FFromI64 | PrimOp::FFromBits | PrimOp::FLoad | PrimOp::FLoad32 => (&[Ty::I64], Ty::F64),
        PrimOp::FToI64 | PrimOp::FToBits => (&[Ty::F64], Ty::I64),
        PrimOp::FStore | PrimOp::FStore32 => (&[Ty::I64, Ty::F64], Ty::Unit),
        PrimOp::Sys(op) => (&[Ty::I64; vow_ir::MAX_SYS_ARGS][..op.row().args.len()], Ty::I64),
        PrimOp::Lock | PrimOp::Unlock | PrimOp::SetOwn => (&[Ty::I64], Ty::Unit),
        PrimOp::Wait => (&[Ty::I64, Ty::I64, Ty::I64], Ty::Unit),
        PrimOp::Wake => (&[Ty::I64, Ty::I64], Ty::Unit),
        PrimOp::Own | PrimOp::Secret(_) => (&[], Ty::I64),
        PrimOp::LoadWord => (&[Ty::I64], Ty::I64),
        PrimOp::StoreWord => (&[Ty::I64, Ty::I64], Ty::Unit),
        PrimOp::Simd(s) => s.signature(),
    }
}

pub(crate) fn validate_for(program: &Program, target: Target, workers: Workers) -> Result<Validated, BackendError> {
    let validated = validate_with(program, workers)?;
    if target == Target::Wasm {
        if let Some(import) = program.imports.iter().find(|i| i.c.is_some()) {
            return Err(BackendError::unsupported(format!("{} is a function of C, and a module has none", import.name)));
        }
    } else {
        foreign::supported(program, &validated.uses, target)?;
        if let Some(import) = program.imports.iter().find(|i| i.c.is_none()) {
            return Err(BackendError::unsupported(format!(
                "the program imports host functions ({}.{} and {} more), which {} \
                 does not provide",
                import.module,
                import.name,
                program.imports.len() - 1,
                target.name()
            )));
        }
    }
    Ok(validated)
}

/// A module with threads has an import and an export of its own with these names.
pub(crate) fn names_for_threads(program: &Program) -> Result<(), BackendError> {
    let (module, name) = THREAD_IMPORT;
    let taken = if program.imports.iter().any(|i| i.module == module && i.name == name) {
        format!("the import {module}.{name}")
    } else if program.exports.iter().any(|e| e.name == THREAD_EXPORT) {
        format!("the export {THREAD_EXPORT}")
    } else {
        return Ok(());
    };
    Err(BackendError::unsupported(format!("the program has {taken}, which a WebAssembly module with threads needs for them")))
}

/// The functions of the IR for which another thread is worth starting, for work that looks at each of them once.
pub(crate) const ENOUGH: usize = 200;

/// The most bytes that the code of either target takes for one piece of data, besides the
/// data: a segment's header and the instructions that copy and drop it, or the copy at the start.
const DATA_PIECE_BYTES: u64 = 48;

pub(crate) fn validate(program: &Program) -> Result<Validated, BackendError> {
    validate_with(program, Workers::default())
}

fn validate_with(program: &Program, workers: Workers) -> Result<Validated, BackendError> {
    let validated = as_it_is(program, workers)?;
    if validated.uses.simd {
        // The emitters that do not optimise get this one, and it has to fit their limits, too.
        if let Some(plain) = scalar(program) {
            as_it_is(&plain, workers)?;
        }
    }
    Ok(validated)
}

fn as_it_is(program: &Program, workers: Workers) -> Result<Validated, BackendError> {
    for (t, def) in program.types.iter().enumerate() {
        if def.ctors.is_empty() {
            return Err(BackendError::new(format!("type {} ({}) has no constructors", t, def.name)));
        }
    }
    let layout = Layout::new(&program.types)?;

    let main = program
        .funcs
        .get(program.main.0 as usize)
        .ok_or_else(|| BackendError::new(format!("main is function {}, which does not exist", program.main.0)))?;
    if main.params != 0 || main.ret != Ty::I64 {
        return Err(BackendError::new(format!("main ({}) must take no parameters and return I64", main.name)));
    }
    check_imports(program)?;

    let in_func = |index: usize, func: &Func, e: BackendError| BackendError {
        kind: e.kind,
        message: format!("function {} ({}): {}", index, func.name, e.message),
    };
    // Signatures first, so that checking a call can rely on the callee's.
    for (index, func) in program.funcs.iter().enumerate() {
        check_signature(program, &layout, func).map_err(|e| in_func(index, func, e))?;
    }
    check_exports(program)?;
    foreign::check(program, &layout)?;
    let data = check_data(program)?;
    let mut all = Vec::with_capacity(program.funcs.len());
    let c = program.calls_c();
    let mut uses = Uses { memory: c || !program.data.is_empty(), foreign: c, ..Uses::default() };
    // Import and export names, and the entry functions of exports, are part of the Wasm module.
    let names = program
        .imports
        .iter()
        .map(|i| (i.module.len() as u64).saturating_add(i.name.len() as u64).saturating_add(16))
        .chain(program.exports.iter().map(|e| {
            let params = u64::from(program.funcs[e.func.0 as usize].params);
            (e.name.len() as u64).saturating_add(16 + ENTRY_BYTES + params * ENTRY_BYTES_PER_PARAM)
        }))
        .fold(0u64, u64::saturating_add);
    let (mut wasm_total, mut x86_total) = (names.saturating_add(data), data);
    let one = |(index, func): (usize, &Func)| {
        let mut uses = Uses::default();
        scan(&func.body, &mut uses).and_then(|()| check_body(program, func)).map_err(|e| in_func(index, func, e))?;
        let r = resources::measure(program, &layout, FuncId(index as u32), func);
        check_resources(&layout, func, &r).map_err(|e| in_func(index, func, e))?;
        Ok((uses, r))
    };
    let funcs: Vec<(usize, &Func)> = program.funcs.iter().enumerate().collect();
    // The first error in the order of the functions, whoever finds one first.
    for done in workers::each(workers.for_work(funcs.len(), ENOUGH), funcs, one).ok_or_else(crate::panicked)? {
        let (its, r) = done?;
        uses = uses.union(its);
        wasm_total = wasm_total.saturating_add(r.wasm_bytes);
        x86_total = x86_total.saturating_add(r.x86_bytes);
        all.push(r);
    }
    wasm_total = wasm_total.saturating_add(resources::WASM_RUNTIME_BYTES);
    x86_total = x86_total.saturating_add(resources::X86_RUNTIME_BYTES);
    if wasm_total.max(x86_total) > MAX_PROGRAM_BYTES {
        return Err(BackendError::limit(format!("the program needs more than {} bytes of code (implementation limit)", MAX_PROGRAM_BYTES)));
    }
    Ok(Validated { layout, resources: all, uses })
}

/// The functions of `program` that are over a limit by themselves.
pub(crate) fn over_limit(program: &Program) -> Vec<FuncId> {
    let Ok(layout) = Layout::new(&program.types) else { return Vec::new() };
    let over = |(index, func): &(usize, &Func)| {
        let r = check_signature(program, &layout, func).and_then(|()| scan(&func.body, &mut Uses::default())).and_then(|()| {
            let r = resources::measure(program, &layout, FuncId(*index as u32), func);
            check_resources(&layout, func, &r)
        });
        r.is_err_and(|e| e.kind == ErrorKind::Limit)
    };
    program.funcs.iter().enumerate().filter(over).map(|(i, _)| FuncId(i as u32)).collect()
}

/// The bytes that the program's data takes, with [`DATA_PIECE_BYTES`] for each piece.
fn check_data(program: &Program) -> Result<u64, BackendError> {
    let (mut end, mut total) = (0i64, 0u64);
    for (index, (at, bytes)) in program.data.iter().enumerate() {
        if *at < end {
            return Err(BackendError::new(format!(
                "piece {index} of the data is at address {at}, before the end {end} of what comes before it"
            )));
        }
        end = at.saturating_add(bytes.len() as i64);
        if end as u64 > MAX_PROGRAM_BYTES {
            return Err(BackendError::limit(format!(
                "the program's data ends at address {end}, beyond {MAX_PROGRAM_BYTES} (implementation limit)"
            )));
        }
        total += bytes.len() as u64 + DATA_PIECE_BYTES;
    }
    Ok(total)
}

/// Whether the data, which is in order, has a text at `at`, below 2^31: its length, not 0, and its bytes from 16 further on.
fn is_text(program: &Program, at: i64) -> bool {
    let piece = program.data.partition_point(|(from, _)| *from <= at).checked_sub(1).map(|i| &program.data[i]);
    let Some((from, bytes)) = piece.filter(|_| (1..=i64::from(i32::MAX)).contains(&at)) else { return false };
    let Some(length) = bytes.get((at - from) as usize..).and_then(|b| b.first_chunk::<8>()) else { return false };
    (1..=bytes.len() as i64 - 16 - (at - from)).contains(&i64::from_le_bytes(*length))
}

/// `I64`, `F64` or `Bool`: what crosses the host interface as a parameter.
fn host_param(ty: Ty) -> bool {
    matches!(ty, Ty::I64 | Ty::Bool | Ty::F64)
}

/// `I64`, `F64`, `Bool` or `Unit`: what crosses the host interface as a result.
fn host_result(ty: Ty) -> bool {
    matches!(ty, Ty::I64 | Ty::Bool | Ty::Unit | Ty::F64)
}

fn check_imports(program: &Program) -> Result<(), BackendError> {
    if program.imports.len() > MAX_IMPORTS {
        return Err(BackendError::limit(format!("more than {} imports (implementation limit)", MAX_IMPORTS)));
    }
    for (index, import) in program.imports.iter().enumerate() {
        let what = || format!("import {} ({}.{})", index, import.module, import.name);
        if import.params.len() as u64 > MAX_PARAM_SLOTS {
            return Err(BackendError::limit(format!("{} takes more than {} parameters (implementation limit)", what(), MAX_PARAM_SLOTS)));
        }
        if let Some(p) = import.params.iter().position(|t| !host_param(*t)) {
            return Err(BackendError::new(format!(
                "{}: parameter {} has type {:?}; import parameters must be I64, F64 or Bool",
                what(),
                p,
                import.params[p]
            )));
        }
        if import.c.is_none() && !host_result(import.ret) {
            return Err(BackendError::new(format!(
                "{}: result has type {:?}; import results must be I64, F64, Bool or Unit",
                what(),
                import.ret
            )));
        }
    }
    Ok(())
}

fn check_exports(program: &Program) -> Result<(), BackendError> {
    if program.exports.len() > MAX_EXPORTS {
        return Err(BackendError::limit(format!("more than {} exports (implementation limit)", MAX_EXPORTS)));
    }
    let mut names = std::collections::HashSet::new();
    for (index, export) in program.exports.iter().enumerate() {
        let what = || format!("export {} ({})", index, export.name);
        if export.name == "main" || export.name == "memory" {
            return Err(BackendError::new(format!("{}: the name {:?} is reserved for the module's own export", what(), export.name)));
        }
        if !names.insert(export.name.as_str()) {
            return Err(BackendError::new(format!("{}: the name is exported more than once", what())));
        }
        let func = program
            .funcs
            .get(export.func.0 as usize)
            .ok_or_else(|| BackendError::new(format!("{}: function {} does not exist", what(), export.func.0)))?;
        // Signatures are already checked, so the slice is in range.
        let params = &func.locals[..func.params as usize];
        if let Some(p) = params.iter().position(|t| !host_param(*t)) {
            return Err(BackendError::new(format!(
                "{}: parameter {} of {} has type {:?}; export parameters must be I64, F64 or Bool",
                what(),
                p,
                func.name,
                params[p]
            )));
        }
        if !host_result(func.ret) {
            return Err(BackendError::new(format!(
                "{}: {} returns {:?}; export results must be I64, F64, Bool or Unit",
                what(),
                func.name,
                func.ret
            )));
        }
    }
    Ok(())
}

/// The slots of a function's parameters and of its other locals.
pub(crate) fn local_slots(layout: &Layout, func: &Func) -> (u64, u64) {
    let (params, locals) = func.locals.split_at((func.params as usize).min(func.locals.len()));
    let sum = |tys: &[Ty]| tys.iter().map(|t| u64::from(layout.slots(*t))).sum::<u64>();
    (sum(params), sum(locals))
}

fn check_resources(layout: &Layout, func: &Func, r: &Resources) -> Result<(), BackendError> {
    let (params, locals) = local_slots(layout, func);
    let x86_frame = locals.saturating_add(r.temps).saturating_add(r.out);
    let wasm_locals = params.saturating_add(locals).saturating_add(r.scratch);
    if x86_frame.max(wasm_locals) > MAX_FRAME_SLOTS {
        return Err(BackendError::limit(format!(
            "needs a stack frame of more than {} slots (implementation limit; x86 frame {}, \
             Wasm locals {})",
            MAX_FRAME_SLOTS, x86_frame, wasm_locals
        )));
    }
    if r.wasm_bytes > MAX_WASM_FUNCTION_BYTES {
        return Err(BackendError::limit(format!("its code may exceed {} bytes (implementation limit)", MAX_WASM_FUNCTION_BYTES)));
    }
    Ok(())
}

fn check_ty(program: &Program, ty: Ty) -> Result<(), BackendError> {
    match ty {
        Ty::Data(t) if t.0 as usize >= program.types.len() => Err(BackendError::new(format!("type {} does not exist", t.0))),
        _ => Ok(()),
    }
}

fn check_signature(program: &Program, layout: &Layout, func: &Func) -> Result<(), BackendError> {
    if func.params as usize > func.locals.len() {
        return Err(BackendError::new(format!("{} parameters but only {} locals", func.params, func.locals.len())));
    }
    check_ty(program, func.ret)?;
    for ty in &func.locals {
        check_ty(program, *ty)?;
    }
    let (param_slots, _) = local_slots(layout, func);
    if param_slots > MAX_PARAM_SLOTS {
        return Err(BackendError::limit(format!("parameters flatten to more than {} slots (implementation limit)", MAX_PARAM_SLOTS)));
    }
    Ok(())
}

/// Rejects bodies nested more than `MAX_NESTING` deep, without recursing itself, and
/// records which primitive operations occur.
fn scan(body: &Expr, uses: &mut Uses) -> Result<(), BackendError> {
    let mut stack: Vec<(&Expr, usize)> = vec![(body, 0)];
    while let Some((e, depth)) = stack.pop() {
        if depth > MAX_NESTING {
            return Err(BackendError::limit(format!("expressions nest more than {} deep (implementation limit)", MAX_NESTING)));
        }
        let inner = depth + 1;
        match e {
            Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
            Expr::Let { val, body, .. } => {
                stack.push((val, inner));
                stack.push((body, depth));
            }
            Expr::Prim { op, args } => {
                uses.note(*op);
                stack.extend(args.iter().map(|a| (a, inner)));
            }
            Expr::Call { args, .. } | Expr::CallImport { args, .. } | Expr::Ctor { args, .. } => {
                stack.extend(args.iter().map(|a| (a, inner)));
            }
            Expr::If { cond, then, els, .. } => {
                stack.extend([(&**cond, inner), (&**then, inner), (&**els, inner)]);
            }
            Expr::Match { scrut, arms, .. } => {
                stack.push((scrut, inner));
                stack.extend(arms.iter().map(|a| (&a.body, inner)));
            }
            Expr::Par { calls, body } => {
                uses.par = true;
                stack.push((body, depth));
                stack.extend(calls.iter().flat_map(|c| &c.args).map(|a| (a, inner)));
            }
            Expr::Spawn { args, .. } => {
                uses.spawn = true;
                stack.extend(args.iter().map(|a| (a, inner)));
            }
        }
    }
    Ok(())
}

fn check_body(program: &Program, func: &Func) -> Result<(), BackendError> {
    let n = func.locals.len();
    let params = func.params as usize;
    let mut checker =
        Checker { program, func, assigned: (0..n).map(|i| i < params).collect(), in_scope: (0..n).map(|i| i < params).collect() };
    let ty = checker.expr(&func.body)?;
    expect("the body", func.ret, ty)?;
    if let Some(i) = checker.assigned.iter().position(|a| !a) {
        return Err(BackendError::new(format!("local {} is never assigned", i)));
    }
    Ok(())
}

fn expect(what: &str, expected: Ty, actual: Ty) -> Result<(), BackendError> {
    if expected == actual {
        Ok(())
    } else {
        Err(BackendError::new(format!("{} has type {:?}, expected {:?}", what, actual, expected)))
    }
}

struct Checker<'a> {
    program: &'a Program,
    func: &'a Func,
    /// Parameters, and locals some binder already assigned.
    assigned: Vec<bool>,
    /// Parameters, and locals whose binder encloses the current expression.
    in_scope: Vec<bool>,
}

impl<'a> Checker<'a> {
    /// Marks `local` assigned and in scope, returning its type.
    fn bind(&mut self, local: LocalId) -> Result<Ty, BackendError> {
        let i = local.0 as usize;
        if i >= self.func.locals.len() {
            return Err(BackendError::new(format!("binder local {} does not exist", i)));
        }
        if i < self.func.params as usize {
            return Err(BackendError::new(format!("binder assigns parameter {}", i)));
        }
        if self.assigned[i] {
            return Err(BackendError::new(format!("local {} is assigned more than once", i)));
        }
        self.assigned[i] = true;
        self.in_scope[i] = true;
        Ok(self.func.locals[i])
    }

    /// Binds `local` to a value of type `ty`.
    fn result(&mut self, local: LocalId, ty: Ty) -> Result<(), BackendError> {
        let local_ty = self.bind(local)?;
        if local_ty != ty {
            expect(&format!("the value of let {}", local.0), local_ty, ty)?;
        }
        Ok(())
    }

    /// The type of a call.
    fn call(&mut self, func: FuncId, args: &[Expr]) -> Result<Ty, BackendError> {
        let callee = self
            .program
            .funcs
            .get(func.0 as usize)
            .ok_or_else(|| BackendError::new(format!("call to function {}, which does not exist", func.0)))?;
        // Signatures are checked separately; guard the slice anyway.
        let params = callee
            .locals
            .get(..callee.params as usize)
            .ok_or_else(|| BackendError::new(format!("callee {} has more parameters than locals", callee.name)))?;
        self.args(|| format!("call to {}", callee.name), args, params)?;
        Ok(callee.ret)
    }

    fn unbind(&mut self, local: LocalId) {
        self.in_scope[local.0 as usize] = false;
    }

    fn ctor_fields(&self, ty: TypeId, ctor: u32) -> Result<&'a [Ty], BackendError> {
        let def = self.program.types.get(ty.0 as usize).ok_or_else(|| BackendError::new(format!("type {} does not exist", ty.0)))?;
        def.ctors
            .get(ctor as usize)
            .map(|c| c.fields.as_slice())
            .ok_or_else(|| BackendError::new(format!("type {} has no constructor {}", def.name, ctor)))
    }

    /// `what` describes the callee for error messages; it is only formatted on an error.
    fn args(&mut self, what: impl Fn() -> String, args: &[Expr], tys: &[Ty]) -> Result<(), BackendError> {
        if args.len() != tys.len() {
            return Err(BackendError::new(format!("{} takes {} arguments, given {}", what(), tys.len(), args.len())));
        }
        for (i, (arg, ty)) in args.iter().zip(tys).enumerate() {
            let actual = self.expr(arg)?;
            if actual != *ty {
                expect(&format!("argument {} of {}", i, what()), *ty, actual)?;
            }
        }
        Ok(())
    }

    /// The type of `e`. `Let` chains are walked in a loop so that their length does not
    /// consume stack.
    fn expr(&mut self, mut e: &Expr) -> Result<Ty, BackendError> {
        let mut bound = Vec::new();
        loop {
            match e {
                Expr::Let { local, val, body } => {
                    let val_ty = self.expr(val)?;
                    self.result(*local, val_ty)?;
                    bound.push(*local);
                    e = body;
                }
                Expr::Par { calls, body } => {
                    if calls.len() < 2 {
                        return Err(BackendError::new("a Par with fewer than two calls"));
                    }
                    let mut rets = Vec::with_capacity(calls.len());
                    for c in calls {
                        rets.push(self.call(c.func, &c.args)?);
                    }
                    for (c, ret) in calls.iter().zip(rets) {
                        self.result(c.local, ret)?;
                        bound.push(c.local);
                    }
                    e = body;
                }
                _ => break,
            }
        }
        let ty = self.non_let(e)?;
        for local in bound {
            self.unbind(local);
        }
        Ok(ty)
    }

    fn non_let(&mut self, e: &Expr) -> Result<Ty, BackendError> {
        match e {
            Expr::Local(l) => {
                let i = l.0 as usize;
                if i >= self.func.locals.len() {
                    return Err(BackendError::new(format!("local {} does not exist", i)));
                }
                if !self.in_scope[i] {
                    return Err(BackendError::new(format!("local {} is used outside its binder's scope", i)));
                }
                Ok(self.func.locals[i])
            }
            Expr::Int(_) => Ok(Ty::I64),
            Expr::Bool(_) => Ok(Ty::Bool),
            Expr::Unit => Ok(Ty::Unit),
            Expr::F64(bits) if float::bits(f64::from_bits(*bits)) != *bits => {
                Err(BackendError::new(format!("the F64 constant {:#x} is a NaN without the canonical bits", bits)))
            }
            Expr::F64(_) => Ok(Ty::F64),
            Expr::Let { .. } | Expr::Par { .. } => self.expr(e),
            Expr::Call { func, args } => self.call(*func, args),
            Expr::Spawn { func, args } => {
                let ret = self.call(*func, args)?;
                expect("the result of a spawned call", Ty::Unit, ret)?;
                Ok(Ty::Unit)
            }
            Expr::CallImport { import, args } => {
                let def = self
                    .program
                    .imports
                    .get(import.0 as usize)
                    .ok_or_else(|| BackendError::new(format!("call to import {}, which does not exist", import.0)))?;
                self.args(|| format!("call to import {}.{}", def.module, def.name), args, &def.params)?;
                Ok(def.ret)
            }
            Expr::Prim { op, args } => {
                let (params, ret) = prim_signature(*op);
                self.args(|| format!("{:?}", op), args, params)?;
                if let (PrimOp::AddOrStop | PrimOp::SubOrStop | PrimOp::MulOrStop, [_, _, text]) = (op, &args[..]) {
                    if !matches!(text, Expr::Int(at) if is_text(self.program, *at)) {
                        return Err(BackendError::new(format!("the message of {op:?} must be the literal address of a text in the data")));
                    }
                }
                if let PrimOp::Secret(k) = op {
                    if *k >= SECRET_WORDS {
                        return Err(BackendError::new(format!("{op:?} does not exist: a secret has {SECRET_WORDS} words")));
                    }
                }
                if matches!(op, PrimOp::Simd(s) if !s.exists()) {
                    return Err(BackendError::new(format!("{op:?} does not exist")));
                }
                if let PrimOp::Sys(sys) = op {
                    for (i, (arg, kind)) in args.iter().zip(sys.row().args).enumerate() {
                        if matches!(kind, SysArg::Is(n) if *arg != Expr::Int(*n)) {
                            return Err(BackendError::new(format!("argument {i} of {op:?} must be the literal the table gives")));
                        }
                    }
                }
                Ok(ret)
            }
            Expr::Ctor { ty, ctor, args } => {
                let fields = self.ctor_fields(*ty, *ctor)?;
                self.args(|| format!("constructor {} of type {}", ctor, ty.0), args, fields)?;
                Ok(Ty::Data(*ty))
            }
            Expr::If { cond, then, els, result } => {
                check_ty(self.program, *result)?;
                let c = self.expr(cond)?;
                expect("an if condition", Ty::Bool, c)?;
                let t = self.expr(then)?;
                expect("a then branch", *result, t)?;
                let f = self.expr(els)?;
                expect("an else branch", *result, f)?;
                Ok(*result)
            }
            Expr::Match { scrut, ty, arms, result } => {
                check_ty(self.program, *result)?;
                check_ty(self.program, Ty::Data(*ty))?;
                let s = self.expr(scrut)?;
                expect("a match scrutinee", Ty::Data(*ty), s)?;
                let ctors = self.program.types[ty.0 as usize].ctors.len();
                if arms.len() != ctors {
                    return Err(BackendError::new(format!("match on type {} has {} arms for {} constructors", ty.0, arms.len(), ctors)));
                }
                for (c, arm) in arms.iter().enumerate() {
                    let fields = self.ctor_fields(*ty, c as u32)?;
                    if arm.binders.len() != fields.len() {
                        return Err(BackendError::new(format!(
                            "match arm {} has {} binders for {} fields",
                            c,
                            arm.binders.len(),
                            fields.len()
                        )));
                    }
                    for (j, (binder, field)) in arm.binders.iter().zip(fields).enumerate() {
                        let bt = self.bind(*binder)?;
                        expect(&format!("binder {} of arm {}", j, c), *field, bt)?;
                    }
                    let body = self.expr(&arm.body)?;
                    expect(&format!("match arm {}", c), *result, body)?;
                    for binder in &arm.binders {
                        self.unbind(*binder);
                    }
                }
                Ok(*result)
            }
        }
    }
}
