//! The plain WebAssembly emitter, which translates the IR as it is, and the module around the
//! functions ([`assemble`]), which the optimising emitter in `wasmopt.rs` uses, too.
//!
//! The sections `Module` and `Memory` here hold for both, with these differences: optimised
//! functions may have other types than the IR gives them, only those that are still called or
//! exported are in the module, called ones before their callers, and there may be more
//! functions and globals of their own behind the ones named here ([`Shared`]).
//!
//! # Module
//!
//! Imported functions come first: the builtin host functions the program uses, in the
//! order `vow.print_i64: (i64) -> ()`, `vow.print_bytes: (i32 addr, i32 len) -> ()` and
//! `vow.abort: (i64) -> ()` (also used by `MemGrow`, which can fail) and `vow.sys: (i64
//! number, i64 x 6) -> i64` (every operation of the outside world), then every program
//! import in `ImportId` order, each parameter an `i64` and the result an `i64` or nothing.
//! IR function `f` is Wasm function `imports + f`; after them comes the `MemGrow` helper
//! when the program uses `MemGrow`, the `Fill64` helper when it uses that, then one entry function for each distinct exported
//! function with a `Bool` parameter. Exports are `main`, the program's exports in order, and
//! `memory` when there is one. There is no table.
//!
//! A host may pass any `i64` for a `Bool` parameter, while the code of a function relies on
//! 0 or 1. The entry function of `f` has the type of `f`; it replaces every `Bool` argument
//! by `arg != 0` and calls `f`. Only the host reaches it: calls inside the program, which
//! always pass 0 or 1, go to `f` directly.
//!
//! `vow.sys` receives the Linux number of an operation and its operands, followed by zeros.
//! An operand that is an address is one in the module's memory; the host reads and writes
//! only the ranges `SYS_TABLE` in `vow-ir` names, checking them.
//!
//! `vow.secret0` to `vow.secret4` are immutable globals of type `i64`, the words of `PrimOp::Secret`: random
//! numbers that the host draws for each instance. Only those the program uses are imported.
//!
//! `vow.print_bytes` receives `i32` values that the host must read as unsigned (in
//! JavaScript, `addr >>> 0`). `vow.abort` must not return (a JavaScript host throws); if
//! it does, the module executes `unreachable`.
//!
//! # Memory
//!
//! A program that uses any memory operation or has data gets one memory, of `INITIAL_MEMORY` bytes
//! (one page, or as many as its data needs) initially and at most `MAX_WASM_MEMORY` (65,535 pages), and a mutable `i64`
//! global (the first after the imported ones) holding the program-visible size in bytes, which `MemSize` reads.
//! `MemGrow(n)` (the helper) grows the global by exactly `n` and the Wasm memory by the
//! whole pages that needs; Wasm pages start zeroed and bytes past the logical size are
//! never written, so new bytes are zero. Growth past `MAX_WASM_MEMORY`, or that the engine
//! refuses, calls `vow.abort(134)`.
//!
//! An IR address is an `i64`; Wasm wants an `i32`. Every address (and the length given to
//! `print_bytes`) is mapped by `x > 0xFFFF_FFFF (unsigned) ? 0xFFFF_FFFF : x`, so an
//! address outside the 32-bit range (negative ones included) becomes `0xFFFF_FFFF`, which
//! is never inside the memory: the access traps instead of wrapping onto a valid byte.
//!
//! # Values and calls
//!
//! Every slot (see `layout`) is one `i64`, except that a value of type `F64` itself is an
//! `f64`: a float inside a data value is kept as its bits. A function's Wasm parameters are its IR
//! parameters' slots in order, and its results are its return type's slots (multi-value).
//! IR local `l` occupies consecutive Wasm locals starting at `local_base[l]`; after all IR
//! locals come scratch locals, used by `Match` (to hold the scrutinee), by `Div`, and by
//! memory operations (to hold an address while it is mapped).
//! Scratch locals are handed out by depth like a stack: an expression compiled at scratch
//! depth `s` may use scratch `s..` and leaves `0..s` alone.
//!
//! Every expression pushes its value's slots onto the operand stack, slot 0 first.
//!
//! # Threads
//!
//! In a program with a `Spawn`, a `Par` or an operation that synchronises the memory is shared and
//! imported, its size is a word in it, and there are more functions, imports and a start function;
//! see `wasmpar.rs`. The section `vow.threads` says where in the memory that of the program begins.
//!
//! # Self tail calls
//!
//! A function body is wrapped in `loop`. A call to the enclosing function in tail
//! position evaluates its arguments, stores them into the parameters, and branches back
//! to the loop, so it never grows the stack and needs no Wasm proposal.

use crate::check::Validated;
use crate::layout::Layout;
use crate::middle::in_func;
use crate::limits::{MAX_WASM_FUNCTION_BYTES, MAX_WASM_MEMORY};
use crate::resources::Resources;
use crate::wasmpar::{self, atomic, Part, Threads};
use crate::x86par::{Records, Routine, CODE, THIEF, VALUES};
use crate::BackendError;
use std::collections::HashMap;
use vow_ir::{Expr, Func, FuncId, ParCall, PrimOp, Program, Ty, MAX_SYS_ARGS, SECRET_WORDS};

/// The size of a Wasm page.
pub(crate) const PAGE: i64 = 65536;

pub(crate) mod op {
    pub const UNREACHABLE: u8 = 0x00;
    pub const LOOP: u8 = 0x03;
    pub const BLOCK: u8 = 0x02;
    pub const IF: u8 = 0x04;
    pub const ELSE: u8 = 0x05;
    pub const END: u8 = 0x0B;
    pub const BR: u8 = 0x0C;
    pub const BR_IF: u8 = 0x0D;
    pub const BR_TABLE: u8 = 0x0E;
    pub const RETURN: u8 = 0x0F;
    pub const CALL: u8 = 0x10;
    pub const DROP: u8 = 0x1A;
    pub const SELECT: u8 = 0x1B;
    pub const LOCAL_GET: u8 = 0x20;
    pub const LOCAL_SET: u8 = 0x21;
    pub const LOCAL_TEE: u8 = 0x22;
    pub const GLOBAL_GET: u8 = 0x23;
    pub const GLOBAL_SET: u8 = 0x24;
    pub const I32_LOAD: u8 = 0x28;
    pub const I64_LOAD: u8 = 0x29;
    pub const I32_LOAD8_U: u8 = 0x2D;
    pub const I64_LOAD8_U: u8 = 0x31;
    pub const I64_LOAD16_S: u8 = 0x32;
    pub const I32_LOAD16_S: u8 = 0x2E;
    pub const I64_LOAD32_S: u8 = 0x34;
    pub const I64_STORE: u8 = 0x37;
    pub const I32_STORE8: u8 = 0x3A;
    pub const I32_STORE: u8 = 0x36;
    pub const I64_STORE8: u8 = 0x3C;
    pub const I64_STORE16: u8 = 0x3D;
    pub const I64_STORE32: u8 = 0x3E;
    pub const MEMORY_SIZE: u8 = 0x3F;
    pub const MEMORY_GROW: u8 = 0x40;
    pub const I32_CONST: u8 = 0x41;
    pub const I64_CONST: u8 = 0x42;
    pub const I32_EQZ: u8 = 0x45;
    pub const I32_EQ: u8 = 0x46;
    pub const I32_NE: u8 = 0x47;
    pub const I32_LT_U: u8 = 0x49;
    pub const I32_GT_S: u8 = 0x4A;
    pub const I32_LE_S: u8 = 0x4C;
    pub const I32_GE_S: u8 = 0x4E;
    pub const I32_GE_U: u8 = 0x4F;
    pub const I32_DIV_U: u8 = 0x6E;
    pub const I64_EQZ: u8 = 0x50;
    pub const I64_EQ: u8 = 0x51;
    pub const I64_NE: u8 = 0x52;
    pub const I64_LT_S: u8 = 0x53;
    pub const I64_LT_U: u8 = 0x54;
    pub const I64_GT_S: u8 = 0x55;
    pub const I64_GT_U: u8 = 0x56;
    pub const I64_LE_S: u8 = 0x57;
    pub const I64_LE_U: u8 = 0x58;
    pub const I64_GE_S: u8 = 0x59;
    pub const I64_GE_U: u8 = 0x5A;
    pub const I32_ADD: u8 = 0x6A;
    pub const I32_SUB: u8 = 0x6B;
    pub const I32_MUL: u8 = 0x6C;
    pub const I32_AND: u8 = 0x71;
    pub const I32_OR: u8 = 0x72;
    pub const I32_XOR: u8 = 0x73;
    pub const I32_SHL: u8 = 0x74;
    pub const I32_SHR_U: u8 = 0x76;
    pub const I64_ADD: u8 = 0x7C;
    pub const I64_SUB: u8 = 0x7D;
    pub const I64_MUL: u8 = 0x7E;
    pub const I64_DIV_S: u8 = 0x7F;
    pub const I64_REM_S: u8 = 0x81;
    pub const I64_AND: u8 = 0x83;
    pub const I64_OR: u8 = 0x84;
    pub const I64_XOR: u8 = 0x85;
    pub const I64_SHL: u8 = 0x86;
    pub const I64_SHR_S: u8 = 0x87;
    pub const I64_ROTL: u8 = 0x89;
    pub const I64_SHR_U: u8 = 0x88;
    pub const I32_WRAP_I64: u8 = 0xA7;
    pub const I64_EXTEND_I32_U: u8 = 0xAD;
    pub const I64_EXTEND_I32_S: u8 = 0xAC;
    pub const I32_CTZ: u8 = 0x68;
    /// `0xFC 11 0`: `memory.fill` on memory 0.
    pub const MEMORY_FILL: [u8; 3] = [0xFC, 0x0B, 0x00];
    /// Value types.
    pub const I32: u8 = 0x7F;
    pub const I64: u8 = 0x7E;
    pub const BLOCK_EMPTY: u8 = 0x40;
    pub const F64: u8 = 0x7C;
    pub const F64_CONST: u8 = 0x44;
    pub const F64_LOAD: u8 = 0x2B;
    pub const F32_LOAD: u8 = 0x2A;
    pub const F32_STORE: u8 = 0x38;
    pub const F64_PROMOTE_F32: u8 = 0xBB;
    pub const F32_DEMOTE_F64: u8 = 0xB6;
    pub const F64_STORE: u8 = 0x39;
    pub const F64_EQ: u8 = 0x61;
    pub const F64_NE: u8 = 0x62;
    pub const F64_LT: u8 = 0x63;
    pub const F64_LE: u8 = 0x65;
    pub const F64_ABS: u8 = 0x99;
    pub const F64_NEG: u8 = 0x9A;
    pub const F64_CEIL: u8 = 0x9B;
    pub const F64_FLOOR: u8 = 0x9C;
    pub const F64_TRUNC: u8 = 0x9D;
    pub const F64_NEAREST: u8 = 0x9E;
    pub const F64_SQRT: u8 = 0x9F;
    pub const F64_ADD: u8 = 0xA0;
    pub const F64_SUB: u8 = 0xA1;
    pub const F64_MUL: u8 = 0xA2;
    pub const F64_DIV: u8 = 0xA3;
    pub const F64_MIN: u8 = 0xA4;
    pub const F64_MAX: u8 = 0xA5;
    pub const F64_CONVERT_I64_S: u8 = 0xB9;
    pub const I64_REINTERPRET_F64: u8 = 0xBD;
    pub const F64_REINTERPRET_I64: u8 = 0xBF;
    /// `0xFC 6`: `i64.trunc_sat_f64_s`, which truncates, saturates and gives 0 for NaN.
    pub const I64_TRUNC_SAT_F64_S: [u8; 2] = [0xFC, 0x06];
}

/// The Wasm types of a value of `ty`, one per slot.
pub(crate) fn values(layout: &Layout, ty: Ty) -> Vec<u8> {
    match ty {
        Ty::F64 => vec![op::F64],
        _ => vec![op::I64; layout.slots(ty) as usize],
    }
}

/// Bounds on the bytes of [`canonical_bits`] between the conversions of a float to bits
/// and back.
pub(crate) const CANONICAL_BYTES: u64 = 48;

/// Replaces the `i64` on the stack, the bits of an `f64`, by the bits a program may see of
/// it: the same, or the one pattern for NaN. Uses the `i64` local `scratch`.
fn canonical_bits(c: &mut Vec<u8>, scratch: u32) {
    let get = |c: &mut Vec<u8>, set: bool| {
        c.push(if set { op::LOCAL_SET } else { op::LOCAL_GET });
        uleb(c, u64::from(scratch));
    };
    let konst = |c: &mut Vec<u8>, v: u64| {
        c.push(op::I64_CONST);
        sleb(c, v as i64);
    };
    // if (bits & !SIGN) > INFINITY { NAN } else { bits }
    get(c, true);
    konst(c, crate::float::NAN);
    get(c, false);
    get(c, false);
    konst(c, i64::MAX as u64);
    c.push(op::I64_AND);
    konst(c, f64::INFINITY.to_bits());
    c.extend_from_slice(&[op::I64_GT_S, op::SELECT]);
}

pub(crate) fn uleb(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let byte = (v & 0x7F) as u8;
        v >>= 7;
        if v == 0 {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

pub(crate) fn sleb(out: &mut Vec<u8>, mut v: i64) {
    loop {
        let byte = (v & 0x7F) as u8;
        v >>= 7;
        let done = (v == 0 && byte & 0x40 == 0) || (v == -1 && byte & 0x40 != 0);
        if done {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

fn name(out: &mut Vec<u8>, s: &str) {
    uleb(out, s.len() as u64);
    out.extend_from_slice(s.as_bytes());
}

fn section(out: &mut Vec<u8>, id: u8, contents: &[u8]) {
    out.push(id);
    uleb(out, contents.len() as u64);
    out.extend_from_slice(contents);
}

/// Function types (parameter and result value types), numbered in order of first use so
/// that output is deterministic.
#[derive(Default)]
pub(crate) struct Types {
    list: Vec<(Vec<u8>, Vec<u8>)>,
}

impl Types {
    /// The type `(i64 × params) -> (i64 × results)`.
    pub(crate) fn index(&mut self, params: u32, results: u32) -> u32 {
        self.index_of(vec![op::I64; params as usize], vec![op::I64; results as usize])
    }

    pub(crate) fn index_of(&mut self, params: Vec<u8>, results: Vec<u8>) -> u32 {
        let t = (params, results);
        match self.list.iter().position(|u| *u == t) {
            Some(i) => i as u32,
            None => {
                self.list.push(t);
                (self.list.len() - 1) as u32
            }
        }
    }

    /// The block type of a block producing values of the types `results`.
    pub(crate) fn block_type(&mut self, out: &mut Vec<u8>, results: &[u8]) {
        match results {
            [] => out.push(op::BLOCK_EMPTY),
            [one] => out.push(*one),
            _ => {
                let index = self.index_of(vec![], results.to_vec());
                sleb(out, i64::from(index));
            }
        }
    }
}

/// Function indices the code refers to.
pub(crate) struct Indices {
    pub(crate) print_i64: u32,
    pub(crate) print_bytes: u32,
    pub(crate) abort: u32,
    pub(crate) sys: u32,
    /// The first program import.
    pub(crate) user_imports: u32,
    /// The Wasm function of each IR function, `u32::MAX` for one without code.
    pub(crate) funcs: Vec<u32>,
    /// The `Fill64` helper.
    pub(crate) fill: u32,
    /// The `MemGrow` helper.
    pub(crate) grow: u32,
    /// The first function of `Shared::extra`.
    pub(crate) extra: u32,
    /// The words of the secret that the program uses, one bit each. They are the first globals.
    pub(crate) secrets: u8,
    /// The global with the memory's size, in a module without threads.
    pub(crate) size: u32,
    pub(crate) threads: Option<Threads>,
}

impl Indices {
    /// The global of word `k` of the secret.
    pub(crate) fn secret(&self, k: u8) -> u32 {
        (self.secrets & ((1 << k) - 1)).count_ones()
    }

    /// Where the program's memory begins in the module's: what every access adds to its offset.
    pub(crate) fn base(&self) -> u32 {
        self.threads.as_ref().map_or(0, |t| t.base as u32)
    }

    /// For the code of a `Par` and what else only a module with threads has.
    pub(crate) fn threads(&self) -> &Threads {
        self.threads.as_ref().expect("a module with threads")
    }
}

pub(crate) fn emit(program: &Program, validated: &Validated) -> Result<Vec<u8>, BackendError> {
    let records = Records::for_wasm(program, &validated.layout);
    let n = program.funcs.len();
    let all: Vec<usize> = (0..n + usize::from(!records.targets.is_empty())).collect();
    assemble(program, validated, &records, &all, |index, shared, idx| {
        if index == n {
            return Ok(wasmpar::run_function(program, &validated.layout, &records, &idx.funcs));
        }
        FuncGen::new(program, &validated.layout, &records, &mut shared.types, idx, FuncId(index as u32), &program.funcs[index])
            .generate(&validated.resources[index])
    })
}

/// What function bodies add to the module.
#[derive(Default)]
pub(crate) struct Shared {
    pub(crate) types: Types,
    /// The functions whose types are not those of the program, and their types.
    pub(crate) retyped: Vec<(usize, u32)>,
    /// Functions with no counterpart in the program: their types and bodies.
    pub(crate) extra: Vec<(u32, Vec<u8>)>,
    /// The value types of the module's own mutable globals, which start as 0. They follow
    /// the imported words of the secret and then the memory's size, where there is a memory.
    globals: Vec<u8>,
    first_global: u32,
}

impl Shared {
    /// The `n`th of the module's own globals of type `ty`.
    pub(crate) fn global(&mut self, ty: u8, n: usize) -> u32 {
        let known = self.globals.iter().enumerate().filter(|g| *g.1 == ty).nth(n);
        let i = known.map(|g| g.0).unwrap_or_else(|| {
            self.globals.push(ty);
            self.globals.len() - 1
        });
        self.first_global + i as u32
    }
}

/// The module around the code of the functions in `order`, which `body` generates; every
/// function called from `order` or from outside must be in it. With records, the function after
/// those of the program is `run` (`wasmpar.rs`).
pub(crate) fn assemble(
    program: &Program,
    validated: &Validated,
    records: &Records,
    order: &[usize],
    mut body: impl FnMut(usize, &mut Shared, &Indices) -> Result<Vec<u8>, BackendError>,
) -> Result<Vec<u8>, BackendError> {
    let layout = &validated.layout;
    let uses = validated.uses;
    let size = uses.secret.count_ones();
    let mut threads = (uses.threads() || uses.sync).then(|| Threads::new(records, uses.par));
    // The globals: the imported ones, those of a thread or the memory's size, and the others.
    let mut first_global = size + u32::from(uses.memory);
    if let Some(t) = &mut threads {
        t.sleeps = size;
        t.processors = size + 1;
        t.own = size + 1 + u32::from(uses.par);
        t.me = t.own + 1;
        first_global = t.me + 1;
    }
    let mut shared = Shared { first_global, ..Shared::default() };
    let types = &mut shared.types;

    // Imports: (module, name, type), builtins first.
    let mut imports: Vec<(&str, &str, u32)> = Vec::new();
    let mut builtin = |used: bool, name: &'static str, params: Vec<u8>, results: Vec<u8>, imports: &mut Vec<(&str, &str, u32)>| {
        if used {
            imports.push(("vow", name, types.index_of(params, results)));
            imports.len() as u32 - 1
        } else {
            u32::MAX
        }
    };
    let print_i64 = builtin(uses.print_i64, "print_i64", vec![op::I64], vec![], &mut imports);
    let print_bytes = builtin(uses.print_bytes, "print_bytes", vec![op::I32, op::I32], vec![], &mut imports);
    let abort = builtin(uses.abort || uses.grow, "abort", vec![op::I64], vec![], &mut imports);
    let sys = builtin(uses.sys != 0, "sys", vec![op::I64; 1 + MAX_SYS_ARGS], vec![op::I64], &mut imports);
    if let Some(t) = &mut threads {
        t.abort = abort;
        t.cannot = builtin(true, "cannot", vec![op::I32], vec![], &mut imports);
        t.sleeping = builtin(true, "sleeping", vec![op::I32], vec![], &mut imports);
        if t.starts() {
            t.thread_spawn = imports.len() as u32;
            imports.push((THREAD_IMPORT.0, THREAD_IMPORT.1, types.index_of(vec![op::I32], vec![op::I32])));
        }
    }
    let user_imports = imports.len() as u32;
    for import in &program.imports {
        let params = import.params.iter().flat_map(|t| values(layout, *t)).collect();
        let t = types.index_of(params, values(layout, import.ret));
        imports.push((&import.module, &import.name, t));
    }
    let first = imports.len() as u32;
    let mut funcs = vec![u32::MAX; program.funcs.len() + 1];
    for (index, f) in (first..).zip(order) {
        funcs[*f] = index;
    }
    let grow = first + order.len() as u32;
    let fill = grow + u32::from(uses.grow);
    let mut extra = fill + u32::from(uses.fill);
    if let Some(t) = &mut threads {
        t.first = extra;
        t.run = funcs[program.funcs.len()];
        extra += t.count();
    }
    let idx = Indices { print_i64, print_bytes, abort, sys, user_imports, funcs, grow, fill, extra, secrets: uses.secret, size, threads };

    let slots = |tys: &[Ty]| tys.iter().flat_map(|t| values(layout, *t)).collect::<Vec<u8>>();
    let mut func_types: Vec<u32> = order
        .iter()
        .map(|f| match program.funcs.get(*f) {
            Some(f) => types.index_of(slots(&f.locals[..f.params as usize]), values(layout, f.ret)),
            None => types.index(2, 0), // `run`
        })
        .collect();

    let mut bodies = Vec::with_capacity(order.len() + 1);
    for &index in order {
        let code = body(index, &mut shared, &idx).map_err(|e| in_func(program, index, e))?;
        if index == program.funcs.len() && code.len() as u64 > MAX_WASM_FUNCTION_BYTES {
            // `validate` has a bound for every other function.
            return Err(BackendError::limit("the program starts too many different functions on threads (implementation limit)"));
        }
        bodies.push(code);
    }
    let Shared { mut types, retyped, extra, globals, .. } = shared;
    for (f, ty) in retyped {
        func_types[(idx.funcs[f] - first) as usize] = ty;
    }
    if uses.grow {
        func_types.push(types.index(1, 1));
        bodies.push(match &idx.threads {
            Some(t) => t.grow(),
            None => grow_helper(&idx),
        });
    }
    if uses.fill {
        func_types.push(types.index(3, 0));
        bodies.push(fill_helper(idx.base()));
    }
    if let Some(t) = &idx.threads {
        for (params, results, body) in t.functions(program) {
            func_types.push(types.index_of(params, results));
            bodies.push(body);
        }
    }
    for (ty, body) in extra {
        func_types.push(ty);
        bodies.push(body);
    }
    // What the host calls for each export: the function, or its entry function.
    let mut entries: HashMap<FuncId, u32> = HashMap::new();
    let mut export_index = Vec::with_capacity(program.exports.len());
    for export in &program.exports {
        let func = &program.funcs[export.func.0 as usize];
        let params = &func.locals[..func.params as usize];
        let target = idx.funcs[export.func.0 as usize];
        export_index.push(if params.contains(&Ty::Bool) || func.ret == Ty::F64 {
            *entries.entry(export.func).or_insert_with(|| {
                func_types.push(func_types[(target - first) as usize]);
                bodies.push(entry_function(params, func.ret, target));
                first + bodies.len() as u32 - 1
            })
        } else {
            target
        });
    }

    let mut module = vec![0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];

    let mut sec = Vec::new();
    uleb(&mut sec, types.list.len() as u64);
    for (params, results) in &types.list {
        sec.push(0x60);
        uleb(&mut sec, params.len() as u64);
        sec.extend_from_slice(params);
        uleb(&mut sec, results.len() as u64);
        sec.extend_from_slice(results);
    }
    section(&mut module, 1, &sec);

    if !imports.is_empty() || uses.secret != 0 {
        let mut sec = Vec::new();
        let more = idx.threads.as_ref().map_or(0, |_| 2 + u64::from(uses.par));
        uleb(&mut sec, imports.len() as u64 + u64::from(size) + more);
        for (module_name, field, t) in &imports {
            name(&mut sec, module_name);
            name(&mut sec, field);
            sec.push(0x00);
            uleb(&mut sec, u64::from(*t));
        }
        for k in (0..SECRET_WORDS).filter(|k| uses.secret >> k & 1 != 0) {
            name(&mut sec, "vow");
            name(&mut sec, &format!("secret{k}"));
            sec.extend_from_slice(&[0x03, op::I64, 0x00]); // a global that never changes
        }
        if let Some(t) = &idx.threads {
            for global in ["sleeps", "processors"].iter().take(1 + usize::from(uses.par)) {
                name(&mut sec, "vow");
                name(&mut sec, global);
                sec.extend_from_slice(&[0x03, op::I32, 0x00]);
            }
            name(&mut sec, "vow");
            name(&mut sec, "memory");
            sec.extend_from_slice(&[0x02, 0x03]); // shared, with a maximum
            uleb(&mut sec, t.initial(program) as u64);
            uleb(&mut sec, t.maximum() as u64);
        }
        section(&mut module, 2, &sec);
    }

    let mut sec = Vec::new();
    uleb(&mut sec, func_types.len() as u64);
    for t in &func_types {
        uleb(&mut sec, u64::from(*t));
    }
    section(&mut module, 3, &sec);

    let own_memory = uses.memory && idx.threads.is_none();
    let memory = uses.memory || idx.threads.is_some();
    if own_memory {
        // One memory: limits with a maximum (flag 1), in pages.
        let mut sec = Vec::new();
        uleb(&mut sec, 1);
        sec.push(0x01);
        uleb(&mut sec, (program.initial_memory() / PAGE) as u64);
        uleb(&mut sec, (MAX_WASM_MEMORY / PAGE) as u64);
        section(&mut module, 5, &sec);
    }
    let of_thread: &[u8] = if idx.threads.is_some() { &[op::I64, op::I32] } else { &[] };
    if own_memory || !of_thread.is_empty() || !globals.is_empty() {
        let mut sec = Vec::new();
        uleb(&mut sec, u64::from(own_memory) + of_thread.len() as u64 + globals.len() as u64);
        let mut global = |ty: u8, value: i64| {
            sec.extend_from_slice(&[ty, 0x01]);
            match ty {
                op::F64 => {
                    sec.push(op::F64_CONST);
                    sec.extend_from_slice(&(value as f64).to_le_bytes());
                }
                // The pairs of `wasmopt.rs`.
                0x7B => {
                    sec.extend_from_slice(&[0xFD, 0x0C]);
                    sec.extend_from_slice(&i128::from(value).to_le_bytes());
                }
                _ => {
                    sec.push(if ty == op::I64 { op::I64_CONST } else { op::I32_CONST });
                    sleb(&mut sec, value);
                }
            }
            sec.push(op::END);
        };
        if own_memory {
            // The logical size, a mutable i64.
            global(op::I64, program.initial_memory());
        }
        of_thread.iter().for_each(|ty| global(*ty, 0));
        globals.iter().for_each(|ty| global(*ty, 0));
        section(&mut module, 6, &sec);
    }

    let mut sec = Vec::new();
    let thread = idx.threads.as_ref().filter(|t| t.starts()).map(|t| t.function(Part::Thread));
    uleb(&mut sec, 1 + program.exports.len() as u64 + u64::from(memory) + u64::from(thread.is_some()));
    name(&mut sec, "main");
    sec.push(0x00);
    uleb(&mut sec, u64::from(idx.funcs[program.main.0 as usize]));
    for (export, index) in program.exports.iter().zip(&export_index) {
        name(&mut sec, &export.name);
        sec.push(0x00);
        uleb(&mut sec, u64::from(*index));
    }
    if memory {
        name(&mut sec, "memory");
        sec.push(0x02);
        uleb(&mut sec, 0);
    }
    if let Some(f) = thread {
        name(&mut sec, THREAD_EXPORT);
        sec.push(0x00);
        uleb(&mut sec, u64::from(f));
    }
    section(&mut module, 7, &sec);
    if let Some(t) = &idx.threads {
        let mut sec = Vec::new();
        uleb(&mut sec, u64::from(t.function(Part::Init)));
        section(&mut module, 8, &sec);
        if !program.data.is_empty() {
            // How many pieces of data there are, for the instructions that name them.
            let mut sec = Vec::new();
            uleb(&mut sec, program.data.len() as u64);
            section(&mut module, 12, &sec);
        }
    }

    let mut sec = Vec::new();
    uleb(&mut sec, bodies.len() as u64);
    for body in &bodies {
        uleb(&mut sec, body.len() as u64);
        sec.extend_from_slice(body);
    }
    section(&mut module, 10, &sec);

    if !program.data.is_empty() {
        // Active segments of memory 0: a constant `i32` address and the bytes. With threads
        // passive ones, which the first instance copies in.
        let mut sec = Vec::new();
        uleb(&mut sec, program.data.len() as u64);
        for (at, bytes) in &program.data {
            if idx.threads.is_some() {
                sec.push(0x01);
            } else {
                sec.extend_from_slice(&[0x00, op::I32_CONST]);
                sleb(&mut sec, *at);
                sec.push(op::END);
            }
            uleb(&mut sec, bytes.len() as u64);
            sec.extend_from_slice(bytes);
        }
        section(&mut module, 11, &sec);
    }

    if let Some(t) = &idx.threads {
        let mut sec = Vec::new();
        name(&mut sec, "vow.threads");
        sec.extend_from_slice(t.section(program).as_bytes());
        section(&mut module, 0, &sec);
    }
    Ok(module)
}

/// The names that a module with threads has besides those of `vow`: the import, and the export.
pub(crate) const THREAD_IMPORT: (&str, &str) = ("wasi", "thread-spawn");
pub(crate) const THREAD_EXPORT: &str = "wasi_thread_start";

/// The entry function the host calls instead of the exported Wasm function `target`: passes
/// the arguments on, each `Bool` normalised to 0 or 1 (any non-zero value is true), and
/// makes an `F64` result canonical. `params` are the parameters of `target`, each `I64`,
/// `F64` or `Bool` and so one slot. At most [`ENTRY_BYTES_PER_PARAM`] bytes for each
/// parameter and [`ENTRY_BYTES`] more.
fn entry_function(params: &[Ty], ret: Ty, target: u32) -> Vec<u8> {
    // No locals besides the parameters, or one `i64`.
    let mut c = if ret == Ty::F64 { vec![1, 1, op::I64] } else { vec![0] };
    for (i, ty) in params.iter().enumerate() {
        c.push(op::LOCAL_GET);
        uleb(&mut c, i as u64);
        if *ty == Ty::Bool {
            normalise_bool(&mut c);
        }
    }
    c.push(op::CALL);
    uleb(&mut c, u64::from(target));
    if ret == Ty::F64 {
        c.push(op::I64_REINTERPRET_F64);
        canonical_bits(&mut c, params.len() as u32);
        c.push(op::F64_REINTERPRET_I64);
    }
    c.push(op::END);
    c
}

/// Bounds on the size of an entry function, with its type index and body length.
pub(crate) const ENTRY_BYTES_PER_PARAM: u64 = 16;
pub(crate) const ENTRY_BYTES: u64 = 32 + CANONICAL_BYTES;

/// Replaces the `i64` on the stack, a `Bool` given by the host, by 0 if it is 0, else 1.
fn normalise_bool(c: &mut Vec<u8>) {
    c.extend_from_slice(&[op::I64_CONST, 0, op::I64_NE, op::I64_EXTEND_I32_U]);
}

/// `fill(addr: i64, words: i64, value: i64)`, the `Fill64` helper: `memory.fill` when the
/// eight bytes of the value are equal, else a loop. Traps when the range is not inside the
/// memory. The memory of the program begins at `base`.
fn fill_helper(base: u32) -> Vec<u8> {
    // Locals: the parameters 0 = addr, 1 = words, 2 = value.
    let mut c = vec![0];
    let get = |c: &mut Vec<u8>, l: u8| c.extend_from_slice(&[op::LOCAL_GET, l]);
    let set = |c: &mut Vec<u8>, l: u8| c.extend_from_slice(&[op::LOCAL_SET, l]);
    let konst = |c: &mut Vec<u8>, v: i64| {
        c.push(op::I64_CONST);
        sleb(c, v);
    };
    // if words <= 0 { return }
    get(&mut c, 1);
    konst(&mut c, 0);
    c.extend_from_slice(&[op::I64_LE_S, op::IF, op::BLOCK_EMPTY, op::RETURN, op::END]);
    // if addr >u 2^32 - 1 | words > 2^29 - 1 { trap }   (so that both fit an i32 below)
    get(&mut c, 0);
    konst(&mut c, 0xFFFF_FFFF - i64::from(base));
    c.push(op::I64_GT_U);
    get(&mut c, 1);
    konst(&mut c, (1 << 29) - 1);
    c.extend_from_slice(&[op::I64_GT_S, op::I32_OR, op::IF, op::BLOCK_EMPTY, op::UNREACHABLE, op::END]);
    // if value == (value & 0xFF) * 0x0101010101010101
    get(&mut c, 2);
    get(&mut c, 2);
    konst(&mut c, 0xFF);
    c.push(op::I64_AND);
    konst(&mut c, 0x0101_0101_0101_0101);
    c.extend_from_slice(&[op::I64_MUL, op::I64_EQ, op::IF, op::BLOCK_EMPTY]);
    // With threads: if (base + addr + 8 * words + 65535) >> 16 >u memory.size { memory.grow(0) }
    // V8 compares the end of a `memory.fill` with the size that the instance knew last, which can be the one from before
    // another thread made the memory larger: it hears of that when it next begins a function or a round of a loop. Its `memory.size` gives that one, too, and growing by nothing is what makes
    // it look again. In an engine that has the size right, only a fill that traps comes here.
    if base != 0 {
        get(&mut c, 0);
        konst(&mut c, i64::from(base) + PAGE - 1);
        c.push(op::I64_ADD);
        get(&mut c, 1);
        konst(&mut c, 3);
        c.extend_from_slice(&[op::I64_SHL, op::I64_ADD]);
        konst(&mut c, 16);
        c.extend_from_slice(&[op::I64_SHR_U, op::MEMORY_SIZE, 0, op::I64_EXTEND_I32_U, op::I64_GT_U]);
        c.extend_from_slice(&[op::IF, op::BLOCK_EMPTY, op::I32_CONST, 0, op::MEMORY_GROW, 0, op::DROP, op::END]);
    }
    // memory.fill(addr, value, 8 * words), which looks at the low byte of the value
    get(&mut c, 0);
    c.push(op::I32_WRAP_I64);
    if base != 0 {
        c.push(op::I32_CONST);
        sleb(&mut c, i64::from(base));
        c.push(op::I32_ADD);
    }
    get(&mut c, 2);
    c.push(op::I32_WRAP_I64);
    get(&mut c, 1);
    konst(&mut c, 3);
    c.extend_from_slice(&[op::I64_SHL, op::I32_WRAP_I64]);
    c.extend_from_slice(&op::MEMORY_FILL);
    // else loop { mem[addr] = value; addr += 8; words -= 1; if words != 0 { continue } }
    c.extend_from_slice(&[op::ELSE, op::LOOP, op::BLOCK_EMPTY]);
    get(&mut c, 0);
    c.push(op::I32_WRAP_I64);
    get(&mut c, 2);
    c.extend_from_slice(&[op::I64_STORE, 0]);
    uleb(&mut c, u64::from(base));
    get(&mut c, 0);
    konst(&mut c, 8);
    c.push(op::I64_ADD);
    set(&mut c, 0);
    get(&mut c, 1);
    konst(&mut c, 1);
    c.push(op::I64_SUB);
    set(&mut c, 1);
    get(&mut c, 1);
    konst(&mut c, 0);
    c.extend_from_slice(&[op::I64_NE, op::IF, op::BLOCK_EMPTY, op::BR, 1, op::END]);
    c.extend_from_slice(&[op::END, op::END, op::END]);
    c
}

/// `grow(n: i64) -> i64`, the `MemGrow` helper: returns the old logical size and grows it
/// by `n`, committing whole pages; `n == 0` changes nothing; `n < 0` or growth beyond
/// `MAX_WASM_MEMORY` or beyond what the engine grants calls `vow.abort(134)`.
fn grow_helper(idx: &Indices) -> Vec<u8> {
    // Locals: 0 = n (the parameter), 1 = old size, 2 = new size, 3 = pages to add.
    let mut c = vec![1, 3, op::I64];
    let get = |c: &mut Vec<u8>, l: u8| c.extend_from_slice(&[op::LOCAL_GET, l]);
    let set = |c: &mut Vec<u8>, l: u8| c.extend_from_slice(&[op::LOCAL_SET, l]);
    let konst = |c: &mut Vec<u8>, v: i64| {
        c.push(op::I64_CONST);
        sleb(c, v);
    };
    let abort_134 = |c: &mut Vec<u8>| {
        c.extend_from_slice(&[op::IF, op::BLOCK_EMPTY, op::I64_CONST]);
        sleb(c, 134);
        c.push(op::CALL);
        uleb(c, u64::from(idx.abort));
        c.extend_from_slice(&[op::UNREACHABLE, op::END]);
    };
    c.extend_from_slice(&[op::GLOBAL_GET, idx.size as u8]);
    set(&mut c, 1);
    // if n == 0 { return old }
    get(&mut c, 0);
    c.extend_from_slice(&[op::I64_EQZ, op::IF, op::BLOCK_EMPTY]);
    get(&mut c, 1);
    c.extend_from_slice(&[op::RETURN, op::END]);
    // if n < 0 | n > MAX - old { abort(134) }   (old <= MAX, so no overflow)
    get(&mut c, 0);
    konst(&mut c, 0);
    c.push(op::I64_LT_S);
    get(&mut c, 0);
    konst(&mut c, MAX_WASM_MEMORY);
    get(&mut c, 1);
    c.extend_from_slice(&[op::I64_SUB, op::I64_GT_S, op::I32_OR]);
    abort_134(&mut c);
    // new = old + n; pages = ceil(new / PAGE) - memory.size
    get(&mut c, 1);
    get(&mut c, 0);
    c.push(op::I64_ADD);
    set(&mut c, 2);
    get(&mut c, 2);
    konst(&mut c, PAGE - 1);
    c.push(op::I64_ADD);
    konst(&mut c, 16);
    c.extend_from_slice(&[op::I64_SHR_U, op::MEMORY_SIZE, 0, op::I64_EXTEND_I32_U, op::I64_SUB]);
    set(&mut c, 3);
    // if pages > 0 { if memory.grow(pages) == -1 { abort(134) } }
    get(&mut c, 3);
    konst(&mut c, 0);
    c.extend_from_slice(&[op::I64_GT_S, op::IF, op::BLOCK_EMPTY]);
    get(&mut c, 3);
    c.extend_from_slice(&[op::I32_WRAP_I64, op::MEMORY_GROW, 0, op::I32_CONST, 0x7F, op::I32_EQ]);
    abort_134(&mut c);
    c.push(op::END);
    // size = new; old
    get(&mut c, 2);
    c.extend_from_slice(&[op::GLOBAL_SET, idx.size as u8]);
    get(&mut c, 1);
    c.push(op::END);
    c
}

struct FuncGen<'a> {
    program: &'a Program,
    layout: &'a Layout,
    records: &'a Records,
    types: &'a mut Types,
    idx: &'a Indices,
    fid: FuncId,
    func: &'a Func,
    /// First Wasm local of each IR local.
    local_base: Vec<u32>,
    /// Wasm locals used by IR locals (parameters included); scratch starts here.
    fixed: u32,
    /// Scratch locals used so far (the high-water mark).
    scratch_used: u32,
    /// Structured control constructs open inside the function's loop; `br depth` targets
    /// the loop.
    depth: u32,
    code: Vec<u8>,
}

impl<'a> FuncGen<'a> {
    fn new(
        program: &'a Program,
        layout: &'a Layout,
        records: &'a Records,
        types: &'a mut Types,
        idx: &'a Indices,
        fid: FuncId,
        func: &'a Func,
    ) -> Self {
        let mut local_base = Vec::with_capacity(func.locals.len());
        let mut next = 0u32;
        for ty in &func.locals {
            local_base.push(next);
            next += layout.slots(*ty);
        }
        FuncGen {
            program,
            layout,
            records,
            types,
            idx,
            fid,
            func,
            local_base,
            fixed: next,
            scratch_used: 0,
            depth: 0,
            code: Vec::new(),
        }
    }

    /// The function body. `bounds` is what `validate` measured; exceeding it would be a
    /// bug in `resources`, reported as an internal error.
    fn generate(mut self, bounds: &Resources) -> Result<Vec<u8>, BackendError> {
        let ret = values(self.layout, self.func.ret);
        self.code.push(op::LOOP);
        self.types.block_type(&mut self.code, &ret);
        self.expr(&self.func.body, true, 0)?;
        self.code.push(op::END);
        self.code.push(op::END);

        // The locals after the parameters, in runs of one type; the scratch locals are last.
        let mut runs: Vec<(u64, u8)> = Vec::new();
        let locals = self.func.locals[self.func.params as usize..].iter().flat_map(|t| values(self.layout, *t));
        for t in locals.chain(std::iter::repeat_n(op::I64, self.scratch_used as usize)) {
            match runs.last_mut() {
                Some((n, last)) if *last == t => *n += 1,
                _ => runs.push((1, t)),
            }
        }
        let mut body = Vec::with_capacity(self.code.len() + 8);
        uleb(&mut body, runs.len() as u64);
        for (n, t) in runs {
            uleb(&mut body, n);
            body.push(t);
        }
        body.extend_from_slice(&self.code);
        if u64::from(self.scratch_used) > bounds.scratch || body.len() as u64 > bounds.wasm_bytes {
            return Err(BackendError::new(format!(
                "internal error: Wasm function exceeds its measured bounds \
                 (scratch {} > {} or bytes {} > {})",
                self.scratch_used,
                bounds.scratch,
                body.len(),
                bounds.wasm_bytes
            )));
        }
        Ok(body)
    }

    fn local_get(&mut self, index: u32) {
        self.code.push(op::LOCAL_GET);
        uleb(&mut self.code, u64::from(index));
    }

    fn local_set(&mut self, index: u32) {
        self.code.push(op::LOCAL_SET);
        uleb(&mut self.code, u64::from(index));
    }

    fn call(&mut self, index: u32) {
        self.code.push(op::CALL);
        uleb(&mut self.code, u64::from(index));
    }

    /// Pushes the `i32` address for the `i64` in `local`: the value itself when it is
    /// below 2^32 (unsigned), else `0xFFFF_FFFF`, which is never inside the memory.
    fn address(&mut self, local: u32) {
        self.i64_const(0xFFFF_FFFF);
        self.local_get(local);
        self.local_get(local);
        self.i64_const(0xFFFF_FFFF);
        self.code.push(op::I64_GT_U);
        self.code.push(op::SELECT);
        self.code.push(op::I32_WRAP_I64);
    }

    /// An access whose memarg is (alignment 1, offset 0), in the program's memory.
    fn memory_op(&mut self, opcode: u8) {
        self.code.extend_from_slice(&[opcode, 0]);
        uleb(&mut self.code, u64::from(self.idx.base()));
    }

    /// The same for an atomic access of a word.
    fn atomic_op(&mut self, opcode: u8) {
        self.code.extend_from_slice(&[atomic::PREFIX, opcode, atomic::align(opcode)]);
        uleb(&mut self.code, u64::from(self.idx.base()));
    }

    fn i64_const(&mut self, v: i64) {
        self.code.push(op::I64_CONST);
        sleb(&mut self.code, v);
    }

    /// The Wasm local of scratch slot `s`, recording the high-water mark.
    fn scratch(&mut self, s: u32) -> u32 {
        self.scratch_used = self.scratch_used.max(s + 1);
        self.fixed + s
    }

    /// Opens an `if` whose branches produce values of the Wasm types `results`; the
    /// condition (an i64 that is 0 or 1) is on the stack.
    fn open_if(&mut self, results: Vec<u8>) {
        self.code.push(op::I32_WRAP_I64);
        self.code.push(op::IF);
        self.types.block_type(&mut self.code, &results);
        self.depth += 1;
    }

    fn close(&mut self) {
        self.code.push(op::END);
        self.depth -= 1;
    }

    /// Pushes the value of `e`. `tail`: `e` is in tail position. `sd`: scratch depth.
    fn expr(&mut self, mut e: &'a Expr, tail: bool, sd: u32) -> Result<(), BackendError> {
        loop {
            match e {
                Expr::Let { local, val, body } => {
                    self.expr(val, false, sd)?;
                    self.bind(local.0 as usize);
                    e = body;
                }
                Expr::Par { calls, body } => {
                    self.par(calls, sd)?;
                    e = body;
                }
                _ => break,
            }
        }
        match e {
            Expr::Let { .. } | Expr::Par { .. } => unreachable!("consumed above"),
            Expr::Local(l) => {
                let base = self.local_base[l.0 as usize];
                for s in 0..self.layout.slots(self.func.locals[l.0 as usize]) {
                    self.local_get(base + s);
                }
            }
            Expr::Int(n) => self.i64_const(*n),
            Expr::Bool(b) => self.i64_const(i64::from(*b)),
            Expr::Unit => {}
            Expr::F64(bits) => {
                self.code.push(op::F64_CONST);
                self.code.extend_from_slice(&bits.to_le_bytes());
            }
            Expr::Call { func, args } => {
                for arg in args {
                    self.expr(arg, false, sd)?;
                }
                if tail && *func == self.fid {
                    let param_slots: u32 =
                        self.func.locals[..self.func.params as usize].iter().map(|t| self.layout.slots(*t)).sum();
                    for s in (0..param_slots).rev() {
                        self.local_set(s);
                    }
                    self.code.push(op::BR);
                    uleb(&mut self.code, u64::from(self.depth));
                } else {
                    self.call(self.idx.funcs[func.0 as usize]);
                }
            }
            Expr::Spawn { func, args } => {
                let n = self.arguments(*func, args, sd)?;
                let record = self.scratch(sd + n);
                self.call(self.idx.threads().routine(Routine::Fresh));
                self.local_set(record);
                self.fill_record(record, 0, *func, sd, n)?;
                self.local_get(record);
                self.call(self.idx.threads().routine(Routine::Start));
            }
            Expr::CallImport { import, args } => {
                for (arg, ty) in args.iter().zip(&self.program.imports[import.0 as usize].params) {
                    self.expr(arg, false, sd)?;
                    if *ty == Ty::F64 {
                        self.code.push(op::I64_REINTERPRET_F64);
                        let s = self.scratch(sd);
                        canonical_bits(&mut self.code, s);
                        self.code.push(op::F64_REINTERPRET_I64);
                    }
                }
                self.call(self.idx.user_imports + import.0);
                if self.program.imports[import.0 as usize].ret == Ty::Bool {
                    normalise_bool(&mut self.code);
                }
            }
            Expr::Prim { op: PrimOp::Sys(op), args } => {
                self.i64_const(op.row().number);
                for arg in args {
                    self.expr(arg, false, sd)?;
                }
                for _ in args.len()..MAX_SYS_ARGS {
                    self.i64_const(0);
                }
                self.call(self.idx.sys);
            }
            Expr::Prim { op, args } => {
                for arg in args {
                    self.expr(arg, false, sd)?;
                }
                self.prim(*op, sd);
            }
            Expr::Ctor { ty, ctor, args } => {
                self.i64_const(i64::from(*ctor));
                let fields = &self.program.types[ty.0 as usize].ctors[*ctor as usize].fields;
                let mut used = 1;
                for (arg, field) in args.iter().zip(fields) {
                    self.expr(arg, false, sd)?;
                    if *field == Ty::F64 {
                        self.code.push(op::I64_REINTERPRET_F64);
                    }
                    used += self.layout.slots(*field);
                }
                for _ in used..self.layout.slots(Ty::Data(*ty)) {
                    self.i64_const(0);
                }
            }
            Expr::If { cond, then, els, result } => {
                self.expr(cond, false, sd)?;
                self.open_if(values(self.layout, *result));
                self.expr(then, tail, sd)?;
                self.code.push(op::ELSE);
                self.expr(els, tail, sd)?;
                self.close();
            }
            Expr::Match { scrut, ty, arms, result } => {
                // Store the scrutinee in scratch `sd..sd + k`; the arms use scratch above.
                self.expr(scrut, false, sd)?;
                let k = self.layout.slots(Ty::Data(*ty));
                for s in (0..k).rev() {
                    let local = self.scratch(sd + s);
                    self.local_set(local);
                }
                let tag = self.fixed + sd;
                let results = values(self.layout, *result);
                let last = arms.len() - 1;
                // `if tag == 0 { arm 0 } else if tag == 1 { arm 1 } ... else { last arm }`
                for (c, arm) in arms.iter().enumerate() {
                    if c < last {
                        self.local_get(tag);
                        self.i64_const(c as i64);
                        self.code.push(op::I64_EQ);
                        self.code.push(op::I64_EXTEND_I32_U);
                        self.open_if(results.clone());
                    }
                    let fields = &self.program.types[ty.0 as usize].ctors[c].fields;
                    for (j, (binder, field)) in arm.binders.iter().zip(fields).enumerate() {
                        let from = self.fixed + sd + self.layout.field_offset(*ty, c as u32, j);
                        let to = self.local_base[binder.0 as usize];
                        for s in 0..self.layout.slots(*field) {
                            self.local_get(from + s);
                            if *field == Ty::F64 {
                                self.code.push(op::F64_REINTERPRET_I64);
                            }
                            self.local_set(to + s);
                        }
                    }
                    self.expr(&arm.body, tail, sd + k)?;
                    if c < last {
                        self.code.push(op::ELSE);
                    }
                }
                for _ in 0..last {
                    self.close();
                }
            }
        }
        Ok(())
    }

    /// Stores the value on the stack in IR local `l`.
    fn bind(&mut self, l: usize) {
        let base = self.local_base[l];
        for s in (0..self.layout.slots(self.func.locals[l])).rev() {
            self.local_set(base + s);
        }
    }

    /// Puts the arguments of `func` into the scratch locals from `sd` on, floats as their bits.
    /// Returns how many there are.
    fn arguments(&mut self, func: FuncId, args: &'a [Expr], sd: u32) -> Result<u32, BackendError> {
        for arg in args {
            self.expr(arg, false, sd)?;
        }
        let types = self.parameters(func);
        for (s, ty) in types.iter().enumerate().rev() {
            if *ty == op::F64 {
                self.code.push(op::I64_REINTERPRET_F64);
            }
            let local = self.scratch(sd + s as u32);
            self.local_set(local);
        }
        Ok(types.len() as u32)
    }

    /// The Wasm types of the parameters of `func`.
    fn parameters(&self, func: FuncId) -> Vec<u8> {
        let f = &self.program.funcs[func.0 as usize];
        f.locals[..f.params as usize].iter().flat_map(|t| values(self.layout, *t)).collect()
    }

    /// Calls `func` with the arguments that `arguments` put at `sd`; the result goes to IR local `to`.
    fn call_with(&mut self, func: FuncId, sd: u32, to: usize) {
        for (s, ty) in self.parameters(func).into_iter().enumerate() {
            let local = self.scratch(sd + s as u32);
            self.local_get(local);
            if ty == op::F64 {
                self.code.push(op::F64_REINTERPRET_I64);
            }
        }
        self.call(self.idx.funcs[func.0 as usize]);
        self.bind(to);
    }

    /// A word at an offset of the record whose address is in the local `record`.
    fn record_op(&mut self, opcode: u8, offset: i32) {
        self.code.extend_from_slice(&[opcode, 0]);
        uleb(&mut self.code, offset as u64);
    }

    fn record_address(&mut self, record: u32) {
        self.local_get(record);
        self.code.push(op::I32_WRAP_I64);
    }

    /// Writes the call of `func` with the `n` arguments at `sd` to the record at offset `at`.
    fn fill_record(&mut self, record: u32, at: i32, func: FuncId, sd: u32, n: u32) -> Result<(), BackendError> {
        for (offset, value) in [(CODE, self.records.code(func)), (THIEF, 0)] {
            self.record_address(record);
            self.i64_const(value);
            self.record_op(op::I64_STORE, at + offset);
        }
        for s in 0..n {
            self.record_address(record);
            let local = self.scratch(sd + s);
            self.local_get(local);
            self.record_op(op::I64_STORE, at + VALUES + 8 * s as i32);
        }
        Ok(())
    }

    /// A `Par`; see `mir.rs`, which makes the same steps.
    fn par(&mut self, calls: &'a [ParCall], sd: u32) -> Result<(), BackendError> {
        let mut next = sd;
        let mut args = Vec::new();
        for c in calls {
            args.push(next);
            next += self.arguments(c.func, &c.args, next)?;
        }
        args.push(next);
        let record = self.scratch(next);
        let size = self.records.size;
        let at = |i: usize| (calls.len() - 1 - i) as i32 * size;
        let routine = |s: &mut Self, r: Routine| s.call(s.idx.threads().routine(r));
        self.i64_const(calls.len() as i64 - 1);
        routine(self, Routine::Open);
        self.local_set(record);
        self.local_get(record);
        self.code.extend_from_slice(&[op::I64_EQZ, op::IF, op::BLOCK_EMPTY]);
        for (i, c) in calls.iter().enumerate() {
            self.call_with(c.func, args[i], c.local.0 as usize);
        }
        self.code.push(op::ELSE);
        for (i, c) in calls.iter().enumerate().skip(1) {
            self.fill_record(record, at(i), c.func, args[i], args[i + 1] - args[i])?;
        }
        self.i64_const(calls.len() as i64 - 1);
        routine(self, Routine::Push);
        self.call_with(calls[0].func, args[0], calls[0].local.0 as usize);
        for (i, c) in calls.iter().enumerate().skip(1) {
            let to = c.local.0 as usize;
            routine(self, Routine::Pop);
            self.code.extend_from_slice(&[op::I64_EQZ, op::IF, op::BLOCK_EMPTY]);
            self.local_get(record);
            self.i64_const(at(i).into());
            self.code.push(op::I64_ADD);
            routine(self, Routine::Await);
            for (s, ty) in values(self.layout, self.func.locals[to]).into_iter().enumerate() {
                self.record_address(record);
                self.record_op(op::I64_LOAD, at(i) + VALUES + 8 * s as i32);
                if ty == op::F64 {
                    self.code.push(op::F64_REINTERPRET_I64);
                }
                self.local_set(self.local_base[to] + s as u32);
            }
            self.code.push(op::ELSE);
            self.call_with(c.func, args[i], to);
            self.code.push(op::END);
        }
        self.code.push(op::END);
        Ok(())
    }

    /// The operands are on the stack.
    fn prim(&mut self, op: PrimOp, sd: u32) {
        match op {
            PrimOp::Add => self.code.push(op::I64_ADD),
            PrimOp::Sub => self.code.push(op::I64_SUB),
            PrimOp::Mul => self.code.push(op::I64_MUL),
            PrimOp::Div => {
                // `i64.div_s` traps on MIN / -1, so: `if b == -1 { 0 - a } else { a / b }`.
                let (a, b) = (self.scratch(sd), self.scratch(sd + 1));
                self.local_set(b);
                self.local_set(a);
                self.local_get(b);
                self.i64_const(-1);
                self.code.push(op::I64_EQ);
                self.code.push(op::I64_EXTEND_I32_U);
                self.open_if(vec![op::I64]);
                self.i64_const(0);
                self.local_get(a);
                self.code.push(op::I64_SUB);
                self.code.push(op::ELSE);
                self.local_get(a);
                self.local_get(b);
                self.code.push(op::I64_DIV_S);
                self.close();
            }
            // `i64.rem_s` does not trap on MIN % -1; it gives 0, as the IR requires.
            PrimOp::Rem => self.code.push(op::I64_REM_S),
            PrimOp::And => self.code.push(op::I64_AND),
            PrimOp::Or => self.code.push(op::I64_OR),
            PrimOp::Xor => self.code.push(op::I64_XOR),
            // Wasm shifts take the count modulo 64, as the IR does.
            PrimOp::Shl => self.code.push(op::I64_SHL),
            PrimOp::ShrU => self.code.push(op::I64_SHR_U),
            PrimOp::ShrS => self.code.push(op::I64_SHR_S),
            PrimOp::Eq | PrimOp::Lt | PrimOp::Le => {
                self.code.push(match op {
                    PrimOp::Eq => op::I64_EQ,
                    PrimOp::Lt => op::I64_LT_S,
                    _ => op::I64_LE_S,
                });
                self.code.push(op::I64_EXTEND_I32_U);
            }
            PrimOp::PrintI64 => self.call(self.idx.print_i64),
            PrimOp::Load64 | PrimOp::Load8 | PrimOp::Load16 | PrimOp::Load32 => {
                let a = self.scratch(sd);
                self.local_set(a);
                self.address(a);
                self.memory_op(match op {
                    PrimOp::Load64 => op::I64_LOAD,
                    PrimOp::Load16 => op::I64_LOAD16_S,
                    PrimOp::Load32 => op::I64_LOAD32_S,
                    _ => op::I64_LOAD8_U,
                });
            }
            PrimOp::Store64 | PrimOp::Store8 | PrimOp::Store16 | PrimOp::Store32 => {
                let (a, v) = (self.scratch(sd), self.scratch(sd + 1));
                self.local_set(v);
                self.local_set(a);
                self.address(a);
                self.local_get(v);
                self.memory_op(match op {
                    PrimOp::Store64 => op::I64_STORE,
                    PrimOp::Store16 => op::I64_STORE16,
                    PrimOp::Store32 => op::I64_STORE32,
                    _ => op::I64_STORE8,
                });
            }
            PrimOp::PrintBytes => {
                let (a, n) = (self.scratch(sd), self.scratch(sd + 1));
                self.local_set(n);
                self.local_set(a);
                self.address(a);
                self.address(n);
                self.call(self.idx.print_bytes);
            }
            PrimOp::MemSize if self.idx.threads.is_some() => self.code.extend_from_slice(&wasmpar::memory_size()),
            PrimOp::MemSize => self.code.extend_from_slice(&[op::GLOBAL_GET, self.idx.size as u8]),
            PrimOp::Secret(k) => self.code.extend_from_slice(&[op::GLOBAL_GET, self.idx.secret(k) as u8]),
            PrimOp::MemGrow => self.call(self.idx.grow),
            PrimOp::Fill64 => self.call(self.idx.fill),
            PrimOp::Sys(_) => unreachable!("compiled by `expr`"),
            PrimOp::MulHigh => unreachable!("`wide::in_halves` replaced it"),
            PrimOp::Lock => self.call(self.idx.threads().routine(Routine::Lock)),
            PrimOp::Unlock => self.call(self.idx.threads().routine(Routine::Unlock)),
            PrimOp::Wait => self.call(self.idx.threads().routine(Routine::Wait)),
            PrimOp::Wake => self.call(self.idx.threads().routine(Routine::Wake)),
            PrimOp::Own | PrimOp::SetOwn => {
                self.code.push(if op == PrimOp::Own { op::GLOBAL_GET } else { op::GLOBAL_SET });
                uleb(&mut self.code, u64::from(self.idx.threads().own));
            }
            // Where nothing starts a thread, there is no other that could write the word.
            PrimOp::LoadWord if self.idx.threads.is_none() => self.prim(PrimOp::Load64, sd),
            PrimOp::StoreWord if self.idx.threads.is_none() => self.prim(PrimOp::Store64, sd),
            PrimOp::LoadWord => {
                let a = self.scratch(sd);
                self.local_set(a);
                self.address(a);
                self.atomic_op(atomic::I64_LOAD);
            }
            PrimOp::StoreWord => {
                let (a, v) = (self.scratch(sd), self.scratch(sd + 1));
                self.local_set(v);
                self.local_set(a);
                self.address(a);
                self.local_get(v);
                self.atomic_op(atomic::I64_STORE);
            }
            PrimOp::Abort => {
                self.call(self.idx.abort);
                self.code.push(op::UNREACHABLE);
            }
            PrimOp::FAdd => self.code.push(op::F64_ADD),
            PrimOp::FSub => self.code.push(op::F64_SUB),
            PrimOp::FMul => self.code.push(op::F64_MUL),
            PrimOp::FDiv => self.code.push(op::F64_DIV),
            // As the IR: NaN if either is, and -0.0 below 0.0.
            PrimOp::FMin => self.code.push(op::F64_MIN),
            PrimOp::FMax => self.code.push(op::F64_MAX),
            PrimOp::FSqrt => self.code.push(op::F64_SQRT),
            PrimOp::FAbs => self.code.push(op::F64_ABS),
            PrimOp::FNeg => self.code.push(op::F64_NEG),
            PrimOp::FFloor => self.code.push(op::F64_FLOOR),
            PrimOp::FCeil => self.code.push(op::F64_CEIL),
            PrimOp::FTrunc => self.code.push(op::F64_TRUNC),
            PrimOp::FNearest => self.code.push(op::F64_NEAREST),
            PrimOp::FRound32 => self.code.extend_from_slice(&[op::F32_DEMOTE_F64, op::F64_PROMOTE_F32]),
            PrimOp::FEq | PrimOp::FLt | PrimOp::FLe => {
                self.code.push(match op {
                    PrimOp::FEq => op::F64_EQ,
                    PrimOp::FLt => op::F64_LT,
                    _ => op::F64_LE,
                });
                self.code.push(op::I64_EXTEND_I32_U);
            }
            PrimOp::FFromI64 => self.code.push(op::F64_CONVERT_I64_S),
            PrimOp::FToI64 => self.code.extend_from_slice(&op::I64_TRUNC_SAT_F64_S),
            PrimOp::FFromBits => self.code.push(op::F64_REINTERPRET_I64),
            PrimOp::FToBits => {
                self.code.push(op::I64_REINTERPRET_F64);
                let s = self.scratch(sd);
                canonical_bits(&mut self.code, s);
            }
            PrimOp::FLoad => {
                let a = self.scratch(sd);
                self.local_set(a);
                self.address(a);
                self.memory_op(op::F64_LOAD);
            }
            PrimOp::FLoad32 => {
                let a = self.scratch(sd);
                self.local_set(a);
                self.address(a);
                self.memory_op(op::F32_LOAD);
                self.code.push(op::F64_PROMOTE_F32);
            }
            PrimOp::FStore32 => {
                self.code.push(op::I64_REINTERPRET_F64);
                let (a, v) = (self.scratch(sd), self.scratch(sd + 1));
                self.local_set(v);
                self.local_set(a);
                self.address(a);
                self.local_get(v);
                self.code.extend_from_slice(&[op::F64_REINTERPRET_I64, op::F32_DEMOTE_F64]);
                self.memory_op(op::F32_STORE);
            }
            PrimOp::FStore => {
                self.code.push(op::I64_REINTERPRET_F64);
                self.prim(PrimOp::Store64, sd);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One thread makes the memory larger, and another waits for the address and fills what is new, 900 times. The helper is
    /// part of the function that waits, as an engine may make it, so between the two there is no beginning of a function or of
    /// a round of a loop, which is where V8 hears of a new size. Without the look at `memory.size` it traps some 400 times.
    #[test]
    fn a_fill_sees_memory_that_another_thread_made() {
        const BASE: u32 = 65536;
        // `fill(addr, words, value)` with `addr` from the word at 0, for which it looks 200 times in a row.
        let mut fill = vec![0, op::LOOP, op::BLOCK_EMPTY, op::BLOCK, op::BLOCK_EMPTY];
        for _ in 0..200 {
            // i64.atomic.load
            fill.extend_from_slice(&[op::I32_CONST, 0, 0xFE, 0x11, 3, 0, op::LOCAL_TEE, 0, op::I64_CONST, 0, op::I64_NE, 0x0D, 0]);
        }
        fill.extend_from_slice(&[op::BR, 1, op::END, op::END]);
        let helper = fill_helper(BASE);
        assert_eq!(helper[0], 0, "no locals");
        fill.extend_from_slice(&helper[1..]);
        let grow = vec![0, op::I32_CONST, 1, op::MEMORY_GROW, 0, op::END];
        let section = |id: u8, content: &[u8]| {
            let mut s = vec![id];
            uleb(&mut s, content.len() as u64);
            s.extend_from_slice(content);
            s
        };
        let mut code = vec![2];
        for body in [grow, fill] {
            uleb(&mut code, body.len() as u64);
            code.extend(body);
        }
        let module = [
            b"\0asm\x01\0\0\0".to_vec(),
            section(1, &[2, 0x60, 0, 1, op::I32, 0x60, 3, op::I64, op::I64, op::I64, 0]),
            section(2, &[1, 0, 1, b'm', 2, 3, 2, 0xE8, 0x07]), // a shared memory of 2 to 1000 pages
            section(3, &[2, 0, 1]),
            section(7, &[2, 4, b'g', b'r', b'o', b'w', 0, 0, 4, b'f', b'i', b'l', b'l', 0, 1]),
            section(10, &code),
        ]
        .concat();
        let script = "
            const { Worker, isMainThread, workerData, parentPort } = require('node:worker_threads');
            const start = ({ bytes, memory }) => ({ x: new WebAssembly.Instance(new WebAssembly.Module(bytes), { '': { m: memory } }).exports, at: new BigInt64Array(memory.buffer) });
            if (isMainThread) {
              const data = { bytes: Buffer.from(process.argv[1], 'hex'), memory: new WebAssembly.Memory({ initial: 2, maximum: 1000, shared: true }) };
              const { x, at } = start(data), worker = new Worker(process.argv[2], { eval: true, workerData: data });
              worker.on('error', (e) => { console.log(String(e)); process.exit(1); });
              worker.on('message', (traps) => {
                if (traps !== 'ready') { console.log(`${traps} traps`); process.exit(0); }
                for (let i = 0; i < 900; i++) {
                  const page = x.grow();
                  for (let wait = 0; wait < 3000; wait++);
                  Atomics.store(at, 0, BigInt((page - 1) * 65536 + 100));
                  while (Atomics.load(at, 0) !== 0n);
                }
              });
            } else {
              const { x, at } = start(workerData);
              let traps = 0;
              parentPort.postMessage('ready');
              for (let i = 0; i < 900; i++) {
                try { x.fill(0n, 8n, 0n); } catch { traps++; }
                Atomics.store(at, 0, 0n);
              }
              parentPort.postMessage(traps);
            }";
        let hex: String = module.iter().map(|b| format!("{b:02x}")).collect();
        let Ok(out) = std::process::Command::new("node").args(["-e", script, &hex, script]).output() else {
            println!("skipped: node is not installed");
            return;
        };
        assert_eq!(String::from_utf8_lossy(&out.stdout), "0 traps\n", "{}", String::from_utf8_lossy(&out.stderr));
    }
}
