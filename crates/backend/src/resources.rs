//! Upper bounds on what each function needs from either emitter, computed before
//! emitting so that `validate` can enforce the implementation limits.
//!
//! The bounds mirror the emitters' code generation rule by rule (see `x86.rs` and
//! `wasm.rs`), rounding up wherever that keeps a rule simple. The emitters use them:
//! the x86 frame is sized from `temps` and `out`, and both emitters return an internal
//! error if they ever exceed a bound. So if `validate` accepts a program, both emitters
//! succeed, and the generated code stays within the limits checked here.
//!
//! All arithmetic saturates, so huge programs give huge bounds rather than overflow.

use crate::layout::Layout;
use vow_ir::{Expr, Func, FuncId, PrimOp, Program, Ty};

/// Bytes the x86 emitter spends copying one slot (`mov rax, [m]; mov [m], rax`, at most
/// 8 bytes each).
const X86_COPY: u64 = 16;
/// Bytes the Wasm emitter spends on one `local.get` or `local.set` of a local whose index
/// is below 2^21 (opcode + 3-byte LEB). `validate` keeps every function's locals below
/// `MAX_FRAME_SLOTS`, far under that.
const WASM_LOCAL_OP: u64 = 4;

/// Bounds on the code each emitter adds besides the functions: in Wasm the section
/// headers, builtin imports, the `MemGrow` helper and the runtime for threads; on x86 the start-up
/// code and the runtime routines.
pub(crate) const WASM_RUNTIME_BYTES: u64 = 16384;
pub(crate) const X86_RUNTIME_BYTES: u64 = 16384;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Resources {
    /// x86 temporary slots (also bounds the Wasm operand stack, which mirrors them).
    pub(crate) temps: u64,
    /// x86 outgoing call area slots.
    pub(crate) out: u64,
    /// Wasm scratch locals.
    pub(crate) scratch: u64,
    /// Bytes of the Wasm function body, locals declaration included.
    pub(crate) wasm_bytes: u64,
    /// Bytes of x86 machine code for the function.
    pub(crate) x86_bytes: u64,
    /// Slots of the arguments of all `Par`s: locals when the calls are made in order.
    par_args: u64,
}

pub(crate) fn measure(program: &Program, layout: &Layout, fid: FuncId, func: &Func) -> Resources {
    let mut m = Measure { program, layout, fid, func, r: Resources::default() };
    let ret = u64::from(layout.slots(func.ret));
    m.expr(&func.body, 0, 0, true);
    // Wasm: locals declaration (<= 8, and 6 for each run of locals of one type when some are
    // floats), loop + block type (<= 6), two `end`s, and a call that counts the turn (<= 6).
    m.r.wasm_bytes = m.r.wasm_bytes.saturating_add(22);
    let floats = func.locals[func.params as usize..].iter().filter(|t| **t == Ty::F64).count() as u64;
    m.r.wasm_bytes = m.r.wasm_bytes.saturating_add(floats.saturating_mul(12));
    // x86: prologue (11), copying the result out, epilogue (5).
    m.r.x86_bytes = m.r.x86_bytes.saturating_add(16).saturating_add(ret.saturating_mul(X86_COPY));
    m.r.temps = m.r.temps.max(ret);
    m.r.scratch = m.r.scratch.saturating_add(m.r.par_args);
    m.r
}

struct Measure<'a> {
    program: &'a Program,
    layout: &'a Layout,
    fid: FuncId,
    func: &'a Func,
    r: Resources,
}

impl<'a> Measure<'a> {
    fn slots(&self, ty: Ty) -> u64 {
        u64::from(self.layout.slots(ty))
    }

    fn temps(&mut self, upto: u64) {
        self.r.temps = self.r.temps.max(upto);
    }

    fn scratch(&mut self, upto: u64) {
        self.r.scratch = self.r.scratch.max(upto);
    }

    fn bytes(&mut self, wasm: u64, x86: u64) {
        self.r.wasm_bytes = self.r.wasm_bytes.saturating_add(wasm);
        self.r.x86_bytes = self.r.x86_bytes.saturating_add(x86);
    }

    /// `e` computed into x86 temporaries `d..` with Wasm scratch depth `sd`.
    fn expr(&mut self, mut e: &'a Expr, d: u64, sd: u64, tail: bool) {
        loop {
            match e {
                Expr::Let { local, val, body } => {
                    let n = self.slots(self.func.locals[local.0 as usize]);
                    self.expr(val, d, sd, false);
                    self.temps(d.saturating_add(n));
                    self.bytes(n.saturating_mul(WASM_LOCAL_OP), n.saturating_mul(X86_COPY));
                    e = body;
                }
                Expr::Par { calls, body } => {
                    self.par(calls, d, sd);
                    e = body;
                }
                _ => break,
            }
        }
        match e {
            Expr::Let { .. } | Expr::Par { .. } => {}
            Expr::Spawn { func, args } => {
                let (params, size) = self.record(*func, args, d, sd);
                self.temps(d.saturating_add(size).max(d.saturating_add(1)));
                // Wasm: the arguments and the record's address.
                self.scratch(sd.saturating_add(params).saturating_add(1));
                self.bytes(0, 64);
            }
            Expr::Local(l) => {
                let n = self.slots(self.func.locals[l.0 as usize]);
                self.temps(d.saturating_add(n.max(1)));
                self.bytes(n.saturating_mul(WASM_LOCAL_OP), n.saturating_mul(X86_COPY));
            }
            // Wasm: i64.const with up to 10 LEB bytes. x86: mov rax, imm64; store.
            Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {
                self.temps(d.saturating_add(1));
                self.bytes(11, 20);
            }
            Expr::Call { func, args } => {
                let callee = &self.program.funcs[func.0 as usize];
                let mut next = d;
                for (arg, ty) in args.iter().zip(&callee.locals) {
                    self.expr(arg, next, sd, false);
                    next = next.saturating_add(self.slots(*ty));
                }
                let params = next - d;
                let results = self.slots(callee.ret);
                self.temps(d.saturating_add(params.max(results).max(1)));
                let copies = params.saturating_add(results);
                if tail && *func == self.fid {
                    // Wasm: a `local.set` per parameter slot, `br` + 5-byte LEB.
                    // x86: a copy per parameter slot, `jmp` rel32.
                    self.bytes(params.saturating_mul(WASM_LOCAL_OP).saturating_add(6), params.saturating_mul(X86_COPY).saturating_add(5));
                } else {
                    // Wasm: `call` + 5-byte LEB. x86: copies of arguments and results, `call`.
                    self.r.out = self.r.out.max(copies);
                    self.bytes(6, copies.saturating_mul(X86_COPY).saturating_add(5));
                }
            }
            Expr::CallImport { import, args } => {
                // Like a call; every parameter is one slot. Wasm: `call` + 5-byte LEB, and
                // for a `Bool` result `i64.const 0; i64.ne; i64.extend_i32_u`. x86 never
                // emits it (Linux rejects imports); counted like a call anyway.
                for (i, arg) in args.iter().enumerate() {
                    self.expr(arg, d.saturating_add(i as u64), sd, false);
                }
                let params = args.len() as u64;
                let results = self.slots(self.program.imports[import.0 as usize].ret);
                self.temps(d.saturating_add(params.max(results).max(1)));
                let copies = params.saturating_add(results);
                self.r.out = self.r.out.max(copies);
                self.bytes(12, copies.saturating_mul(X86_COPY).saturating_add(5));
                // Wasm: a float is made canonical, in a scratch local.
                let floats = self.program.imports[import.0 as usize].params.iter().filter(|t| **t == Ty::F64).count();
                if floats > 0 {
                    self.scratch(sd.saturating_add(1));
                    self.bytes((floats as u64).saturating_mul(crate::wasm::CANONICAL_BYTES), 0);
                }
            }
            Expr::Prim { op, args } => {
                for (i, arg) in args.iter().enumerate() {
                    self.expr(arg, d.saturating_add(i as u64), sd, false);
                }
                self.temps(d.saturating_add(2.max(args.len() as u64)));
                match op {
                    PrimOp::Div => self.scratch(sd.saturating_add(2)),
                    // Wasm: operands saved in scratch while addresses are range-mapped.
                    PrimOp::Load64 | PrimOp::Load8 | PrimOp::Store64 | PrimOp::Store8 | PrimOp::PrintBytes => {
                        self.scratch(sd.saturating_add(2))
                    }
                    PrimOp::Load16 | PrimOp::Load32 | PrimOp::Store16 | PrimOp::Store32 => self.scratch(sd.saturating_add(2)),
                    PrimOp::Load8S | PrimOp::Load16U | PrimOp::Load32U => self.scratch(sd.saturating_add(2)),
                    PrimOp::FLoad32 | PrimOp::FStore32 => self.scratch(sd.saturating_add(2)),
                    PrimOp::FLoad | PrimOp::FStore | PrimOp::FToBits => self.scratch(sd.saturating_add(2)),
                    PrimOp::LoadLen | PrimOp::LoadWord | PrimOp::StoreWord => self.scratch(sd.saturating_add(2)),
                    _ => {}
                }
                self.bytes(96, if is_float(*op) { 128 } else { 64 });
            }
            Expr::Ctor { ty, ctor, args } => {
                let size = self.slots(Ty::Data(*ty));
                self.temps(d.saturating_add(size));
                let fields = &self.program.types[ty.0 as usize].ctors[*ctor as usize].fields;
                let mut next = d.saturating_add(1);
                for (arg, field) in args.iter().zip(fields) {
                    self.expr(arg, next, sd, false);
                    next = next.saturating_add(self.slots(*field));
                }
                // Wasm: the tag constant, then `i64.const 0` per padding slot.
                // x86: the tag, `xor eax, eax`, and a store per padding slot.
                self.bytes(size.saturating_mul(2).saturating_add(11), size.saturating_mul(8).saturating_add(24));
            }
            Expr::If { cond, then, els, .. } => {
                self.expr(cond, d, sd, false);
                self.temps(d.saturating_add(1));
                self.expr(then, d, sd, tail);
                self.expr(els, d, sd, tail);
                // Wasm: wrap, if + block type, else, end. x86: load, test, jcc, jmp.
                self.bytes(9, 24);
            }
            Expr::Match { scrut, ty, arms, .. } => {
                let k = self.slots(Ty::Data(*ty));
                self.expr(scrut, d, sd, false);
                self.temps(d.saturating_add(k));
                self.scratch(sd.saturating_add(k));
                self.bytes(k.saturating_mul(WASM_LOCAL_OP), 0);
                for (c, arm) in arms.iter().enumerate() {
                    let fields = &self.program.types[ty.0 as usize].ctors[c].fields;
                    let bound: u64 = fields.iter().map(|f| self.slots(*f)).sum();
                    // Wasm: tag test (get, const, eq, extend, wrap, if + block type), else, end,
                    // and a get/set pair and a conversion per binder slot. x86: load, cmp, jcc, jmp, and a copy
                    // per binder slot.
                    self.bytes(
                        bound.saturating_mul(2 * WASM_LOCAL_OP + 1).saturating_add(24),
                        bound.saturating_mul(X86_COPY).saturating_add(24),
                    );
                    self.expr(&arm.body, d, sd.saturating_add(k), tail);
                }
            }
        }
    }
}

impl<'a> Measure<'a> {
    /// The arguments of a call that another thread may make, computed into a record at `d`:
    /// their slots, and the record's.
    fn record(&mut self, func: FuncId, args: &'a [Expr], d: u64, sd: u64) -> (u64, u64) {
        let callee = &self.program.funcs[func.0 as usize];
        let mut next = d;
        for (arg, ty) in args.iter().zip(&callee.locals) {
            self.expr(arg, next, sd, false);
            next = next.saturating_add(self.slots(*ty));
        }
        let (params, results) = (next - d, self.slots(callee.ret));
        // x86: the arguments are moved into the record, and in the function that a thread
        // calls for it from there to the outgoing area, and the results back.
        // Wasm: they are saved in scratch locals, stored in the record and loaded from there, and passed
        // where the call is made in order; the result is stored and loaded.
        let slots = params.saturating_add(results);
        self.bytes(slots.saturating_mul(64).saturating_add(256), slots.saturating_mul(3 * X86_COPY).saturating_add(256));
        (params, RECORD_WORDS.saturating_add(params.max(results)).saturating_add(params))
    }

    /// Calls that may run at the same time: a record for each, all in place while they run.
    fn par(&mut self, calls: &'a [vow_ir::ParCall], d: u64, sd: u64) {
        let (mut next, mut saved) = (d, sd);
        for c in calls {
            let (params, size) = self.record(c.func, &c.args, next, saved);
            next = next.saturating_add(size);
            self.temps(next);
            // Wasm: all arguments, and the address of the records.
            saved = saved.saturating_add(params);
            self.scratch(saved.saturating_add(1));
            let callee = &self.program.funcs[c.func.0 as usize];
            let results = self.slots(callee.ret);
            self.r.par_args = self.r.par_args.saturating_add(params);
            self.r.out = self.r.out.max(params.saturating_add(results));
            // Without threads Wasm makes the calls in order (`par.rs`): the arguments and the result
            // go through locals.
            self.bytes(params.saturating_add(results).saturating_mul(2 * WASM_LOCAL_OP).saturating_add(6), 0);
        }
    }
}

/// The words of a record before its arguments (`x86par.rs`).
pub(crate) const RECORD_WORDS: u64 = 3;

/// Whether `op` is one of the primitives on floats, some of which take longer code.
fn is_float(op: PrimOp) -> bool {
    let (params, ret) = crate::check::prim_signature(op);
    ret == Ty::F64 || params.contains(&Ty::F64)
}
