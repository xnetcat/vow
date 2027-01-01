//! Shared test support: a builder for IR programs and runners that execute a program on
//! all three implementations (interpreter, Wasm under Node, native ELF) and compare them.

#![allow(dead_code)]

#[cfg_attr(windows, path = "no_library.rs")]
pub mod library;
pub mod race;
pub mod vectors;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

#[allow(unused_imports)]
pub use vow_backend::{BackendError, ErrorKind, Exit, HostCall, Interpreter, Options, Run, Target};
pub use vow_ir::*;

// ---------------------------------------------------------------------------------------
// Builder

pub struct ProgramBuilder {
    pub types: Vec<TypeDef>,
    funcs: Vec<Func>,
    pub imports: Vec<Import>,
    pub exports: Vec<Export>,
}

impl Default for ProgramBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl ProgramBuilder {
    pub fn new() -> Self {
        ProgramBuilder { types: Vec::new(), funcs: Vec::new(), imports: Vec::new(), exports: Vec::new() }
    }

    /// Adds a data type. Fields may only mention types added earlier.
    pub fn data(&mut self, name: &str, ctors: &[(&str, &[Ty])]) -> TypeId {
        self.types.push(TypeDef {
            name: name.into(),
            ctors: ctors.iter().map(|(n, f)| CtorDef { name: (*n).into(), fields: f.to_vec() }).collect(),
        });
        TypeId(self.types.len() as u32 - 1)
    }

    /// Declares a function so that it can be called before it is defined.
    pub fn declare(&mut self, name: &str, params: &[Ty], ret: Ty) -> FuncId {
        self.funcs.push(Func { name: name.into(), params: params.len() as u32, locals: params.to_vec(), ret, body: Expr::Unit });
        FuncId(self.funcs.len() as u32 - 1)
    }

    /// Defines a declared function. `build` receives the parameters as `Local`s.
    pub fn define(&mut self, f: FuncId, build: impl FnOnce(&mut Fb, &[Expr]) -> Expr) {
        let func = &self.funcs[f.0 as usize];
        let mut fb = Fb { types: &self.types, locals: func.locals[..func.params as usize].to_vec() };
        let params: Vec<Expr> = (0..func.params).map(|i| Expr::Local(LocalId(i))).collect();
        let body = build(&mut fb, &params);
        let locals = fb.locals;
        let func = &mut self.funcs[f.0 as usize];
        func.locals = locals;
        func.body = body;
    }

    pub fn func(&mut self, name: &str, params: &[Ty], ret: Ty, build: impl FnOnce(&mut Fb, &[Expr]) -> Expr) -> FuncId {
        let f = self.declare(name, params, ret);
        self.define(f, build);
        f
    }

    /// Declares a host import.
    pub fn import(&mut self, module: &str, name: &str, params: &[Ty], ret: Ty) -> ImportId {
        self.imports.push(Import { module: module.into(), name: name.into(), params: params.to_vec(), ret, c: None });
        ImportId(self.imports.len() as u32 - 1)
    }

    pub fn export(&mut self, name: &str, func: FuncId) {
        self.exports.push(Export { name: name.into(), func });
    }

    pub fn finish(self, main: FuncId) -> Program {
        Program { types: self.types, funcs: self.funcs, main, imports: self.imports, exports: self.exports, data: vec![] }
    }
}

/// Builds one function body, allocating locals.
pub struct Fb<'t> {
    types: &'t [TypeDef],
    pub locals: Vec<Ty>,
}

impl Fb<'_> {
    pub fn fresh(&mut self, ty: Ty) -> LocalId {
        self.locals.push(ty);
        LocalId(self.locals.len() as u32 - 1)
    }

    /// `let x: ty = val; body(x)`
    pub fn let_(&mut self, ty: Ty, val: Expr, body: impl FnOnce(&mut Self, Expr) -> Expr) -> Expr {
        let local = self.fresh(ty);
        let body = body(self, Expr::Local(local));
        Expr::Let { local, val: Box::new(val), body: Box::new(body) }
    }

    /// `first; then` (binds `first`'s `Unit` value to an unused local).
    pub fn seq(&mut self, first: Expr, then: Expr) -> Expr {
        self.let_(Ty::Unit, first, |_, _| then)
    }

    /// `match scrut { c(binders) => arm(c, binders) }` with one arm per constructor.
    pub fn match_(&mut self, scrut: Expr, ty: TypeId, result: Ty, mut arm: impl FnMut(&mut Self, u32, Vec<Expr>) -> Expr) -> Expr {
        let ctors: Vec<Vec<Ty>> = self.types[ty.0 as usize].ctors.iter().map(|c| c.fields.clone()).collect();
        let arms = ctors
            .iter()
            .enumerate()
            .map(|(c, fields)| {
                let binders: Vec<LocalId> = fields.iter().map(|t| self.fresh(*t)).collect();
                let body = arm(self, c as u32, binders.iter().map(|b| Expr::Local(*b)).collect());
                MatchArm { binders, body }
            })
            .collect();
        Expr::Match { scrut: Box::new(scrut), ty, arms, result }
    }
}

pub fn int(n: i64) -> Expr {
    Expr::Int(n)
}
pub fn boolean(b: bool) -> Expr {
    Expr::Bool(b)
}
pub fn prim(op: PrimOp, args: Vec<Expr>) -> Expr {
    Expr::Prim { op, args }
}
pub fn add(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Add, vec![a, b])
}
pub fn sub(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Sub, vec![a, b])
}
pub fn mul(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Mul, vec![a, b])
}
pub fn div(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Div, vec![a, b])
}
pub fn rem(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Rem, vec![a, b])
}
pub fn eq(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Eq, vec![a, b])
}
pub fn lt(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Lt, vec![a, b])
}
pub fn le(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Le, vec![a, b])
}
pub fn print(a: Expr) -> Expr {
    prim(PrimOp::PrintI64, vec![a])
}
pub fn load64(a: Expr) -> Expr {
    prim(PrimOp::Load64, vec![a])
}
pub fn load8(a: Expr) -> Expr {
    prim(PrimOp::Load8, vec![a])
}
pub fn store64(a: Expr, v: Expr) -> Expr {
    prim(PrimOp::Store64, vec![a, v])
}
pub fn store8(a: Expr, v: Expr) -> Expr {
    prim(PrimOp::Store8, vec![a, v])
}
pub fn fill64(a: Expr, words: Expr, v: Expr) -> Expr {
    prim(PrimOp::Fill64, vec![a, words, v])
}
pub fn mem_size() -> Expr {
    prim(PrimOp::MemSize, vec![])
}
pub fn mem_grow(n: Expr) -> Expr {
    prim(PrimOp::MemGrow, vec![n])
}
/// The same, but the program ends as out of memory where there is none.
#[allow(dead_code)]
pub fn grow_or_end(fb: &mut Fb, n: Expr) -> Expr {
    fb.let_(Ty::I64, mem_grow(n), |fb, at| {
        let end = fb.seq(abort(int(134)), int(0));
        if_(lt(at.clone(), int(0)), end, at, Ty::I64)
    })
}
pub fn print_bytes(a: Expr, n: Expr) -> Expr {
    prim(PrimOp::PrintBytes, vec![a, n])
}
pub fn abort(code: Expr) -> Expr {
    prim(PrimOp::Abort, vec![code])
}
pub fn sys(op: SysOp, args: Vec<Expr>) -> Expr {
    prim(PrimOp::Sys(op), args)
}
pub fn call_import(i: ImportId, args: Vec<Expr>) -> Expr {
    Expr::CallImport { import: i, args }
}
pub fn call(f: FuncId, args: Vec<Expr>) -> Expr {
    Expr::Call { func: f, args }
}
pub fn ctor(ty: TypeId, c: u32, args: Vec<Expr>) -> Expr {
    Expr::Ctor { ty, ctor: c, args }
}
/// The constant `x`; a NaN with the bits a program sees.
pub fn float(x: f64) -> Expr {
    Expr::F64(if x.is_nan() { 0x7ff8_0000_0000_0000 } else { x.to_bits() })
}
pub fn bits(x: Expr) -> Expr {
    prim(PrimOp::FToBits, vec![x])
}
pub fn if_(cond: Expr, then: Expr, els: Expr, result: Ty) -> Expr {
    Expr::If { cond: Box::new(cond), then: Box::new(then), els: Box::new(els), result }
}
/// A program whose `main` is `body`.
pub fn main_only(build: impl FnOnce(&mut Fb) -> Expr) -> Program {
    let mut pb = ProgramBuilder::new();
    let m = pb.func("main", &[], Ty::I64, |fb, _| build(fb));
    pb.finish(m)
}

/// Wraps `program` so that main prints its result before returning it; the full 64-bit
/// result then crosses the ELF boundary through stdout as well as the exit status.
pub fn print_result(mut program: Program) -> Program {
    let old = program.main;
    let new = FuncId(program.funcs.len() as u32);
    program.funcs.push(Func {
        name: "main_printing_result".into(),
        params: 0,
        locals: vec![Ty::I64, Ty::Unit],
        ret: Ty::I64,
        body: Expr::Let {
            local: LocalId(0),
            val: Box::new(call(old, vec![])),
            body: Box::new(Expr::Let {
                local: LocalId(1),
                val: Box::new(print(Expr::Local(LocalId(0)))),
                body: Box::new(Expr::Local(LocalId(0))),
            }),
        },
    });
    program.main = new;
    program
}

// ---------------------------------------------------------------------------------------
// Runners

pub const FUEL: u64 = 10_000_000;

/// Both settings of `Options::optimize`, the reference first.
pub const MODES: [bool; 2] = [false, true];

/// The ways to make an executable or a module, as `(optimize, bounds_checks)`, the reference
/// first.
pub const NATIVE_MODES: [(bool, bool); 3] = [(false, true), (true, true), (true, false)];

thread_local! {
    /// The mode `emit_wasm` and `emit_executable` use on this thread (see `in_both_modes`).
    static OPTIMIZE: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// Runs `test` once per mode; `emit_wasm` and `emit_executable` inside it follow the mode.
pub fn in_both_modes(test: impl Fn()) {
    for opt in MODES {
        eprintln!("-- optimize: {}", opt);
        OPTIMIZE.with(|o| o.set(opt));
        test();
    }
    OPTIMIZE.with(|o| o.set(true));
}

/// Whether that is the mode now.
pub fn optimize() -> bool {
    OPTIMIZE.with(|o| o.get())
}

pub fn emit_wasm(p: &Program) -> Result<Vec<u8>, BackendError> {
    emit_wasm_with(p, optimize())
}

/// The target whose programs run here. The tests make executables for it.
pub fn host() -> Target {
    Target::host().expect("the tests need a machine that a native target is for")
}

pub fn emit_executable(p: &Program) -> Result<Vec<u8>, BackendError> {
    emit_executable_with(p, optimize())
}

pub fn emit_wasm_with(p: &Program, optimize: bool) -> Result<Vec<u8>, BackendError> {
    vow_backend::emit_wasm(p, &Options { optimize, bounds_checks: true, ..Options::default() })
}

pub fn emit_executable_with(p: &Program, optimize: bool) -> Result<Vec<u8>, BackendError> {
    emit_native(p, (optimize, true))
}

pub fn emit_wasm_in(p: &Program, (optimize, bounds_checks): (bool, bool)) -> Result<Vec<u8>, BackendError> {
    vow_backend::emit_wasm(p, &Options { optimize, bounds_checks, ..Options::default() })
}

/// No program of the tests needs more memory. One that was compiled wrongly may ask for all there
/// is, and macOS has no other limit.
const MOST_MEMORY: Option<u64> = Some(4 << 30);
/// A module in which a `Par` runs its calls on threads.
pub fn emit_wasm_threads(p: &Program, (optimize, bounds_checks): (bool, bool)) -> Vec<u8> {
    vow_backend::emit_wasm(p, &Options { optimize, bounds_checks, threads: true, ..Options::default() })
        .expect("emit a module with threads")
}

pub fn emit_native(p: &Program, (optimize, bounds_checks): (bool, bool)) -> Result<Vec<u8>, BackendError> {
    let options = Options { optimize, bounds_checks, most_memory: MOST_MEMORY, ..Options::default() };
    vow_backend::emit_native(p, &options, host())
}

/// The same for ARM64 with the long form of almost every branch and address, if this machine can run it. On another one
/// the program is made too, since `vow-validate` checks it then.
fn emit_with_long_branches(p: &Program, (optimize, bounds_checks): (bool, bool)) -> Option<Vec<u8>> {
    let options = Options { optimize, bounds_checks, most_memory: MOST_MEMORY, ..Options::default() };
    let target = if host().arm64() { host() } else { Target::Arm64Linux };
    let code = vow_backend::emit_arm64_with_long_branches(p, &options, target).expect("emit");
    host().arm64().then_some(code)
}

/// SplitMix64: small, deterministic, good enough for test generation.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    pub fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
}

/// What every compared run finds on its standard input.
pub fn stdin_bytes() -> Vec<u8> {
    (0..300u32).map(|i| (i * 7 + i / 64) as u8).collect()
}

/// A file with `stdin_bytes`, open for reading.
fn stdin_file() -> std::process::Stdio {
    static PATH: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    let path = PATH.get_or_init(|| {
        let path = scratch_path("stdin", "bin");
        std::fs::write(&path, stdin_bytes()).expect("write stdin");
        path
    });
    std::fs::File::open(path).expect("open stdin").into()
}

/// The decimal lines `PrintI64` writes for `values`.
pub fn lines(values: &[i64]) -> Vec<u8> {
    values.iter().flat_map(|v| format!("{}\n", v).into_bytes()).collect()
}

/// What a run of `main` produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub output: Vec<u8>,
    pub exit: Exit,
}

impl Outcome {
    pub fn returned(printed: &[i64], result: i64) -> Outcome {
        Outcome { output: lines(printed), exit: Exit::Return(result) }
    }

    /// What `main` returned.
    pub fn value(&self) -> i64 {
        let Exit::Return(x) = self.exit else { panic!("ended with {:?}", self.exit) };
        x
    }
}

/// A sequence of calls to one instance (`main` or exports) and what they produced: the
/// output of all of them, and how each ended. Calls stop at the first `Abort`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Session {
    pub output: Vec<u8>,
    pub exits: Vec<Exit>,
}

/// A call to make: an export name (or `main`) and its arguments.
pub type Call = (&'static str, Vec<i64>);

/// The host functions of module `env` the tests use, mirrored in `NODE_RUNNER`.
pub fn test_host(call: HostCall<'_>) -> Result<i64, String> {
    let a = call.args;
    match (call.module, call.name) {
        ("env", "add3") => Ok(a[0].wrapping_add(a[1]).wrapping_add(a[2])),
        ("env", "truthy") => Ok(a[0]),
        ("env", "const42") => Ok(42),
        ("env", "log") => {
            call.output.extend_from_slice(format!("log {} {}\n", a[0], a[1]).as_bytes());
            Ok(0)
        }
        ("env", "sum_bytes") => {
            let (start, len) = (a[0] as usize, a[1] as usize);
            let bytes = call.memory.get(start..start + len).ok_or("range outside the memory")?;
            Ok(bytes.iter().map(|b| i64::from(*b)).sum())
        }
        (m, n) => Err(format!("no test host function {}.{}", m, n)),
    }
}

/// Runs `calls` on the interpreter with the test host.
pub fn interp_session(p: &Program, calls: &[Call], max_memory: Option<i64>) -> Result<Session, BackendError> {
    let mut it = Interpreter::new(p)?;
    it.world_mut().set_stdin(stdin_bytes());
    it.set_fuel(FUEL);
    it.set_host(test_host);
    if let Some(m) = max_memory {
        it.set_max_memory(m);
    }
    let mut exits = Vec::new();
    for (name, args) in calls {
        let exit = if *name == "main" { it.run_main()? } else { it.call_export(name, args)? };
        exits.push(exit);
        if matches!(exit, Exit::Abort(_)) {
            break;
        }
    }
    Ok(Session { output: it.take_output(), exits })
}

/// The module interface the Wasm emitter must produce for `p`: imports and exports as
/// `module.name:kind` and `name:kind`, comma separated.
pub fn expected_interface(p: &Program) -> (String, String) {
    let mut used = std::collections::HashSet::new();
    fn walk(e: &Expr, used: &mut std::collections::HashSet<PrimOp>) {
        match e {
            Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
            Expr::Let { val, body, .. } => {
                walk(val, used);
                walk(body, used);
            }
            Expr::Prim { op, args } => {
                used.insert(*op);
                args.iter().for_each(|a| walk(a, used));
            }
            Expr::Call { args, .. } | Expr::CallImport { args, .. } | Expr::Ctor { args, .. } | Expr::Spawn { args, .. } => {
                args.iter().for_each(|a| walk(a, used))
            }
            Expr::Par { calls, body } => {
                calls.iter().flat_map(|c| &c.args).for_each(|a| walk(a, used));
                walk(body, used);
            }
            Expr::If { cond, then, els, .. } => [cond, then, els].iter().for_each(|x| walk(x, used)),
            Expr::Match { scrut, arms, .. } => {
                walk(scrut, used);
                arms.iter().for_each(|a| walk(&a.body, used));
            }
        }
    }
    p.funcs.iter().for_each(|f| walk(&f.body, &mut used));
    let memory = [
        PrimOp::Load64,
        PrimOp::Store64,
        PrimOp::Load8,
        PrimOp::Store8,
        PrimOp::Fill64,
        PrimOp::MemSize,
        PrimOp::MemGrow,
        PrimOp::PrintBytes,
    ]
    .iter()
    .chain(&[
        PrimOp::FLoad,
        PrimOp::FStore,
        PrimOp::Load16,
        PrimOp::Store16,
        PrimOp::Load32,
        PrimOp::Store32,
        PrimOp::Load8S,
        PrimOp::Load16U,
        PrimOp::Load32U,
        PrimOp::FLoad32,
        PrimOp::FStore32,
    ])
    .any(|op| used.contains(op));
    let sys = used.iter().any(|op| matches!(op, PrimOp::Sys(_)));
    let memory = memory || sys || !p.data.is_empty();
    let mut imports = Vec::new();
    if used.contains(&PrimOp::PrintI64) {
        imports.push("vow.print_i64:function".to_string());
    }
    if used.contains(&PrimOp::PrintBytes) {
        imports.push("vow.print_bytes:function".to_string());
    }
    let stops = [PrimOp::AddOrStop, PrimOp::SubOrStop, PrimOp::MulOrStop];
    if used.contains(&PrimOp::Abort) || stops.iter().any(|op| used.contains(op)) {
        imports.push("vow.abort:function".to_string());
    }
    if sys {
        imports.push("vow.sys:function".to_string());
    }
    imports.extend(p.imports.iter().map(|i| format!("{}.{}:function", i.module, i.name)));
    // The words of the secret that are used, and only those, as globals after the functions.
    imports.extend((0..SECRET_WORDS).filter(|k| used.contains(&PrimOp::Secret(*k))).map(|k| format!("vow.secret{k}:global")));
    let mut exports = vec!["main:function".to_string()];
    exports.extend(p.exports.iter().map(|e| format!("{}:function", e.name)));
    if memory {
        exports.push("memory:memory".to_string());
    }
    let imports = if imports.is_empty() { "-".to_string() } else { imports.join(",") };
    (imports, exports.join(","))
}

static COUNTER: AtomicU64 = AtomicU64::new(0);

/// A fresh scratch path under Cargo's per-test temporary directory.
pub fn scratch_path(stem: &str, ext: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("vow-backend");
    std::fs::create_dir_all(&dir).expect("create scratch dir");
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    dir.join(format!("{}-{}-{}.{}", stem, std::process::id(), n, ext))
}

/// The Node loader. Its argument is a JSON file listing jobs `{path, calls}`; for each it
/// instantiates the module with the builtin `vow` functions and the test `env` functions
/// (mirroring `test_host`), makes the calls (BigInt arguments), stops at an abort, and
/// prints one line: `OK <imports> <exports> <output as hex or -> <R:value | A:code>...`,
/// or `ERR <message> after <output as hex or ->`.
fn node_runner() -> String {
    let words: Vec<String> = vow_backend::DEFAULT_SECRET.iter().map(|w| format!("{w}n")).collect();
    format!("const SECRET = [{}];\n{NODE_RUNNER}", words.join(", "))
}

/// The threads of a module that has some (`vow_backend`'s `wasmpar.rs`) are workers that the
/// main thread of the engine starts when they ask for it. The first makes the calls. What they
/// print goes to one shared buffer, where each takes its place with an atomic instruction, so
/// that the output of threads that wait for each other is in the order that this gives.
const NODE_RUNNER: &str = r#"
const fs = require('fs');
const { Buffer } = require('buffer');
const { Worker, isMainThread, parentPort, workerData } = require('worker_threads');
class VowAbort { constructor(code) { this.code = code; } }

// The imports of a module. `bytesAt(addr, len)` is a view of its memory, and `print` takes bytes.
const imports = (stdin, print, bytesAt) => {
  const bigint = (x, what) => {
    if (typeof x !== 'bigint') throw new Error(what + ' received a ' + typeof x);
    return x;
  };
  let at = 0;
  const vow = {
    print_i64: (x) => { print(Buffer.from(`${bigint(x, 'print_i64')}\n`)); },
    print_bytes: (addr, len) => {
      if (typeof addr !== 'number' || typeof len !== 'number') throw new Error('print_bytes takes i32s');
      print(Buffer.from(bytesAt(addr >>> 0, len >>> 0)));
    },
    abort: (code) => { throw new VowAbort(bigint(code, 'abort')); },
    tick: () => {},
    // The few operations random programs use; `sys.rs` tests the others.
    sys: (n, a, b, c, d, e, f) => {
      [n, a, b, c, d, e, f].forEach(x => bigint(x, 'sys'));
      switch (n) {
        case 0n: {
          if (a !== 0n) return -9n;
          const part = stdin.slice(at, at + Number(c));
          bytesAt(Number(b), Number(c)).set(part);
          at += part.length;
          return BigInt(part.length);
        }
        case 1n:
          if (a !== 1n) return -9n;
          print(Buffer.from(bytesAt(Number(b), Number(c))));
          return c;
        case 3n: case 8n: return -9n;
        case 228n: bytesAt(Number(b), 16); return -22n;
        case 318n: bytesAt(Number(a), Number(b)); return 0n;
        default: throw new Error('operation ' + n);
      }
    },
  };
  const env = {
    add3: (a, b, c) => BigInt.asIntN(64, bigint(a, 'add3') + bigint(b, 'add3') + bigint(c, 'add3')),
    truthy: (x) => bigint(x, 'truthy'),
    const42: () => 42n,
    log: (a, b) => { print(Buffer.from(`log ${bigint(a, 'log')} ${bigint(b, 'log')}\n`)); },
    sum_bytes: (addr, len) => {
      let s = 0n;
      for (const b of bytesAt(Number(bigint(addr, 'sum_bytes')), Number(bigint(len, 'sum_bytes')))) s += BigInt(b);
      return s;
    },
  };
  // The words of the secret, fixed so that a program gives what the interpreter gives (`SECRET`).
  SECRET.forEach((word, k) => { vow[`secret${k}`] = word; });
  return { vow, env };
};

// Makes the calls and says how each ended; the last with an abort.
const calls = (instance, list) => {
  const events = [];
  for (const [name, ...args] of list) {
    try {
      const r = instance.exports[name](...args.map(BigInt));
      if (r !== undefined && typeof r !== 'bigint') throw new Error(name + ' returned a ' + typeof r);
      events.push('R:' + (r === undefined ? 0n : r));
    } catch (e) {
      if (e instanceof VowAbort) { events.push('A:' + e.code); break; }
      throw e;
    }
  }
  return events;
};

const OUTPUT = 8 << 20;

// One thread of a module: the first, which makes the calls, or one that the module started.
const thread = ({ mod, memory, base, shared, job, block, id }) => {
  const used = new Int32Array(shared, 0, 2);
  const print = (bytes) => {
    const at = Atomics.add(used, 0, bytes.length);
    if (at + bytes.length > OUTPUT) throw new Error('too much output');
    new Uint8Array(shared, 8 + at, bytes.length).set(bytes);
  };
  // With the lock that a host has to take for this: see `wasmpar.rs`.
  const still = (f) => {
    const words = new Int32Array(memory.buffer);
    while (Atomics.exchange(words, 16, 2) !== 0) Atomics.wait(words, 16, 2, 10);
    try { return f(); } finally { Atomics.store(words, 16, 0); Atomics.notify(words, 16, 1); }
  };
  const { vow, env } = imports(job.stdin, print, (addr, len) => {
    // After another thread grew the memory, the buffer here is still the old one until this one grows.
    still(() => memory.grow(0));
    return new Uint8Array(memory.buffer, base + addr, len);
  });
  Object.assign(vow, {
    memory,
    sleeps: job.sleeps === false ? 0 : 1,
    processors: job.processors ?? 4,
    sleeping: () => {},
    cannot: (what) => { if (what !== 0) throw new Error(what === 1 ? 'would sleep' : 'no thread'); },
  });
  const spawn = (block) => {
    if (job.threads !== undefined && Atomics.load(used, 1) >= job.threads) return -1;
    const id = Atomics.add(used, 1, 1) + 1;
    parentPort.postMessage({ spawn: { block, id } });
    return id;
  };
  try {
    const instance = still(() => new WebAssembly.Instance(mod, { vow, env, wasi: { 'thread-spawn': spawn } }));
    if (block !== undefined) {
      instance.exports.wasi_thread_start(id, block);
      throw new Error('a thread returned');
    }
    parentPort.postMessage({ events: calls(instance, job.calls) });
  } catch (e) {
    parentPort.postMessage(e instanceof VowAbort ? { events: ['A:' + e.code] } : { error: String(e) });
  }
};

// The interface of a module.
const face = (mod) => [
  WebAssembly.Module.imports(mod).map(i => `${i.module}.${i.name}:${i.kind}`).join(',') || '-',
  WebAssembly.Module.exports(mod).map(e => `${e.name}:${e.kind}`).join(','),
];
const hex = (bytes) => Buffer.from(bytes).toString('hex') || '-';
const failed = (e, out) => 'ERR ' + String(e).replace(/\n/g, ' ') + ' after ' + hex(out);

const threaded = async (job, mod, section) => {
  const { base, initial, maximum } = JSON.parse(Buffer.from(section).toString());
  const memory = new WebAssembly.Memory({ initial, maximum: Math.min(maximum, job.pages ? base / 65536 + job.pages : maximum), shared: true });
  const shared = new SharedArrayBuffer(8 + OUTPUT);
  const workers = [];
  const end = await new Promise((resolve) => {
    const start = (more) => {
      const w = new Worker(__filename, { workerData: { mod, memory, base, shared, job, ...more } });
      workers.push(w);
      w.on('message', (m) => (m.spawn ? start(m.spawn) : resolve(m)));
      w.on('error', (e) => resolve({ error: String(e) }));
    };
    start({});
  });
  const out = Buffer.from(new Uint8Array(shared, 8, Atomics.load(new Int32Array(shared), 0)));
  // Bun cannot end a worker that is in a loop of WebAssembly before the process ends.
  let time;
  await Promise.race([Promise.all(workers.map(w => w.terminate())), new Promise(r => { time = setTimeout(r, 1000); })]);
  clearTimeout(time);
  return end.error ? failed(end.error, out) : ['OK', ...face(mod), hex(out), ...end.events].join(' ');
};

const plain = (job, mod) => {
  const out = [];
  let memory = null;
  try {
    const instance = new WebAssembly.Instance(mod, imports(job.stdin, (bytes) => out.push(bytes), (addr, len) => {
      if (memory === null) throw new Error('the module has no memory');
      // Throws a RangeError for a range outside the memory.
      return new Uint8Array(memory.buffer, addr, len);
    }));
    memory = instance.exports.memory || null;
    const events = calls(instance, job.calls);
    return ['OK', ...face(mod), hex(Buffer.concat(out)), ...events].join(' ');
  } catch (e) {
    return failed(e, Buffer.concat(out));
  }
};

const main = async () => {
  const lines = [];
  for (const job of JSON.parse(fs.readFileSync(process.argv[2], 'utf8'))) {
    job.stdin = Array.from({ length: 300 }, (_, i) => (i * 7 + (i >> 6)) & 255);
    try {
      const mod = new WebAssembly.Module(fs.readFileSync(job.path));
      const [section] = WebAssembly.Module.customSections(mod, 'vow.threads');
      lines.push(section ? await threaded(job, mod, section) : plain(job, mod));
    } catch (e) {
      lines.push(failed(e, []));
    }
  }
  process.stdout.write(lines.join('\n') + '\n', () => process.exit(0));
};
if (isMainThread) main(); else thread(workerData);
"#;

pub fn unhex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex output")).collect()
}

/// Writes the Node runner and a job running `module`'s `main`; returns their paths, the
/// arguments to give `node`.
pub fn node_job(module: &[u8]) -> (PathBuf, PathBuf) {
    let runner = scratch_path("runner", "cjs");
    std::fs::write(&runner, node_runner()).expect("write node runner");
    let wasm = scratch_path("module", "wasm");
    std::fs::write(&wasm, module).expect("write wasm");
    let spec = scratch_path("jobs", "json");
    std::fs::write(&spec, format!("[{{\"path\":{:?},\"calls\":[[\"main\"]]}}]", wasm.display().to_string())).expect("write jobs");
    (runner, spec)
}

/// A Wasm run: the module's interface (imports, exports) and the session.
pub type WasmRun = Result<((String, String), Session), String>;

/// The JavaScript engine that runs the Wasm modules of the tests: Node (V8), or what the
/// environment variable `VOW_ENGINE` says, `bun` (JavaScriptCore) or `deno`.
fn default_engine() -> &'static str {
    static ENGINE: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    ENGINE.get_or_init(|| std::env::var("VOW_ENGINE").unwrap_or_else(|_| "node".to_string()))
}

/// The engines on this machine, for tests that use all of them; the default one always.
pub fn engines() -> Vec<&'static str> {
    let there = |e: &str| Command::new(e).arg("--version").output().is_ok_and(|o| o.status.success());
    let others = ["node", "bun", "deno"].into_iter().filter(|e| *e != default_engine() && there(e));
    std::iter::once(default_engine()).chain(others).collect()
}

/// The command that runs a script: an engine, perhaps with options.
fn script(engine: &str) -> Command {
    let mut words = engine.split(' ');
    let mut c = Command::new(words.next().unwrap());
    c.args(words);
    if engine == "deno" {
        c.args(["run", "--allow-read", "--allow-env"]);
    }
    ends_alone(&mut c, 2 * RUN_LIMIT);
    c
}

/// Runs each Wasm module under the default engine (one process for all of them), making
/// `calls` on each. Panics if it is missing: the Wasm tests must not silently skip.
pub fn run_wasm_sessions(jobs: &[(Vec<u8>, Vec<Call>)]) -> Vec<WasmRun> {
    run_wasm_sessions_in(default_engine(), jobs)
}

/// Runs each module's `main` in an engine, with a host that gives a module with threads less than
/// usual: pairs of JSON for a job of `NODE_RUNNER`, as `"threads":3` (that many besides the first),
/// `"pages"` of memory for the program, `"processors"`, or `"sleeps":false` for the first thread.
pub fn run_wasm_limited(engine: &str, modules: &[Vec<u8>], limits: &str) -> Vec<Result<Outcome, String>> {
    let jobs: Vec<(Vec<u8>, Vec<Call>)> = modules.iter().map(|m| (m.clone(), vec![("main", vec![])])).collect();
    let runs = run_jobs(engine, &jobs, &format!(",{limits}")).into_iter();
    runs.map(|r| r.map(|(_, s)| Outcome { output: s.output, exit: s.exits[0] })).collect()
}

/// `run_wasm_sessions` under another engine.
pub fn run_wasm_sessions_in(engine: &str, jobs: &[(Vec<u8>, Vec<Call>)]) -> Vec<WasmRun> {
    run_jobs(engine, jobs, "")
}

fn run_jobs(engine: &str, jobs: &[(Vec<u8>, Vec<Call>)], more: &str) -> Vec<WasmRun> {
    let runner = scratch_path("runner", "cjs");
    std::fs::write(&runner, node_runner()).expect("write node runner");
    let mut spec = String::from("[");
    let mut paths = Vec::new();
    for (i, (module, calls)) in jobs.iter().enumerate() {
        let p = scratch_path("module", "wasm");
        std::fs::write(&p, module).expect("write wasm");
        let calls: Vec<String> = calls
            .iter()
            .map(|(name, args)| {
                let mut items = vec![format!("{:?}", name)];
                items.extend(args.iter().map(|a| format!("\"{}\"", a)));
                format!("[{}]", items.join(","))
            })
            .collect();
        spec.push_str(&format!(
            "{}{{\"path\":{:?},\"calls\":[{}]{more}}}",
            if i > 0 { "," } else { "" },
            p.display().to_string(),
            calls.join(",")
        ));
        paths.push(p);
    }
    spec.push(']');
    let spec_path = scratch_path("jobs", "json");
    std::fs::write(&spec_path, spec).expect("write jobs");
    let run = |limit| {
        let mut c = script(engine);
        c.arg(&runner).arg(&spec_path).stdout(std::process::Stdio::piped());
        wait_with_timeout(c.spawn().unwrap_or_else(|e| panic!("`{}` must be installed to run the WebAssembly tests: {}", engine, e)), limit)
    };
    // Bun 1.4 stands still now and then, for ever, in `new WebAssembly.Memory` when programs with threads start and end
    // one after the other: its own threads wait for each other, with no JavaScript running.
    let first = if engine == "bun" { run(RUN_LIMIT / 2) } else { None };
    if engine == "bun" && first.is_none() {
        eprintln!("Bun stands still; its {} modules are run once more", jobs.len());
    }
    // Generous: a module that never ends is a miscompilation and must fail the test.
    let last = first.or_else(|| run(RUN_LIMIT));
    let (stdout, status) = last.unwrap_or_else(|| panic!("{} did not finish: a module does not terminate", engine));
    assert!(status.success(), "{} failed: {:?}", engine, status);
    let stdout = String::from_utf8(stdout).expect("the runner's output is UTF-8");
    let results: Vec<WasmRun> = stdout
        .lines()
        .map(|line| {
            let words: Vec<&str> = line.split(' ').collect();
            if words[0] != "OK" {
                return Err(line.to_string());
            }
            let exits = words[4..]
                .iter()
                .map(|w| {
                    let n = w[2..].parse::<i64>().unwrap_or_else(|_| panic!("not an i64: {:?}", w));
                    if w.starts_with("A:") {
                        Exit::Abort(n)
                    } else {
                        Exit::Return(n)
                    }
                })
                .collect();
            Ok(((words[1].to_string(), words[2].to_string()), Session { output: unhex(words[3]), exits }))
        })
        .collect();
    assert_eq!(results.len(), jobs.len(), "{} printed one line per module", engine);
    let _ = std::fs::remove_file(&runner);
    let _ = std::fs::remove_file(&spec_path);
    for p in paths {
        let _ = std::fs::remove_file(p);
    }
    results
}

/// Whether this is what an engine says of an access outside the memory, or of the
/// `unreachable` behind a test that found one; engines differ in how they put it.
pub fn outside_the_memory(error: &str) -> bool {
    let e = error.to_lowercase();
    e.contains("out of bounds") || e.contains("unreachable")
}

/// Runs each module's `main` under Node.
pub fn run_wasm_batch(modules: &[Vec<u8>]) -> Vec<Result<Outcome, String>> {
    run_wasm_batch_in(default_engine(), modules)
}

pub fn run_wasm_batch_in(engine: &str, modules: &[Vec<u8>]) -> Vec<Result<Outcome, String>> {
    let jobs: Vec<(Vec<u8>, Vec<Call>)> = modules.iter().map(|m| (m.clone(), vec![("main", vec![])])).collect();
    run_wasm_sessions_in(engine, &jobs).into_iter().map(|r| r.map(|(_, s)| Outcome { output: s.output, exit: s.exits[0] })).collect()
}

/// The command that starts the program at `path`.
pub fn program(path: &Path) -> Command {
    let mut program = Command::new(path);
    ends_alone(&mut program, 2 * RUN_LIMIT);
    program
}

/// The system ends what `command` starts after `limit`, also when the test that would have done it is gone: a program that never ends
/// takes a processor until somebody finds it. The limit goes over to what a shell starts with `exec`.
#[cfg(unix)]
pub fn ends_alone(command: &mut Command, limit: std::time::Duration) {
    extern "C" {
        fn alarm(seconds: std::ffi::c_uint) -> std::ffi::c_uint;
    }
    let seconds = limit.as_secs() as std::ffi::c_uint;
    // Safety: between fork and exec this calls nothing but `alarm`, which POSIX allows there.
    unsafe {
        std::os::unix::process::CommandExt::pre_exec(command, move || {
            alarm(seconds);
            Ok(())
        });
    }
}

#[cfg(windows)]
pub fn ends_alone(_: &mut Command, _: std::time::Duration) {}

/// How a program ended: its status, or the signal that ended it. Windows has numbers for the same faults.
pub fn ended(status: std::process::ExitStatus) -> (Option<i32>, Option<i32>) {
    #[cfg(unix)]
    return (status.code(), std::os::unix::process::ExitStatusExt::signal(&status));
    #[cfg(windows)]
    match status.code().map(|c| c as u32) {
        Some(0xC000_0005 | 0xC000_00FD) => (None, Some(11)),
        Some(0xC000_001D) => (None, Some(4)),
        _ => (status.code(), None),
    }
}

/// Runs an executable for this machine (an ELF file, or a Mach-O file on macOS), under
/// `ulimit -v limit_kib` if given, which macOS does not have. Returns its standard output and
/// exit status.
pub fn run_elf_limited(elf: &[u8], limit_kib: Option<u64>) -> Result<(Vec<u8>, i32), String> {
    let path = scratch_path("program", "elf");
    write_executable(&path, elf);
    // Another test thread may fork while this file is open for writing, which makes exec
    // fail with ETXTBSY until that child execs; retry briefly (the shell reports 126).
    let mut attempt = 0;
    let output = loop {
        let mut command = match limit_kib {
            None => program(&path),
            Some(kib) => {
                let mut c = Command::new("sh");
                c.arg("-c").arg(format!("ulimit -v {} && exec '{}'", kib, path.display()));
                ends_alone(&mut c, 2 * RUN_LIMIT);
                c
            }
        };
        match command.output() {
            Err(e) if e.raw_os_error() == Some(26) && attempt < 100 => {}
            Ok(o) if limit_kib.is_some() && o.status.code() == Some(126) && attempt < 100 => {}
            other => break other.map_err(|e| format!("cannot run {}: {}", path.display(), e))?,
        }
        attempt += 1;
        std::thread::sleep(std::time::Duration::from_millis(10));
    };
    let _ = std::fs::remove_file(&path);
    match ended(output.status) {
        (Some(code), _) => Ok((output.stdout, code)),
        (None, _) => Err(killed(output.status, &output.stdout)),
    }
}

/// Runs `p`, whose memory can grow to `most` bytes. On x86-64 that is by a limit on the address space of
/// four times as much, of which half is tried and half of that kept (from 16 GiB on without one).
pub fn run_with_memory(p: &Program, most: i64) -> (Vec<u8>, i32) {
    let options = Options { optimize: optimize(), bounds_checks: true, most_memory: Some(most as u64), ..Options::default() };
    let executable = vow_backend::emit_native(p, &options, host()).expect("emit");
    let limit = (host() == Target::X86_64Linux && most < 16 << 30).then_some(4 * most as u64 / 1024);
    run_elf_limited(&executable, limit).unwrap()
}

/// Which signal ended a program. The number alone: the status also says whether a core was written, which
/// depends on the machine.
fn killed(status: std::process::ExitStatus, out: &[u8]) -> String {
    let (_, signal) = ended(status);
    format!("killed by signal {}; printed {:?}", signal.unwrap_or(0), String::from_utf8_lossy(out))
}

/// Writes an executable that can be started at once. Written by this process, it could not: another thread may start a process while the
/// file is open for writing, and that child holds it until its own program begins (`ETXTBSY`). `cp` is never forked again.
#[cfg(unix)]
pub fn write_executable(path: &Path, bytes: &[u8]) {
    use std::os::unix::fs::PermissionsExt;
    let temp = path.with_extension("tmp");
    std::fs::write(&temp, bytes).expect("write");
    let _ = std::fs::remove_file(path);
    assert!(Command::new("cp").arg(&temp).arg(path).status().expect("cp").success());
    let _ = std::fs::remove_file(&temp);
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).expect("chmod");
}

/// The same on Windows, where a file has no such mode and starting a process copies no handles that are not meant for it.
#[cfg(windows)]
pub fn write_executable(path: &Path, bytes: &[u8]) {
    std::fs::write(path, bytes).expect("write");
}

pub fn run_elf(elf: &[u8]) -> Result<(Vec<u8>, i32), String> {
    run_elf_limited(elf, None)
}

/// Waits for `child` at most `timeout`, collecting its standard output. `None` if it was
/// still running (it is then killed).
fn wait_with_timeout(mut child: std::process::Child, timeout: std::time::Duration) -> Option<(Vec<u8>, std::process::ExitStatus)> {
    use std::io::Read;
    let mut stdout = child.stdout.take().expect("piped stdout");
    // A program that was compiled wrongly may print without end. Nobody reads more than this, so
    // its next write fails.
    const MOST_OUTPUT: u64 = 256 << 20;
    let reader = std::thread::spawn(move || {
        let mut out = Vec::new();
        let _ = stdout.by_ref().take(MOST_OUTPUT).read_to_end(&mut out);
        out
    });
    let deadline = std::time::Instant::now() + timeout;
    let status = loop {
        if let Some(status) = child.try_wait().expect("wait") {
            break Some(status);
        }
        if std::time::Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    };
    let out = reader.join().expect("reader");
    status.map(|s| (out, s))
}

/// How long one compiled program may run in the differential tests. The longest take a few seconds, and those
/// whose threads wake each other many thousand times more than a minute on a machine that has too much to do.
/// Reaching it means a miscompilation that does not terminate.
pub const RUN_LIMIT: std::time::Duration = std::time::Duration::from_secs(300);

/// `run_elf`, failing instead of waiting forever when the program does not end.
pub fn run_elf_bounded(elf: &[u8]) -> Result<(Vec<u8>, i32), String> {
    match run_elf_status(elf, RUN_LIMIT) {
        None => Err(format!("still running after {:?}", RUN_LIMIT)),
        Some((out, status)) => match ended(status) {
            (Some(code), _) => Ok((out, code)),
            (None, _) => Err(killed(status, &out)),
        },
    }
}

/// Runs an ELF executable for at most `timeout`: its output and exit status, or `None`
/// if it was still running.
pub fn run_elf_timeout(elf: &[u8], timeout: std::time::Duration) -> Option<(Vec<u8>, i32)> {
    run_elf_status(elf, timeout).map(|(out, status)| (out, ended(status).0.unwrap_or(-1)))
}

/// The message of [`with_stops`], if there is one, comes behind the output.
fn run_elf_status(elf: &[u8], timeout: std::time::Duration) -> Option<(Vec<u8>, std::process::ExitStatus)> {
    let path = scratch_path("program", "elf");
    write_executable(&path, elf);
    let mut attempt = 0;
    let errors = path.with_extension("err");
    let child = loop {
        let to = std::fs::File::create(&errors).expect("create a file for the errors");
        match program(&path).stdin(stdin_file()).stdout(std::process::Stdio::piped()).stderr(to).spawn() {
            Err(e) if e.raw_os_error() == Some(26) && attempt < 100 => {}
            other => break other.expect("spawn elf"),
        }
        attempt += 1;
        std::thread::sleep(std::time::Duration::from_millis(10));
    };
    let mut result = wait_with_timeout(child, timeout);
    let _ = std::fs::remove_file(&path);
    let said = std::fs::read(&errors).unwrap_or_default();
    let _ = std::fs::remove_file(&errors);
    if said.starts_with(STOPPED.as_bytes()) {
        result.iter_mut().for_each(|(out, _)| out.extend(&said));
    } else {
        eprint!("{}", String::from_utf8_lossy(&said));
    }
    result
}

/// Runs a module's `main` under Node for at most `timeout`: its output, or `None` if it
/// was still running.
pub fn run_wasm_timeout(module: &[u8], timeout: std::time::Duration) -> Option<Vec<u8>> {
    let runner = scratch_path("runner", "cjs");
    std::fs::write(&runner, node_runner()).expect("write node runner");
    let wasm = scratch_path("module", "wasm");
    std::fs::write(&wasm, module).expect("write wasm");
    let spec = scratch_path("jobs", "json");
    std::fs::write(&spec, format!("[{{\"path\":{:?},\"calls\":[[\"main\"]]}}]", wasm.display().to_string())).expect("write jobs");
    let child = script(default_engine()).arg(&runner).arg(&spec).stdout(std::process::Stdio::piped()).spawn().expect("the engine");
    let result = wait_with_timeout(child, timeout);
    for p in [runner, wasm, spec] {
        let _ = std::fs::remove_file(p);
    }
    let (out, _) = result?;
    let line = String::from_utf8(out).expect("node output is UTF-8");
    let words: Vec<&str> = line.trim_end().split(' ').collect();
    assert_eq!(words[0], "OK", "Wasm failed: {}", line);
    Some(unhex(words[3]))
}

/// Runs `jobs` on all cores; `f` maps a job to its result, in order.
pub fn parallel<T: Sync, R: Send>(jobs: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get()).min(jobs.len().max(1));
    let next = AtomicU64::new(0);
    let mut results: Vec<Option<R>> = (0..jobs.len()).map(|_| None).collect();
    let slots: Vec<std::sync::Mutex<&mut Option<R>>> = results.iter_mut().map(std::sync::Mutex::new).collect();
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed) as usize;
                if i >= jobs.len() {
                    break;
                }
                let r = f(&jobs[i]);
                **slots[i].lock().unwrap() = Some(r);
            });
        }
    });
    drop(slots);
    results.into_iter().map(|r| r.expect("every job ran")).collect()
}

/// Whether the executables of program `i` of `n` run here. macOS looks at each new executable
/// before it starts, at twenty a second for the whole machine, so of many programs every fourth
/// has to do there. `VOW_ALL=1` runs all.
pub fn runs_natively(i: usize, n: usize) -> bool {
    static ALL: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let all = *ALL.get_or_init(|| host() != Target::Arm64Macos || std::env::var_os("VOW_ALL").is_some());
    all || n < 100 || i.is_multiple_of(4)
}

/// The way in which program `i` runs as a library, too, in place of all of them. On ARM64 the code of a library reaches its
/// memory as that of a program does, so a few are enough there.
fn library_mode(i: usize) -> Option<(bool, bool)> {
    (host() == Target::X86_64Linux || i % 16 == 7)
        .then_some(NATIVE_MODES[i % 3])
        .filter(|_| !matches!(host(), Target::X86_64Macos | Target::X86_64Windows | Target::Arm64Windows | Target::X86_64FreeBsd))
}

/// Runs every program on all three implementations and asserts that they agree: the
/// interpreter on the original program, Wasm modules and native executables in all
/// `NATIVE_MODES` (see [`runs_natively`]). Returns the interpreter's outcomes.
///
/// Of many programs every fourth runs a second time with sums that stop it ([`with_stops`]).
pub fn check_all(programs: &[(String, Program)]) -> Vec<Outcome> {
    if programs.len() >= 100 {
        let some = programs.iter().enumerate().step_by(4);
        let stopping = some.map(|(i, (name, p))| (format!("{name}, with stops"), with_stops(p, &mut Rng(i as u64))));
        let all: Vec<_> = programs.iter().cloned().chain(stopping).collect();
        let mut outcomes = check_these(&all);
        outcomes.truncate(programs.len());
        return outcomes;
    }
    check_these(programs)
}

/// Builds each program for all processors and systems, with and without the optimiser, and runs none: the validator refuses
/// no right program for one that is not here either.
pub fn built_for_all(programs: &[(String, Program)]) {
    parallel(programs, |(name, p)| {
        for (target, optimize) in Target::NATIVE.into_iter().flat_map(|t| [(t, true), (t, false)]) {
            let options = Options { optimize, most_memory: Some(1 << 30), ..Options::default() };
            if let Err(e) = vow_backend::emit_native(p, &options, target) {
                panic!("{name} for {target:?}, optimize: {optimize}: {e}");
            }
        }
    });
}

/// `p` where some of the sums, differences and products end the program if they do not fit, each with one of a few messages.
pub fn with_stops(p: &Program, rng: &mut Rng) -> Program {
    let mut p = p.clone();
    let from = p.data.last().map_or(0, |(at, bytes)| at + bytes.len() as i64).max(1 << 21);
    let texts: Vec<i64> = (0..5).map(|k| from + 64 * k).collect();
    p.data.extend(texts.iter().enumerate().map(|(k, at)| message(*at, &format!("{STOPPED}{k}\n"))));
    let share = [3, 15, 50, 100][rng.below(4)];
    p.funcs.iter_mut().for_each(|f| {
        each_prim(&mut f.body, &mut |op, args| {
            let new = match op {
                PrimOp::Add => PrimOp::AddOrStop,
                PrimOp::Sub => PrimOp::SubOrStop,
                PrimOp::Mul => PrimOp::MulOrStop,
                _ => return,
            };
            if rng.chance(share) {
                *op = new;
                args.push(int(texts[rng.below(texts.len())]));
            }
        });
    });
    p
}

/// What the validator cannot follow is made again with fewer passes, at last with those only that code generation needs. Each
/// of these levels has to do what the program does that has all of them.
#[cfg(debug_assertions)]
pub fn fewer_passes(programs: &[(String, Program)]) {
    use vow_backend::faults::{with, Fault, EVERYWHERE};
    let stopping = programs.iter().zip(0..).map(|((name, p), k)| (format!("{name}, with stops"), with_stops(p, &mut Rng(k))));
    let all: Vec<_> = programs.iter().cloned().chain(stopping).collect();
    let run = |elf: &[u8]| run_elf_timeout(elf, std::time::Duration::from_secs(20));
    let changed = parallel(&all, |(name, p)| {
        let make = |target| vow_backend::emit_native(p, &Options { most_memory: Some(1 << 30), ..Options::default() }, target);
        let whole = make(host()).unwrap_or_else(|e| panic!("{name}: {e}"));
        let right = run(&whole);
        // The last one takes what is not compared to the end, as if that took too long each time.
        [Fault::Fewer(1), Fault::Fewer(2), Fault::Fewer(3), Fault::Fewer(4), Fault::Endless].map(|level| {
            for target in Target::NATIVE.into_iter().filter(|t| *t != host()) {
                let made = with(level, EVERYWHERE, || make(target)).0;
                assert!(made.is_ok(), "{name}, {level:?}, {target:?}: {:?}", made.err());
            }
            let code = with(level, EVERYWHERE, || make(host())).0.unwrap_or_else(|e| panic!("{name}, {level:?}: {e}"));
            assert_eq!(run(&code), right, "{name}, {level:?}");
            code != whole
        })
    });
    for level in 0..5 {
        let changed = changed.iter().filter(|c| c[level]).count();
        assert!(changed > all.len() / 10, "level {} changes only {changed} programs", level + 1);
    }
}

/// What the messages of [`with_stops`] begin with.
pub const STOPPED: &str = "stopped at ";

/// The text of a sum that does not fit, as data at `at`.
pub fn message(at: i64, text: &str) -> (i64, Vec<u8>) {
    let mut bytes = (text.len() as i64).to_le_bytes().to_vec();
    bytes.extend([0; 8]);
    bytes.extend(text.as_bytes());
    (at, bytes)
}

fn each_prim(e: &mut Expr, f: &mut impl FnMut(&mut PrimOp, &mut Vec<Expr>)) {
    match e {
        Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
        Expr::Let { val, body, .. } => [val, body].into_iter().for_each(|x| each_prim(x, f)),
        Expr::Prim { op, args } => {
            args.iter_mut().for_each(|a| each_prim(a, f));
            f(op, args);
        }
        Expr::Call { args, .. } | Expr::CallImport { args, .. } | Expr::Ctor { args, .. } | Expr::Spawn { args, .. } => {
            args.iter_mut().for_each(|a| each_prim(a, f));
        }
        Expr::Par { calls, body } => {
            calls.iter_mut().flat_map(|c| &mut c.args).for_each(|a| each_prim(a, f));
            each_prim(body, f);
        }
        Expr::If { cond, then, els, .. } => [cond, then, els].into_iter().for_each(|x| each_prim(x, f)),
        Expr::Match { scrut, arms, .. } => {
            each_prim(scrut, f);
            arms.iter_mut().for_each(|a| each_prim(&mut a.body, f));
        }
    }
}

/// What a native program writes for `want`: its output, and the message of a sum that did not fit ([`run_elf_status`]).
fn written(p: &Program, want: &Outcome) -> Vec<u8> {
    let mut out = want.output.clone();
    if let Exit::Abort(code) = want.exit {
        out.extend(p.data.iter().filter(|(at, _)| code >> 8 == *at && *at != 0).flat_map(|(_, bytes)| &bytes[16..]));
    }
    out
}

fn check_these(programs: &[(String, Program)]) -> Vec<Outcome> {
    if !(0..programs.len()).all(|i| runs_natively(i, programs.len())) {
        println!("skipped: the executables of three programs in four, which macOS starts slowly; VOW_ALL=1 runs them");
    }
    let expected: Vec<Outcome> = parallel(programs, |(name, p)| {
        let run = interp_session(p, &[("main", vec![])], None).unwrap_or_else(|e| panic!("{}: interpret: {}", name, e));
        Outcome { output: run.output, exit: run.exits[0] }
    });
    /// The modes of `emit_with_long_branches`, where that makes a program.
    const LONG_BRANCHES: [(bool, bool); 2] = [(false, true), (true, false)];
    // Modules and executables, both in the order of `NATIVE_MODES`; then those with long branches.
    type Emitted = (Vec<Vec<u8>>, Vec<Vec<u8>>);
    let emitted: Vec<Emitted> = parallel(programs, |(name, p)| {
        let wasm = |mode| {
            let wasm = emit_wasm_in(p, mode).unwrap_or_else(|e| panic!("{} (optimize, checks {:?}): emit_wasm: {}", name, mode, e));
            assert_eq!(wasm, emit_wasm_in(p, mode).unwrap(), "{}: Wasm output is deterministic", name);
            wasm
        };
        let native = |mode| {
            let elf = emit_native(p, mode).unwrap_or_else(|e| panic!("{} (optimize, checks {:?}): emit_elf: {}", name, mode, e));
            assert_eq!(elf, emit_native(p, mode).unwrap(), "{}: ELF output is deterministic", name);
            elf
        };
        let mut executables = NATIVE_MODES.map(native).to_vec();
        executables.extend(LONG_BRANCHES.iter().filter_map(|mode| emit_with_long_branches(p, *mode)));
        (NATIVE_MODES.map(wasm).to_vec(), executables)
    });
    let numbered: Vec<usize> = (0..programs.len()).filter(|i| runs_natively(*i, programs.len())).collect();
    parallel(&numbered, |i| {
        let Some((optimize, bounds_checks)) = library_mode(*i) else { return };
        let (name, p) = &programs[*i];
        let options = Options { optimize, bounds_checks, most_memory: MOST_MEMORY, ..Options::default() };
        let Some(bytes) = library::emit(p, options, host()) else { return };
        let what = format!("{name} (a library: optimize, checks {:?})", (optimize, bounds_checks));
        let (output, status) = library::run(&bytes).unwrap_or_else(|e| panic!("{what}: {e}"));
        let got = Outcome { output, exit: expected[*i].exit };
        assert!(got == expected[*i], "{what} disagrees with the interpreter:\n{}", diff(&got, &expected[*i]));
        assert_eq!(status, expected[*i].exit.status(), "{what}: status");
    });
    let modules: Vec<(Vec<u8>, Vec<Call>)> = emitted.iter().flat_map(|e| &e.0).map(|w| (w.clone(), vec![("main", vec![])])).collect();
    let natively = emitted.iter().enumerate().filter(|(i, _)| runs_natively(*i, programs.len()));
    let elfs: Vec<&Vec<u8>> = natively.flat_map(|(_, e)| &e.1).collect();
    let mut wasm_runs = run_wasm_sessions(&modules).into_iter();
    let mut elf_runs = parallel(&elfs, |elf| run_elf_bounded(elf)).into_iter();
    for (i, ((name, p), want)) in programs.iter().zip(&expected).enumerate() {
        for mode in NATIVE_MODES {
            let name = format!("{} (optimize, checks {:?})", name, mode);
            let wasm = wasm_runs.next().expect("one Wasm run per module");
            let (interface, session) = wasm.unwrap_or_else(|e| panic!("{}: Wasm failed: {}", name, e));
            assert_eq!(interface, expected_interface(p), "{}: Wasm module interface", name);
            let got = Outcome { output: session.output, exit: session.exits[0] };
            assert!(got == *want, "{}: Wasm disagrees with the interpreter:\n{}", name, diff(&got, want));
        }
        if !runs_natively(i, programs.len()) {
            continue;
        }
        let long = LONG_BRANCHES.iter().filter(|_| host().arm64()).map(|mode| (*mode, ", long branches"));
        for (mode, how) in NATIVE_MODES.map(|mode| (mode, "")).into_iter().chain(long) {
            let name = format!("{} (optimize, checks {:?}{})", name, mode, how);
            let elf = elf_runs.next().expect("one ELF run per executable");
            let (output, status) = elf.unwrap_or_else(|e| panic!("{}: ELF: {}", name, e));
            let got = Outcome { output, exit: want.exit };
            let want = &Outcome { output: written(p, want), exit: want.exit };
            assert!(got == *want, "{}: ELF output disagrees with the interpreter:\n{}", name, diff(&got, want));
            assert_eq!(status, want.exit.status(), "{}: ELF exit status disagrees with the interpreter", name);
        }
    }
    expected
}

/// A readable account of two outcomes that differ (outputs may be megabytes).
fn diff(got: &Outcome, want: &Outcome) -> String {
    let at = got.output.iter().zip(&want.output).position(|(a, b)| a != b).unwrap_or(got.output.len().min(want.output.len()));
    let show = |o: &[u8]| String::from_utf8_lossy(&o[at.saturating_sub(40)..o.len().min(at + 40)]).into_owned();
    format!(
        "exit {:?} vs {:?}; output lengths {} vs {}; first difference at byte {}: {:?} vs {:?}",
        got.exit,
        want.exit,
        got.output.len(),
        want.output.len(),
        at,
        show(&got.output),
        show(&want.output)
    )
}

/// Checks one program on all three, plus with its result printed so the full 64-bit
/// result crosses the ELF boundary; returns the interpreter's outcome.
pub fn check(name: &str, p: Program) -> Outcome {
    let printing = print_result(p.clone());
    let outcomes = check_all(&[(name.to_string(), p), (format!("{} (result printed)", name), printing)]);
    outcomes[0].clone()
}

/// `check`, then asserts the interpreter's outcome is `printed` and `result`.
pub fn expect(name: &str, p: Program, printed: &[i64], result: i64) {
    let got = check(name, p);
    assert_eq!(got, Outcome::returned(printed, result), "{}: interpreter outcome", name);
}

/// `check_all` on one program, then asserts the interpreter's outcome is `want`.
pub fn expect_outcome(name: &str, p: Program, want: Outcome) {
    let got = check_all(&[(name.to_string(), p)]).remove(0);
    assert!(got == want, "{}: interpreter outcome:\n{}", name, diff(&got, &want));
}

/// The seeds asked for by the environment variable `VOW_SEEDS`, `from..to` or one number.
pub fn seeds() -> std::ops::Range<u64> {
    let s = std::env::var("VOW_SEEDS").expect("VOW_SEEDS");
    let (a, b) = s.split_once("..").unwrap_or((&s, ""));
    let a: u64 = a.parse().expect("a seed");
    a..b.parse().unwrap_or(a + 1)
}
