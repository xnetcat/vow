//! Programs of the tests as libraries for C. On x86-64 the memory of one is wherever the system puts it, and the code reaches
//! it through `gs`: an access without that is an error that no executable shows. So the generators of programs run some of
//! theirs in this way, too, and compare.
//!
//! The host is the test itself, started again: it loads the library, calls its only function, and ends with what that gives.

use super::*;
use std::ffi::{c_char, c_int, c_void, CString};
use std::io::Write;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::process::CommandExt;
use vow_ir::foreign::{CNumber, CValue, Entry, Foreign, Pass, LIBRARY};

/// Names the file, for the host.
const PATH: &str = "VOW_TEST_LIBRARY";
/// What the host prints before it calls: the harness of the tests has printed something, too.
const START: &[u8] = b"\0start\n";

extern "C" {
    fn dlopen(path: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(library: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
}

/// `p` as a shared library, whose function is the `main` of `p`. `None` if it has threads, which a library cannot.
pub fn emit(p: &Program, options: Options, target: Target) -> Option<Vec<u8>> {
    let mut p = p.clone();
    let entry = Entry { func: p.main, args: vec![], ret: Some(CValue::number(CNumber::WORD)) };
    let list = Foreign { args: vec![Pass::Function(Box::new(entry))], ret: None };
    let import = ImportId(p.imports.len() as u32);
    p.imports.push(Import { module: "c".into(), name: LIBRARY.into(), params: vec![], ret: Ty::Unit, c: Some(Box::new(list)) });
    p.main = FuncId(p.funcs.len() as u32);
    let body = Expr::Let { local: LocalId(0), val: Box::new(Expr::CallImport { import, args: vec![] }), body: Box::new(int(0)) };
    p.funcs.push(Func { name: "library".into(), params: 0, locals: vec![Ty::Unit], ret: Ty::I64, body });
    let kind = vow_backend::Kind::Shared;
    let library = vow_backend::Library { kind, name: "libprogram".into(), symbols: vec!["program_main".into()] };
    match vow_backend::emit_native(&p, &Options { library: Some(library), ..options }, target) {
        Ok(bytes) => Some(bytes),
        Err(e) if e.to_string().contains("cannot use threads") => None,
        Err(e) => panic!("emit a library: {e}"),
    }
}

/// Calls the function of a library in a process of its own: what that prints, and the lower byte of what it gives, or the
/// status with which it ends the process.
pub fn run(bytes: &[u8]) -> Result<(Vec<u8>, i32), String> {
    let path = scratch_path("library", "so");
    std::fs::write(&path, bytes).expect("write a library");
    let mut host = Command::new(std::env::current_exe().expect("the test"));
    // As much stack as a program has.
    host.args(["--exact", "common::library::host", "--nocapture"]).env(PATH, &path).env("RUST_MIN_STACK", "8388608");
    ends_alone(&mut host, 2 * RUN_LIMIT);
    let child = host.arg0("host").stdin(stdin_file()).stdout(std::process::Stdio::piped()).spawn().expect("start the host");
    let result = wait_with_timeout(child, RUN_LIMIT);
    let _ = std::fs::remove_file(&path);
    let (out, status) = result.ok_or_else(|| format!("still running after {RUN_LIMIT:?}"))?;
    let at = out.windows(START.len()).position(|w| w == START).ok_or("the host did not start")?;
    let out = out[at + START.len()..].to_vec();
    match status.code() {
        Some(code) => Ok((out, code)),
        None => Err(killed(status, &out)),
    }
}

/// Not a test: the process that [`run`] starts.
#[test]
fn host() {
    let Some(path) = std::env::var_os(PATH) else { return };
    let path = CString::new(path.as_bytes()).unwrap();
    // Safety: the library is one that `emit` made, whose function takes nothing and gives an `int64_t`.
    let result = unsafe {
        let library = dlopen(path.as_ptr(), 2);
        assert!(!library.is_null(), "{:?}", std::ffi::CStr::from_ptr(dlerror()));
        let main = dlsym(library, c"program_main".as_ptr());
        assert!(!main.is_null(), "no function");
        std::io::stdout().write_all(START).unwrap();
        std::io::stdout().flush().unwrap();
        let mut kept = KEPT;
        let result = call(main, kept.as_mut_ptr());
        if kept != KEPT {
            // Each status is one that a program may end with.
            eprintln!("registers that belong to the caller have changed: {kept:x?}");
            std::process::abort();
        }
        result
    };
    std::process::exit((result & 0xFF) as i32);
}

/// What the registers hold during the call that a function has to give back as it got them.
const KEPT: [u64; 18] = {
    let mut out = [0; 18];
    let mut i = 0;
    while i < 18 {
        out[i] = 0x7FF1_2345_6789_AB00 + i as u64;
        i += 1;
    }
    out
};

extern "C" {
    /// Calls `main` with the registers that belong to the caller as `kept` says, and writes there what they are afterwards.
    fn vow_test_keeping(main: *mut c_void, kept: *mut u64) -> i64;
}

// x19 to x28, and the lower halves of v8 to v15.
#[cfg(target_arch = "aarch64")]
std::arch::global_asm!(
    ".globl vow_test_keeping",
    ".globl _vow_test_keeping",
    ".p2align 2",
    "vow_test_keeping:",
    "_vow_test_keeping:",
    "stp x29, x30, [sp, #-176]!",
    "stp x19, x20, [sp, #16]",
    "stp x21, x22, [sp, #32]",
    "stp x23, x24, [sp, #48]",
    "stp x25, x26, [sp, #64]",
    "stp x27, x28, [sp, #80]",
    "stp d8, d9, [sp, #96]",
    "stp d10, d11, [sp, #112]",
    "stp d12, d13, [sp, #128]",
    "stp d14, d15, [sp, #144]",
    "str x1, [sp, #160]",
    "ldp x19, x20, [x1]",
    "ldp x21, x22, [x1, #16]",
    "ldp x23, x24, [x1, #32]",
    "ldp x25, x26, [x1, #48]",
    "ldp x27, x28, [x1, #64]",
    "ldp d8, d9, [x1, #80]",
    "ldp d10, d11, [x1, #96]",
    "ldp d12, d13, [x1, #112]",
    "ldp d14, d15, [x1, #128]",
    "blr x0",
    "ldr x1, [sp, #160]",
    "stp x19, x20, [x1]",
    "stp x21, x22, [x1, #16]",
    "stp x23, x24, [x1, #32]",
    "stp x25, x26, [x1, #48]",
    "stp x27, x28, [x1, #64]",
    "stp d8, d9, [x1, #80]",
    "stp d10, d11, [x1, #96]",
    "stp d12, d13, [x1, #112]",
    "stp d14, d15, [x1, #128]",
    "ldp x19, x20, [sp, #16]",
    "ldp x21, x22, [sp, #32]",
    "ldp x23, x24, [sp, #48]",
    "ldp x25, x26, [sp, #64]",
    "ldp x27, x28, [sp, #80]",
    "ldp d8, d9, [sp, #96]",
    "ldp d10, d11, [sp, #112]",
    "ldp d12, d13, [sp, #128]",
    "ldp d14, d15, [sp, #144]",
    "ldp x29, x30, [sp], #176",
    "ret",
);

// rbx, rbp and r12 to r15.
#[cfg(target_arch = "x86_64")]
std::arch::global_asm!(
    ".globl vow_test_keeping",
    ".globl _vow_test_keeping",
    "vow_test_keeping:",
    "_vow_test_keeping:",
    "push rbx",
    "push rbp",
    "push r12",
    "push r13",
    "push r14",
    "push r15",
    "push rsi",
    "mov rbx, [rsi]",
    "mov rbp, [rsi + 8]",
    "mov r12, [rsi + 16]",
    "mov r13, [rsi + 24]",
    "mov r14, [rsi + 32]",
    "mov r15, [rsi + 40]",
    "call rdi",
    "pop rsi",
    "mov [rsi], rbx",
    "mov [rsi + 8], rbp",
    "mov [rsi + 16], r12",
    "mov [rsi + 24], r13",
    "mov [rsi + 32], r14",
    "mov [rsi + 40], r15",
    "pop r15",
    "pop r14",
    "pop r13",
    "pop r12",
    "pop rbp",
    "pop rbx",
    "ret",
);

#[cfg(target_arch = "x86_64")]
unsafe fn call(main: *mut c_void, kept: *mut u64) -> i64 {
    if !std::arch::is_x86_feature_detected!("avx") {
        return vow_test_keeping(main, kept);
    }
    let result: i64;
    let mut upper = [0u8; 16];
    // They are clear before the call, and whatever the function leaves in one of them stays: it would slow down the host.
    std::arch::asm!(
        "vzeroupper",
        "call {keeping}",
        "vextractf128 xmm0, ymm0, 1",
        "vextractf128 xmm1, ymm1, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm2, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm3, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm4, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm5, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm6, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm7, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm8, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm9, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm10, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm11, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm12, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm13, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm14, 1",
        "vorps xmm0, xmm0, xmm1",
        "vextractf128 xmm1, ymm15, 1",
        "vorps xmm0, xmm0, xmm1",
        "vmovups [r12], xmm0",
        "vzeroupper",
        keeping = sym vow_test_keeping,
        inout("rdi") main => _,
        inout("rsi") kept => _,
        // In a register that a function keeps, but for `rbx`, which the compiler does not give.
        in("r12") upper.as_mut_ptr(),
        out("rax") result,
        clobber_abi("C"),
    );
    if upper != [0; 16] {
        eprintln!("the upper halves of the registers for floats are not clear");
        std::process::abort();
    }
    result
}

#[cfg(not(target_arch = "x86_64"))]
unsafe fn call(main: *mut c_void, kept: *mut u64) -> i64 {
    vow_test_keeping(main, kept)
}
