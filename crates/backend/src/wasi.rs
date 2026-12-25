//! Functions of WASI preview 1, which a program can import like any other host function: numbers of 64 bits in the
//! IR. The module imports them with the types they have, and calls each through an adapter that cuts the
//! numbers of 32 bits and extends the result.

use crate::wasm::{op, uleb, Types};
use vow_ir::{Import, Program, Ty};

/// The module that a host of WASI preview 1 provides.
pub const MODULE: &str = "wasi_snapshot_preview1";

/// The function that ends the program: the only one without a result.
pub const EXIT: &str = "proc_exit";

/// The name of each function and its parameters: `4` for an `i32` and `8` for an `i64`. All others than [`EXIT`] return an
/// error number, an `i32`.
const FUNCTIONS: &[(&str, &str)] = &[
    ("args_get", "44"),
    ("args_sizes_get", "44"),
    ("clock_time_get", "484"),
    ("environ_get", "44"),
    ("environ_sizes_get", "44"),
    ("fd_close", "4"),
    ("fd_fdstat_get", "44"),
    ("fd_filestat_get", "44"),
    ("fd_prestat_dir_name", "444"),
    ("fd_prestat_get", "44"),
    ("fd_read", "4444"),
    ("fd_readdir", "44484"),
    ("fd_seek", "4844"),
    ("fd_sync", "4"),
    ("fd_write", "4444"),
    ("path_create_directory", "444"),
    ("path_filestat_get", "44444"),
    ("path_open", "444448844"),
    ("path_remove_directory", "444"),
    ("path_rename", "444444"),
    ("path_unlink_file", "444"),
    ("poll_oneoff", "4444"),
    ("proc_exit", "4"),
    ("random_get", "44"),
];

/// How a program imports the function `name`.
pub fn import(name: &str) -> Option<Import> {
    let (_, params) = FUNCTIONS.iter().find(|(n, _)| *n == name)?;
    let ret = if name == EXIT { Ty::Unit } else { Ty::I64 };
    Some(Import { module: MODULE.into(), name: name.into(), params: vec![Ty::I64; params.len()], ret })
}

/// The parameters that an import has in WebAssembly, if it is a function of WASI and needs an adapter.
fn narrow(of: &Import) -> Option<&'static [u8]> {
    if of.module != MODULE || import(&of.name).as_ref() != Some(of) {
        return None;
    }
    FUNCTIONS.iter().find(|(n, _)| *n == of.name).map(|(_, p)| p.as_bytes())
}

/// The type of an import in the module, if it is not that of its numbers in the IR.
pub(crate) fn type_of(import: &Import, types: &mut Types) -> Option<u32> {
    let params = narrow(import)?.iter().map(|p| if *p == b'4' { op::I32 } else { op::I64 }).collect();
    Some(types.index_of(params, if import.ret == Ty::Unit { vec![] } else { vec![op::I32] }))
}

/// The function that calls `import`, the function `target` of the module, with numbers of 64 bits.
pub(crate) fn adapter(import: &Import, target: u32) -> Option<Vec<u8>> {
    let mut c = vec![0]; // no locals
    for (i, p) in (0u8..).zip(narrow(import)?) {
        c.extend_from_slice(&[op::LOCAL_GET, i]);
        if *p == b'4' {
            c.push(op::I32_WRAP_I64);
        }
        if import.name == EXIT {
            c.extend_from_slice(&[op::I32_CONST, 0xFF, 0x01, op::I32_AND]); // as other systems do
        }
    }
    c.push(op::CALL);
    uleb(&mut c, u64::from(target));
    if import.ret != Ty::Unit {
        c.push(op::I64_EXTEND_I32_U);
    }
    c.push(op::END);
    Some(c)
}

/// The import that ends the program, which `Abort` then calls instead of the runtime's own.
pub(crate) fn exit(program: &Program) -> Option<usize> {
    program.imports.iter().position(|i| i.name == EXIT && narrow(i).is_some())
}
