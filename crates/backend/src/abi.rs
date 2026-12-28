//! Hosts that want numbers of 32 bits, where a program has only those of 64: WASI preview 1, and the component model. The module
//! imports and exports functions with the types that these have, and an adapter beside each cuts and extends the
//! numbers.
//!
//! The IR has the types of WASI's functions in no place, so they are here. For the component model the producer of the
//! program says them in the names ([`canonical`]).

use crate::wasm::{op, uleb, Types};
use vow_ir::{FuncId, Import, Program, Ty};

/// The module that a host of WASI preview 1 provides.
pub const MODULE: &str = "wasi_snapshot_preview1";

/// The function that ends the program: the only one without a result.
pub const EXIT: &str = "proc_exit";

/// The name of each function and the kinds of its parameters: `4` for an `i32`, `8` for an `i64`. All others than [`EXIT`]
/// return an error number, an `i32`.
const FUNCTIONS: &[(&str, &str)] = &[
    ("args_get", "44"),
    ("args_sizes_get", "44"),
    ("clock_time_get", "484"),
    ("environ_get", "44"),
    ("environ_sizes_get", "44"),
    ("fd_close", "4"),
    ("fd_fdstat_get", "44"),
    ("fd_filestat_get", "44"),
    ("fd_filestat_set_size", "48"),
    ("fd_prestat_dir_name", "444"),
    ("fd_prestat_get", "44"),
    ("fd_read", "4444"),
    ("fd_readdir", "44484"),
    ("fd_seek", "4844"),
    ("fd_sync", "4"),
    ("fd_write", "4444"),
    ("path_create_directory", "444"),
    ("path_filestat_get", "44444"),
    ("path_link", "4444444"),
    ("path_open", "444448844"),
    ("path_readlink", "444444"),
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
    Some(Import { module: MODULE.into(), name: name.into(), params: vec![Ty::I64; params.len()], ret, c: None })
}

/// What a name begins with that says the types of a function.
const CANONICAL: &str = "canonical/";

/// The name of an export, or the module of an import, whose function has these kinds of parameters and result in
/// WebAssembly: `4` for an `i32`, `8` for an `i64` and `d` for an `f64`. In the IR they are `I64`, or `F64`. A
/// module with such an export has none for `main`, and an `Abort` in it is a trap.
pub fn canonical(params: &str, ret: &str, name: &str) -> String {
    format!("{CANONICAL}{params}/{ret}/{name}")
}

/// The kinds of the parameters and of the result, and the name.
struct Signature<'a> {
    params: &'a [u8],
    ret: &'a [u8],
    name: &'a str,
}

fn signature(name: &str) -> Option<Signature<'_>> {
    let (params, rest) = name.strip_prefix(CANONICAL)?.split_once('/')?;
    let (ret, name) = rest.split_once('/')?;
    Some(Signature { params: params.as_bytes(), ret: ret.as_bytes(), name })
}

/// The name of a module or an export as it is in the module.
pub(crate) fn plain(name: &str) -> &str {
    signature(name).map_or(name, |s| s.name)
}

/// Whether the program is for a component.
pub(crate) fn is_canonical(program: &Program) -> bool {
    program.exports.iter().any(|e| signature(&e.name).is_some())
}

/// The kinds of an import that needs an adapter.
fn of_import(import: &Import) -> Option<Signature<'_>> {
    if let Some(s) = signature(&import.module) {
        return Some(s);
    }
    if import.module != MODULE || self::import(&import.name).as_ref() != Some(import) {
        return None;
    }
    let (name, params) = FUNCTIONS.iter().find(|(n, _)| *n == import.name)?;
    Some(Signature { params: params.as_bytes(), ret: if *name == EXIT { b"" } else { b"4" }, name })
}

fn type_index(s: &Signature, types: &mut Types) -> u32 {
    let of = |kinds: &[u8]| {
        kinds
            .iter()
            .map(|k| match k {
                b'4' => op::I32,
                b'd' => op::F64,
                _ => op::I64,
            })
            .collect()
    };
    types.index_of(of(s.params), of(s.ret))
}

/// The type of an import in the module, if it needs an adapter.
pub(crate) fn import_type(import: &Import, types: &mut Types) -> Option<u32> {
    of_import(import).map(|s| type_index(&s, types))
}

/// Calls the function `target`: `into` changes a number of 32 bits among the arguments, `out` one that is the result.
fn call(s: &Signature, target: u32, into: &[u8], out: u8) -> Vec<u8> {
    let mut c = vec![0]; // no locals
    for (i, kind) in (0u64..).zip(s.params) {
        c.push(op::LOCAL_GET);
        uleb(&mut c, i);
        if *kind == b'4' {
            c.extend_from_slice(into);
        }
    }
    c.push(op::CALL);
    uleb(&mut c, u64::from(target));
    if s.ret == b"4" {
        c.push(out);
    }
    c.push(op::END);
    c
}

/// The function that calls `import`, the function `target` of the module, with numbers of 64 bits.
pub(crate) fn import_adapter(import: &Import, target: u32) -> Option<Vec<u8>> {
    // Systems take the low eight bits of a status.
    let cut: &[u8] = if import.name == EXIT { &[op::I32_WRAP_I64, op::I32_CONST, 0xFF, 0x01, op::I32_AND] } else { &[op::I32_WRAP_I64] };
    of_import(import).map(|s| call(&s, target, cut, op::I64_EXTEND_I32_U))
}

/// The type and the code of the function that a host calls for the export `name` of the function `target`.
pub(crate) fn export_adapter(name: &str, target: u32, types: &mut Types) -> Option<(u32, Vec<u8>)> {
    signature(name).map(|s| (type_index(&s, types), call(&s, target, &[op::I64_EXTEND_I32_U], op::I32_WRAP_I64)))
}

/// The name of the export that is none: the function that ends the program, given what `Abort` gets. A program for a host of WASI
/// has it, because such a host shows no message for a sum that does not fit (`134 + 256 * text`).
pub const STOP: &str = "vow:stop";

/// The function [`STOP`], which `Abort` then calls.
pub(crate) fn stop(program: &Program) -> Option<FuncId> {
    program.exports.iter().find(|e| e.name == STOP).map(|e| e.func)
}

/// The import that ends the program, which `Abort` then calls instead of the runtime's own.
pub(crate) fn exit(program: &Program) -> Option<usize> {
    program.imports.iter().position(|i| i.name == EXIT && of_import(i).is_some())
}
