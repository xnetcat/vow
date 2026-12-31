//! Calls of C on the native targets, as far as they are the same for every processor.
//!
//! In the graph of `mir.rs` a call of the import `k` is one of a function behind those of the program
//! and `run`: the *stub* of the import, which takes and gives the numbers of `vow_ir::foreign`
//! like any function, and calls C as `cabi.rs` says (`a64c.rs`, `x86c.rs`). The passes know nothing of what a stub
//! does, so they take it to do anything.

use crate::cabi::Imports;
use crate::check::Uses;
use crate::layout::Layout;
use crate::limits::MAX_PARAM_SLOTS;
use crate::mir::{Class, Fun, Inst, RtFn, Term};
use crate::x86par::Records;
use crate::{library, BackendError, Options, Target};
use vow_core::foreign::{message, Message};
use vow_ir::foreign::{CNumber, Foreign, Pass, POINTER};
use vow_ir::{Import, Program, Ty};

/// The C library of Windows, which is a part of the system since Windows 10 and which C programs of today use.
pub(crate) const UCRT: &str = "ucrtbase.dll";

/// The library of the functions that all code for messages of Objective-C needs.
pub(crate) const OBJC: &str = "/usr/lib/libobjc.A.dylib";

/// What a program says when C calls it with a null pointer for a `c.in(T)`. `vow-lower` has the same for other values.
pub(crate) const NO_VALUE: &[u8] = b"C gave a null pointer where the declaration says that there is a value\n";

/// Which function in the graph is the stub of the first import.
pub(crate) fn first_stub(program: &Program, records: &Records) -> usize {
    program.funcs.len() + usize::from(!records.targets.is_empty())
}

/// How many functions stand behind those of the program and `run`.
pub(crate) fn stubs(program: &Program) -> usize {
    if program.calls_c() {
        program.imports.len()
    } else {
        0
    }
}

/// The class of a number in a register.
pub(crate) fn class(n: CNumber) -> Class {
    if n.float {
        Class::Float
    } else {
        Class::Int
    }
}

/// The numbers that a stub gives: when there are several, behind the 0 that a value of a data type starts with.
pub(crate) fn results(c: &Foreign) -> Vec<Class> {
    given(c.gives())
}

/// The same for a function of the program that gives these numbers to C.
pub(crate) fn given(numbers: impl Iterator<Item = CNumber>) -> Vec<Class> {
    let numbers: Vec<Class> = numbers.map(class).collect();
    if numbers.len() > 1 {
        [vec![Class::Int], numbers].concat()
    } else {
        numbers
    }
}

/// Stands for the stub of the import `k` in the passes over all functions: it has its parameters, and gives anything.
pub(crate) fn stand_in(k: usize, import: &Import) -> Fun {
    let mut f = Fun::default();
    let Some(c) = &import.c else { return f };
    f.params = c.takes().map(|n| f.fresh_of(class(n))).collect();
    let rets: Vec<_> = results(c).into_iter().map(|c| f.fresh_of(c)).collect();
    let any = |v: &u32| Inst::Rt { f: RtFn::Host(k as u32), args: Vec::new(), ret: Some(*v) };
    let insts = rets.iter().map(any).collect();
    f.add_block(Vec::new(), insts, Term::Ret(rets.into_iter().map(crate::mir::Op::V).collect()));
    f
}

/// What stands for the argument that is the object or class of a message, and its name.
pub(crate) fn message_of(import: &Import) -> Option<Message<'_>> {
    message(&import.name)
}

/// Whether nobody knows how much stack a call of `import` takes. It is known of the functions that `vow-lower` calls itself to copy
/// texts: they call nothing back, and what they need is a part of `stack::ROUTINES_SYSTEM`.
pub(crate) fn takes_any_stack(import: &Import) -> bool {
    let of_the_system = ["c", "libc.so.6", "/usr/lib/libSystem.B.dylib", UCRT].contains(&&import.module[..]);
    import.c.is_some() && !(of_the_system && ["strlen", "memcpy", "memset", "malloc"].contains(&&import.name[..]))
}

/// The invariants of [`vow_ir::foreign`].
pub(crate) fn check(program: &Program, layout: &Layout) -> Result<(), BackendError> {
    let number = |n: CNumber, ty: Ty| match ty {
        Ty::F64 => n.float && n.bytes >= 4 && !n.truth,
        Ty::Bool => n == CNumber::TRUTH,
        Ty::I64 => !n.float && !n.truth,
        _ => false,
    };
    for (i, import) in program.imports.iter().enumerate() {
        let Some(c) = &import.c else { continue };
        if library::is_list(import) && !(c.ret.is_none() && c.args.iter().all(|a| matches!(a, Pass::Function(_)))) {
            return Err(BackendError::new("the functions of a library are not all functions"));
        }
        let bad = |what: &str| Err(BackendError::new(format!("import {i} ({}): {what}", import.name)));
        let targets = c.args.iter().filter(|a| matches!(a, Pass::Target)).count();
        if targets != usize::from(import.name == POINTER) || targets == 1 && c.args.first() != Some(&Pass::Target) {
            return bad("the pointer to the function is not its first parameter");
        }
        if c.args.contains(&Pass::Memory) {
            return bad("a pointer of C goes to C as an address of the program");
        }
        let values = c.args.iter().filter_map(|a| match a {
            Pass::Value(v) | Pass::In(v) | Pass::Out(v) | Pass::InOut(v) => Some(v),
            _ => None,
        });
        for v in values.chain(&c.ret) {
            let mut end = 0;
            for (at, n) in &v.numbers {
                if !matches!(n.bytes, 1 | 2 | 4 | 8) || at % u32::from(n.bytes) != 0 || *at < end {
                    return bad("the numbers of a value are not laid out as C does");
                }
                end = at + u32::from(n.bytes);
            }
            if v.numbers.is_empty() || end > v.size || !matches!(v.align, 1 | 2 | 4 | 8) || v.size % v.align != 0 {
                return bad("a value of C has another size");
            }
        }
        if c.takes().count() != import.params.len() || !c.takes().zip(&import.params).all(|(n, t)| number(n, *t)) {
            return bad("its parameters are not the numbers that C gets");
        }
        // Whether a result of this type is these numbers.
        let fits = |gives: &[CNumber], ret: Ty| match (gives, ret) {
            ([], Ty::Unit) => true,
            ([n], ty) => number(*n, ty),
            (ns, Ty::Data(t)) => match program.types.get(t.0 as usize).map(|t| &t.ctors[..]) {
                Some([one]) => one.fields.len() == ns.len() && ns.iter().zip(&one.fields).all(|(n, t)| number(*n, *t)),
                _ => false,
            },
            _ => false,
        };
        if !fits(&c.gives().collect::<Vec<_>>(), import.ret) {
            return bad("its result is not the numbers that C gives");
        }
        if matches!(import.ret, Ty::Data(_)) && u64::from(layout.slots(import.ret)) > MAX_PARAM_SLOTS {
            return Err(BackendError::limit(format!("{} gives more than {MAX_PARAM_SLOTS} numbers", import.name)));
        }
        for e in c.entries() {
            let Some(f) = program.funcs.get(e.func.0 as usize) else { return bad("a function for C does not exist") };
            let plain = e.args.iter().all(|a| matches!(a, Pass::Value(_) | Pass::Address | Pass::Memory | Pass::In(_)));
            let takes: Vec<CNumber> = e.args.iter().flat_map(|a| a.takes().iter().map(|(_, n)| *n)).collect();
            let params = &f.locals[..f.params as usize];
            let numbers: Vec<CNumber> = e.ret.iter().flat_map(|v| v.numbers.iter().map(|(_, n)| *n)).collect();
            let ret = fits(&numbers, f.ret) && (!matches!(f.ret, Ty::Data(_)) || u64::from(layout.slots(f.ret)) <= MAX_PARAM_SLOTS);
            if e.args.contains(&Pass::Memory) && !library::is_list(import) {
                return bad("only a function of a library gets a pointer as an address of the program");
            }
            if !plain || !ret || takes.len() != params.len() || !takes.iter().zip(params).all(|(n, t)| number(*n, *t)) {
                return bad("a function for C has another type");
            }
        }
    }
    Ok(())
}

/// What a target cannot do for a program.
pub(crate) fn supported(program: &Program, uses: &Uses, target: Target) -> Result<(), BackendError> {
    if !uses.foreign {
        return Ok(());
    }
    if target == Target::X86_64FreeBsd {
        return Err(BackendError::unsupported("on FreeBSD a program cannot call C yet"));
    }
    let macos = target.macos();
    if let (Some(m), false) = (program.imports.iter().find(|i| i.c.is_some() && message_of(i).is_some()), macos) {
        return Err(BackendError::unsupported(format!("{} is a message of Objective-C, which {} does not have", m.name, target.name())));
    }
    // [`library`] says it of a library.
    let linux = !macos && target != Target::X86_64Windows;
    if linux && (uses.threads() || uses.sync) && library::functions(program).is_none() {
        // They are made without the C library, which has to know every thread that calls it.
        return Err(BackendError::unsupported(format!("on {} a program that calls C cannot use threads or locks", target.name())));
    }
    Ok(())
}

/// What a library cannot be or have, once a `par let` runs its calls one after the other.
pub(crate) fn library(program: &Program, uses: &Uses, target: Target, options: &Options) -> Result<(), BackendError> {
    let functions = library::functions(program);
    let Some(l) = &options.library else {
        return if functions.is_none() { Ok(()) } else { Err(BackendError::new("a library that is to be an executable")) };
    };
    if functions != Some(l.symbols.len()) {
        return Err(BackendError::new("a library with another number of functions than names"));
    }
    if target == Target::X86_64Macos {
        return Err(BackendError::unsupported("on macOS a library can only be made for Apple processors"));
    }
    if target == Target::X86_64FreeBsd {
        return Err(BackendError::unsupported("a library cannot be made for FreeBSD yet"));
    }
    if uses.threads() || uses.sync {
        return Err(BackendError::unsupported("a library for C cannot use threads, channels or locks"));
    }
    Ok(())
}

/// The pointers of an executable that calls C, with the library of the runtime's own functions in front.
pub(crate) fn imports(target: Target) -> Imports {
    let runtime = match target {
        Target::X86_64Windows => UCRT,
        _ if target.macos() => "/usr/lib/libSystem.B.dylib",
        _ => "libc.so.6",
    };
    Imports { libraries: vec![runtime.into()], functions: Vec::new() }
}
