//! Functions of the library that run in another way on a processor that has instructions for what they do.
//!
//! `checksum.run` has a body in Vow like every other function. Both checkers read it, the interpreter runs it, and so does a processor without
//! these instructions. The others run [`Way`]. What the program gets is the same, so it cannot tell which one ran, and a proof about the body
//! is about both.
//!
//! That both give the same is trusted: a row of [`TABLE`] is as if a `builtin` promised to be equal to the body. The tests compare them
//! (`crates/cli/tests/quick.rs`, and `crates/backend/tests/crypt.rs` for the instructions alone). It has to hold for every argument
//! that the type of the function allows, not only for those that the library gives it.
//!
//! The function asks what the processor has each time it is called, which takes a few cycles. So it is one that has a loop in it or behind it, and
//! does not call itself.

use vow_core::Term;
use vow_ir::processor::{FOLD, SHA1, SHA256, SHA512, SHUFFLE};
use vow_ir::{Expr, PrimOp, SysOp};

use crate::rt::{if_, int, prim};
use crate::sys::{operand, A};
use crate::term::{app, mk, var};
use crate::{internal, ir, Cx, LResult, Lowerer, Sig};

/// What runs instead of the body.
pub(crate) enum Way {
    /// An operation, and what it gets of the arguments that exist at run time. The function gives what the operation gives,
    Gives(SysOp, &'static [A]),
    /// or its first argument, which the operation has changed.
    Changes(SysOp, &'static [A]),
    /// Another function of the library, of the same type, on the same arguments.
    Calls(&'static str),
}

pub(crate) struct Quick {
    /// The function, and how many arguments it has at run time.
    name: &'static str,
    runtime: usize,
    /// The bit of `vow_ir::processor` that says whether there are such instructions.
    needs: i64,
    way: Way,
}

use Way::*;
use A::*;

/// One with the parameters `(state, text, at, len)`, which gives the state after the whole blocks.
const fn hash(name: &'static str, needs: i64, op: SysOp) -> Quick {
    Quick { name, runtime: 4, needs, way: Changes(op, &[Data(0, 0), At(1, 2), V(3)]) }
}

const TABLE: &[Quick] = &[
    Quick { name: "checksum.run", runtime: 5, needs: FOLD, way: Gives(SysOp::Fold, &[V(1), At(2, 3), V(4), V(0)]) },
    hash("sha1.blocks", SHA1, SysOp::Digest1),
    hash("sha2.text256", SHA256, SysOp::Digest),
    hash("sha2.text512", SHA512, SysOp::Digest512),
    Quick { name: "encoding.base64_from", runtime: 6, needs: SHUFFLE, way: Calls("encoding.base64_shuffled") },
    Quick { name: "encoding.unbase64_from", runtime: 6, needs: SHUFFLE, way: Calls("encoding.unbase64_shuffled") },
];

/// How `name` runs on such a processor.
pub(crate) fn find(name: &str) -> Option<&'static Quick> {
    TABLE.iter().find(|q| q.name == name)
}

/// The function that `name` may call without mentioning it.
pub(crate) fn called(name: &str) -> Option<&'static str> {
    match find(name)?.way {
        Calls(other) => Some(other),
        _ => None,
    }
}

/// The functions of the table and what runs instead of them, as it is written in the program.
pub fn quick_functions() -> impl Iterator<Item = (&'static str, String)> {
    TABLE.iter().map(|q| match q.way {
        Gives(op, _) | Changes(op, _) => (q.name, format!("Sys({op:?})")),
        Calls(other) => (q.name, other.to_string()),
    })
}

impl Lowerer<'_> {
    /// The body of a function, or what is quicker where the processor has it.
    pub(crate) fn quicker(&mut self, cx: &mut Cx, q: &Quick, body: Expr, sig: &Sig) -> LResult<Expr> {
        let wrong = |what: &str| Err(internal(sig.span, format!("`{}` has no quicker way: {what}", q.name)));
        if sig.locals.len() != q.runtime {
            return wrong("it has other parameters");
        }
        let v: Vec<Expr> = (0..q.runtime as u32).map(|i| Expr::Local(vow_ir::LocalId(i))).collect();
        let call = |op: SysOp, args: &[A]| prim(PrimOp::Sys(op), args.iter().map(|a| operand(*a, &v)).collect());
        let quick = match q.way {
            Gives(op, args) => call(op, args),
            Changes(op, args) => cx.bind(call(op, args), |_, _| v[0].clone()),
            Calls(other) => {
                let ty = |name: &str| self.env.global_type(name).map(|t| crate::term::key(&t));
                if ty(other).is_none() || ty(other) != ty(q.name) {
                    return wrong(&format!("`{other}` has another type"));
                }
                let all = sig.entries.len();
                let args = (0..all).map(|i| var((all - 1 - i) as u32));
                let t = args.fold(mk(Term::Global { name: other.into(), span: sig.span }), app);
                self.lower_as(cx, &t, sig.ret, sig.lends)?
            }
        };
        let has = prim(PrimOp::And, vec![prim(PrimOp::Sys(SysOp::Processor), vec![]), int(q.needs)]);
        Ok(if_(prim(PrimOp::Eq, vec![has, int(0)]), body, quick, ir(sig.ret)))
    }
}
