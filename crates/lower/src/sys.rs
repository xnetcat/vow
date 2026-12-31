//! The builtins of the library modules `io`, `fs`, `time`, `random`, `net` and `text`:
//! operations of the outside world (`vow_ir::SYS_TABLE`) and bulk copies of bytes.
//!
//! [`BUILTINS`] says how each is implemented. The declarations in `std/*.vow` are trusted:
//! what makes each safe is written next to it there, and comes down to this. Every address
//! an operation gets is that of the contents of a `Bytes` or `Str` the caller owns or
//! borrows, plus an offset, and the signature demands proofs that the range fits. A handle
//! is linear and opaque, so an operation gets only numbers of files the program opened and
//! has not closed.
//!
//! An operation yields a value or minus an error number. The builtin yields a data type
//! declared in the library, with the constructors `ok` and `error(.., code)`: the type the
//! declaration's result has here. Lowering checks that it has the shape this file expects.
//! A count the host gives is checked against the number asked for before the `ok` that says
//! it is not larger is made, so that promise rests on no host.

use crate::rt::{add, call, if_, int, le, len_of, load, lt, prim, store, sub, Fb, FnTable, STR_BYTES};
use crate::{ArgPos, Cx, LResult, Lowerer, Rt};
use vow_core::{Diag, ExternDecl, Mult, Span, TermRef};
use vow_ir::{Expr, FuncId, PrimOp, SysOp, Ty, FIRST_HANDLE, GET_LOCK, LINK_ITSELF, NONBLOCK, SET_LOCK};

/// `EIO`, for a host whose answer makes no sense.
const BAD_ANSWER: i64 = 5;
/// Where a socket operation finds the space for an address in the buffer it is given, how
/// large it is, and where the length lies.
const ADDRESS_BYTES: i64 = 28;
const ADDRESS_LENGTH: i64 = 32;

/// One operand of an operation, from the builtin's runtime arguments.
#[derive(Clone, Copy)]
pub(crate) enum A {
    /// This number.
    K(i64),
    /// The argument, a number or a handle.
    V(usize),
    /// The address of the contents of the `Str` or `Bytes`, and this many bytes more.
    Data(usize, i64),
    /// The address of the contents of the first argument at the offset the second gives.
    At(usize, usize),
}

/// What becomes of the operation's result `r`.
#[derive(Clone, Copy)]
enum Give {
    /// `ok`
    Done,
    /// `ok(r)`
    Value,
    /// `ok(r)`, for the number of a new open file, made at least 3.
    Handle,
    /// `ok(r)` with `r <=` the argument.
    Count(usize),
    /// `ok(buffer)`, else `error(buffer, code)`.
    Filled(usize),
    /// `ok(buffer, r)` with `r <=` the argument, else `error(buffer, code)`.
    Read(usize, usize),
    /// `ok(buffer, r)`, else `error(buffer, code)`.
    With(usize),
    /// `ok(r)`, else `error(code)`. The operation leaves the string in a state that is not for the program, so it is freed.
    Frees(usize),
}

/// Whether an operation may keep its thread. Every row says it, so a new one cannot forget it.
#[derive(Clone, Copy, PartialEq)]
enum Keeps {
    /// It gives an answer at once, or as soon as the disk does.
    No,
    /// Until something outside of the program happens, which may be never: `vow check --waits` lists it where the thread may have a lock.
    Outside,
    /// It may, but is not listed, and why.
    Unlisted(#[allow(dead_code)] &'static str),
}

/// A pipe or a connection can be full. That is what every `print_line` does.
const WRITES: Keeps = Unlisted("writing");

enum How {
    Op(SysOp, &'static [A], Give),
    /// The operation gets space for an address in its buffer (the argument), whose length
    /// is stored first.
    Address(usize, SysOp, &'static [A], Give),
    /// An operation that opens two files, whose numbers it writes into the first 8 bytes of the argument, 32 bits each:
    /// `ok(buffer, first, second)`, else `error(buffer, code)`.
    Pair(SysOp, &'static [A]),
    /// Ends the program with this status.
    End,
    /// Appends to a `Str` what one read yields.
    ReadText,
    /// Appends `args[3]` bytes of the block `args[1]` from `args[2]` to the string `args[0]`.
    Append,
    /// The string with only its first bytes, as many as the second argument says.
    Cut,
    /// The empty string with room for as many bytes as the argument says.
    WithCapacity,
    /// Appends the eight bytes of the number `args[1]` to the string `args[0]`, lowest first.
    PushWord,
    /// The number whose eight bytes, lowest first, are in the string `args[0]` from `args[1]` on.
    Word,
    /// How many bytes of `args[0]` from `args[1]` on are those of `args[2]` from `args[3]` on,
    /// up to the first that differs, `args[4]` at most.
    Common,
    /// This word of the secret of the process.
    Secret(u8),
    /// What is left of the string `args[0]` after its words of eight bytes, as `Word` with zeros
    /// for the bytes that are not there, and the low byte of its length in the highest.
    Tail,
    /// Stores the number `args[2]` in the eight bytes of the buffer `args[0]` from `args[1]` on,
    /// lowest first, and gives the buffer back.
    SetWord,
    /// The number of the handle `args[0]`.
    Number,
    /// Opens the addresses of the machine whose name is in the first `args[1]` bytes of `args[0]`, or is the error [`NOT_THERE`] where the
    /// system does not have them.
    Resolve,
}

/// `ENOSYS`: there is no such operation.
const NOT_THERE: i64 = 38;

pub(crate) struct Builtin {
    name: &'static str,
    /// The parameters of the declaration, and those that exist at run time.
    params: usize,
    runtime: usize,
    keeps: Keeps,
    how: How,
}

use Give::*;
use How::*;
use Keeps::*;
use A::*;

const fn op(name: &'static str, params: usize, runtime: usize, keeps: Keeps, op: SysOp, args: &'static [A], give: Give) -> Builtin {
    Builtin { name, params, runtime, keeps, how: Op(op, args, give) }
}

const fn secret(name: &'static str, word: u8) -> Builtin {
    Builtin { name, params: 0, runtime: 0, keeps: No, how: How::Secret(word) }
}

/// Close-on-exec, for sockets.
const CLOEXEC: A = K(0o2_000_000);

const BUILTINS: &[Builtin] = &[
    op("io.standard", 3, 1, No, SysOp::Dup, &[V(0), K(1030), K(FIRST_HANDLE)], Handle),
    op("io.read_once", 8, 4, Outside, SysOp::Read, &[V(0), At(1, 2), V(3)], Read(1, 3)),
    op("io.write_once", 8, 4, WRITES, SysOp::Write, &[V(0), At(1, 2), V(3)], Count(3)),
    op("io.write_text_once", 7, 4, WRITES, SysOp::Write, &[V(0), At(1, 2), V(3)], Count(3)),
    Builtin { name: "io.read_text_once", params: 5, runtime: 3, keeps: Outside, how: ReadText },
    op("io.close", 1, 1, No, SysOp::Close, &[V(0)], Done),
    op("io.flush", 0, 0, WRITES, SysOp::Write, &[K(1), K(0), K(0)], Done),
    // The one who opens a FIFO waits for the other side.
    op("fs.open_once", 7, 3, Outside, SysOp::Open, &[Data(0, 0), V(1), V(2)], Handle),
    op("fs.stat_once", 6, 2, No, SysOp::Stat, &[Data(0, 0), Data(1, 0)], Filled(1)),
    op("fs.lstat_once", 6, 2, No, SysOp::Lstat, &[Data(0, 0), Data(1, 0)], Filled(1)),
    op("fs.fstat_once", 2, 2, No, SysOp::Fstat, &[V(0), Data(1, 0)], Filled(1)),
    op("fs.seek_once", 3, 3, No, SysOp::Lseek, &[V(0), V(1), V(2)], Value),
    op("fs.sync_once", 1, 1, No, SysOp::Fsync, &[V(0)], Done),
    op("fs.resize_once", 3, 2, No, SysOp::Truncate, &[V(0), V(1)], Done),
    op("fs.lock_once", 2, 2, No, SysOp::Lock, &[V(0), K(SET_LOCK), Data(1, 0)], Done),
    op("fs.find_lock_once", 2, 2, No, SysOp::FindLock, &[V(0), K(GET_LOCK), Data(1, 0)], Filled(1)),
    op("fs.set_mode_once", 2, 2, No, SysOp::Fchmod, &[V(0), V(1)], Done),
    op("fs.set_owner_once", 3, 3, No, SysOp::Fchown, &[V(0), V(1), V(2)], Done),
    op("fs.attribute_once", 11, 4, No, SysOp::Getxattr, &[V(0), Data(1, 0), Data(2, 0), V(3)], Read(2, 3)),
    op("fs.set_attribute_once", 10, 4, No, SysOp::Setxattr, &[V(0), Data(1, 0), Data(2, 0), V(3), K(0)], Done),
    op("fs.attributes_once", 6, 3, No, SysOp::Listxattr, &[V(0), Data(1, 0), V(2)], Read(1, 2)),
    op("fs.remove_attribute_once", 6, 2, No, SysOp::Removexattr, &[V(0), Data(1, 0)], Done),
    op("fs.copy_access_once", 2, 2, No, SysOp::CopyAccess, &[V(0), V(1)], Done),
    // Who opens a FIFO waits, as with `fs.open_once`.
    op("fs.open_at_once", 8, 4, Outside, SysOp::OpenAt, &[V(0), Data(1, 0), V(2), V(3)], Handle),
    op("fs.stat_at_once", 7, 3, No, SysOp::StatAt, &[V(0), Data(1, 0), Data(2, 0), K(LINK_ITSELF)], Filled(2)),
    op("fs.mkdir_at_once", 7, 3, No, SysOp::MkdirAt, &[V(0), Data(1, 0), V(2)], Done),
    op("fs.unlink_at_once", 8, 3, No, SysOp::UnlinkAt, &[V(0), Data(1, 0), V(2)], Done),
    op("fs.rename_at_once", 14, 5, No, SysOp::RenameAt, &[V(0), Data(1, 0), V(2), Data(3, 0), V(4)], Done),
    op("fs.read_link_at_once", 11, 4, No, SysOp::ReadlinkAt, &[V(0), Data(1, 0), Data(2, 0), V(3)], Read(2, 3)),
    op("fs.rename_once", 10, 2, No, SysOp::Rename, &[Data(0, 0), Data(1, 0)], Done),
    op("fs.mkdir_once", 6, 2, No, SysOp::Mkdir, &[Data(0, 0), V(1)], Done),
    op("fs.rmdir_once", 5, 1, No, SysOp::Rmdir, &[Data(0, 0)], Done),
    op("fs.unlink_once", 5, 1, No, SysOp::Unlink, &[Data(0, 0)], Done),
    op("fs.entries_once", 6, 3, No, SysOp::Getdents, &[V(0), Data(1, 0), V(2)], Read(1, 2)),
    op("fs.current_once", 5, 2, No, SysOp::Getcwd, &[Data(0, 0), V(1)], Read(0, 1)),
    op("fs.read_link_once", 10, 3, No, SysOp::Readlink, &[Data(0, 0), Data(1, 0), V(2)], Read(1, 2)),
    op("time.clock_once", 2, 2, No, SysOp::ClockGettime, &[V(0), Data(1, 0)], Filled(1)),
    op("time.wait_once", 1, 1, Unlisted("it ends at a time that it is given"), SysOp::Sleep, &[K(1), K(1), Data(0, 0), K(0)], Done),
    op("random.fill_once", 7, 3, Unlisted("only while the system starts"), SysOp::Getrandom, &[At(0, 1), V(2), K(0)], Read(0, 2)),
    op("net.socket_once", 2, 2, No, SysOp::Socket, &[V(0), V(1), K(0)], Handle),
    // A host answers later, to who reads.
    Builtin { name: "net.resolve_once", params: 4, runtime: 2, keeps: No, how: Resolve },
    op("net.bind_once", 6, 3, No, SysOp::Bind, &[V(0), Data(1, 0), V(2)], Done),
    op("net.connect_once", 6, 3, Outside, SysOp::Connect, &[V(0), Data(1, 0), V(2)], Done),
    op("net.listen_once", 2, 2, No, SysOp::Listen, &[V(0), V(1)], Done),
    op("net.accept_once", 1, 1, Outside, SysOp::Accept, &[V(0), K(0), K(0), CLOEXEC], Handle),
    op("net.shutdown_once", 2, 2, No, SysOp::Shutdown, &[V(0), V(1)], Done),
    op("net.option_once", 5, 4, No, SysOp::Setsockopt, &[V(0), V(1), V(2), Data(3, 0), K(16)], Done),
    Builtin {
        name: "net.near_once",
        params: 2,
        runtime: 2,
        keeps: No,
        how: Address(1, SysOp::Getsockname, &[V(0), Data(1, 0), Data(1, ADDRESS_LENGTH)], Filled(1)),
    },
    Builtin {
        name: "net.far_once",
        params: 2,
        runtime: 2,
        keeps: No,
        how: Address(1, SysOp::Getpeername, &[V(0), Data(1, 0), Data(1, ADDRESS_LENGTH)], Filled(1)),
    },
    op("net.send_to_once", 12, 6, WRITES, SysOp::Sendto, &[V(0), At(3, 4), V(5), K(0), Data(1, 0), V(2)], Count(5)),
    Builtin {
        name: "net.receive_from_once",
        params: 6,
        runtime: 3,
        keeps: Outside,
        how: Address(1, SysOp::Recvfrom, &[V(0), Data(1, 40), V(2), K(0), Data(1, 0), Data(1, ADDRESS_LENGTH)], Read(1, 2)),
    },
    Builtin { name: "text.append", params: 7, runtime: 4, keeps: No, how: Append },
    Builtin { name: "text.append_bytes", params: 8, runtime: 4, keeps: No, how: Append },
    Builtin { name: "text.cut", params: 4, runtime: 2, keeps: No, how: Cut },
    Builtin { name: "text.with_capacity", params: 1, runtime: 1, keeps: No, how: WithCapacity },
    Builtin { name: "text.push_word", params: 2, runtime: 2, keeps: No, how: PushWord },
    Builtin { name: "text.word", params: 4, runtime: 2, keeps: No, how: Word },
    Builtin { name: "text.common", params: 10, runtime: 5, keeps: No, how: Common },
    op("net.share_once", 1, 1, No, SysOp::Dup, &[V(0), K(1030), K(FIRST_HANDLE)], Handle),
    secret("table.secret0", 0),
    secret("table.secret1", 1),
    secret("table.secret2", 2),
    secret("table.secret3", 3),
    secret("table.secret4", 4),
    Builtin { name: "table.word", params: 4, runtime: 2, keeps: No, how: Word },
    Builtin { name: "table.tail", params: 1, runtime: 1, keeps: No, how: Tail },
    Builtin { name: "word.load", params: 5, runtime: 2, keeps: No, how: Word },
    Builtin { name: "word.store", params: 6, runtime: 3, keeps: No, how: SetWord },
    Builtin { name: "net.number", params: 1, runtime: 1, keeps: No, how: Number },
    // How long to wait is in the first sixteen bytes, and the entries are behind it.
    op("net.watch_once", 5, 2, Outside, SysOp::Watch, &[Data(0, 16), V(1), Data(0, 0), K(0), K(0)], Filled(0)),
    op("hard.processor_once", 0, 0, No, SysOp::Processor, &[], Value),
    op("hard.cipher_once", 10, 6, No, SysOp::Cipher, &[Data(0, 0), V(1), Data(2, 0), At(3, 4), V(5)], Filled(3)),
    op("hard.multiply_once", 9, 5, No, SysOp::Multiply, &[Data(0, 0), Data(1, 0), At(2, 3), V(4)], Filled(0)),
    op("task.mask_once", 2, 2, No, SysOp::Sigmask, &[V(0), Data(1, 0), K(0), K(8)], Done),
    op("task.signal_once", 1, 1, Outside, SysOp::Sigwait, &[Data(0, 0), K(0), K(0), K(8)], Value),
    op("net.blocking_once", 2, 2, No, SysOp::Nonblock, &[V(0), K(NONBLOCK), Data(1, 0)], Done),
    Builtin { name: "process.pipe_once", params: 1, runtime: 1, keeps: No, how: Pair(SysOp::Pipe, &[Data(0, 0), CLOEXEC]) },
    Builtin { name: "pty.open_once", params: 1, runtime: 1, keeps: No, how: Pair(SysOp::Pty, &[Data(0, 0)]) },
    op("process.share", 1, 1, No, SysOp::Dup, &[V(0), K(1030), K(FIRST_HANDLE)], Handle),
    op("process.start_once", 8, 6, No, SysOp::Spawn, &[Data(0, 0), V(1), V(2), V(3), V(4), V(5)], Frees(0)),
    op("process.wait_once", 3, 3, Unlisted("other processes"), SysOp::Wait, &[V(0), Data(1, 0), V(2), K(0)], With(1)),
    op("process.signal_once", 2, 2, No, SysOp::Kill, &[V(0), V(1)], Done),
    op("process.id_once", 0, 0, No, SysOp::Getpid, &[], Value),
    Builtin { name: "process.end", params: 1, runtime: 1, keeps: No, how: End },
    op("term.screen_once", 3, 3, No, SysOp::Screen, &[V(0), Data(1, 0), V(2)], Filled(1)),
    op("term.hold_once", 7, 5, No, SysOp::Hold, &[V(0), V(1), Data(2, 0), V(3), V(4)], Done),
    op("term.release_once", 0, 0, No, SysOp::Release, &[], Done),
    // The two pipes that `vow test` gives to a test with parameters.
    op("gen.requests_once", 0, 0, No, SysOp::Dup, &[K(3), K(1030), K(FIRST_HANDLE)], Handle),
    op("gen.replies_once", 0, 0, No, SysOp::Dup, &[K(4), K(1030), K(FIRST_HANDLE)], Handle),
];

pub(crate) fn find(name: &str) -> Option<&'static Builtin> {
    BUILTINS.iter().find(|b| b.name == name)
}

fn internal(span: Span, name: &str, what: &str) -> Diag {
    crate::internal(span, format!("the builtin `{name}` {what}"))
}

/// The `ok` and `error` of the result type of a builtin.
struct Outcome {
    ty: vow_ir::TypeId,
}

impl Outcome {
    fn ok(&self, args: Vec<Expr>) -> Expr {
        Expr::Ctor { ty: self.ty, ctor: 0, args }
    }

    fn error(&self, args: Vec<Expr>) -> Expr {
        Expr::Ctor { ty: self.ty, ctor: 1, args }
    }
}

impl Cx {
    /// `let x: i64 = val; body(x)`
    pub(crate) fn bind(&mut self, val: Expr, body: impl FnOnce(&mut Cx, Expr) -> Expr) -> Expr {
        let local = self.fresh(Ty::I64);
        let body = body(self, Expr::Local(local));
        Expr::Let { local, val: Box::new(val), body: Box::new(body) }
    }
}

fn data(block: &Expr, offset: Expr) -> Expr {
    add(add(block.clone(), int(STR_BYTES)), offset)
}

pub(crate) fn operand(a: A, v: &[Expr]) -> Expr {
    match a {
        K(n) => int(n),
        V(i) => v[i].clone(),
        Data(i, more) => add(v[i].clone(), int(STR_BYTES + more)),
        At(i, j) => data(&v[i], v[j].clone()),
    }
}

/// See [`How::Tail`], for the string `s` of `len` bytes.
///
/// It loads the word with the last byte, which lies in the block of `s` as the space for the bytes
/// is a multiple of 8. For the empty string that is the word before the bytes, its capacity.
/// The bytes that are left are the lowest `len % 8` of that word, so a shift by `64 - 8 (len % 8)` to
/// the left takes all others out of it, and all eight if none is left, and one to the right puts them
/// back. The first is made in two steps, as a shift by 64 is one by 0.
fn tail(s: &Expr, len: &Expr) -> Expr {
    let shl = |a, b| prim(PrimOp::Shl, vec![a, b]);
    let last = load(data(s, prim(PrimOp::And, vec![sub(len.clone(), int(1)), int(-8)])));
    // Counts are taken modulo 64.
    let bits = shl(len.clone(), int(3));
    let left = shl(shl(last, sub(int(63), bits.clone())), int(1));
    let some = prim(PrimOp::ShrU, vec![left, sub(int(0), bits)]);
    prim(PrimOp::Or, vec![some, shl(len.clone(), int(56))])
}

impl Lowerer<'_> {
    pub(crate) fn lower_sys(
        &mut self,
        cx: &mut Cx,
        e: &ExternDecl,
        b: &'static Builtin,
        args: &[&TermRef],
        want: Rt,
        span: Span,
    ) -> LResult<Expr> {
        let runtime = e.params.iter().filter(|p| p.mult != Mult::Ghost).count();
        if args.len() != b.params || runtime != b.runtime {
            return Err(internal(span, b.name, "has no implementation for this signature"));
        }
        if let (true, Some(f)) = (b.keeps == Outside, self.lowering) {
            self.outside.push((f, cx.span_or(span), b.name.to_string()));
        }
        let args: Vec<(&TermRef, ArgPos)> = args
            .iter()
            .zip(&e.params)
            .map(|(a, p)| {
                (
                    *a,
                    match p.mult {
                        Mult::Ghost => ArgPos::Ghost,
                        Mult::Ref => ArgPos::Borrowed(Some(Ty::I64)),
                        Mult::Many | Mult::Linear => ArgPos::Passed(Some(Ty::I64)),
                    },
                )
            })
            .collect();
        self.with_args(cx, &args, true, |l, cx, v| {
            let give = match b.how {
                Append => {
                    let f = l.fns.str_append();
                    return Ok(call(f, vec![v[0].clone(), data(&v[1], v[2].clone()), v[3].clone()]));
                }
                Cut => return Ok(cx.seq(store(v[0].clone(), v[1].clone()), v[0].clone())),
                WithCapacity => {
                    let some = if_(lt(v[0].clone(), int(0)), int(0), v[0].clone(), Ty::I64);
                    return Ok(call(l.fns.str_with_cap(), vec![some]));
                }
                PushWord => {
                    return Ok(cx.bind(len_of(v[0].clone()), |cx, len| {
                        let need = add(len.clone(), int(8));
                        cx.bind(l.fns.str_reserve(v[0].clone(), need.clone()), |cx, s| {
                            let longer = cx.seq(store(s.clone(), need), s.clone());
                            cx.seq(store(data(&s, len), v[1].clone()), longer)
                        })
                    }));
                }
                Word => return Ok(load(data(&v[0], v[1].clone()))),
                SetWord => return Ok(cx.seq(store(data(&v[0], v[1].clone()), v[2].clone()), v[0].clone())),
                // Above the lowest eight bits `Abort` takes the address of a message.
                End => return Ok(prim(PrimOp::Abort, vec![prim(PrimOp::And, vec![v[0].clone(), int(255)])])),
                Pair(op, args) => {
                    let e = l.pair(cx, b.name, op, args.iter().map(|a| operand(*a, &v)).collect(), &v[0], want, span)?;
                    return Ok(e);
                }
                Number => return Ok(v[0].clone()),
                How::Secret(k) => return Ok(prim(PrimOp::Secret(k), vec![])),
                Tail => return Ok(cx.bind(len_of(v[0].clone()), |_, len| tail(&v[0], &len))),
                Common => {
                    let f = l.fns.common();
                    return Ok(call(f, vec![data(&v[0], v[1].clone()), data(&v[2], v[3].clone()), int(0), v[4].clone()]));
                }
                ReadText => Read(1, 2),
                Resolve => Handle,
                Op(_, _, give) | Address(_, _, _, give) => give,
            };
            let out = l.outcome(b.name, give, want, span)?;
            Ok(match &b.how {
                Op(op, args, give) => {
                    l.concurrency.socket |= *op == SysOp::Socket;
                    l.concurrency.opens |= *op == SysOp::Open;
                    let args: Vec<Expr> = args.iter().map(|a| operand(*a, &v)).collect();
                    let rest = l.rest_before(*op, &args);
                    let after = match give {
                        Handle => After::Handle(l.fns.handle()),
                        Frees(b) => After::Free(call(l.fns.str_drop(), vec![v[*b].clone()])),
                        _ => After::Nothing,
                    };
                    let failed = l.failed(*op, &args);
                    let e = perform(cx, *op, args, *give, after, &out, &v, failed);
                    let e = match rest {
                        Some(rest) => cx.bind(rest, |_, _| e),
                        None => e,
                    };
                    l.announced(cx, b.name, span, &v, e)
                }
                Address(at, op, args, give) => {
                    let room = store(add(v[*at].clone(), int(STR_BYTES + ADDRESS_LENGTH)), int(ADDRESS_BYTES));
                    let args: Vec<Expr> = args.iter().map(|a| operand(*a, &v)).collect();
                    let failed = l.failed(*op, &args);
                    let rest = perform(cx, *op, args, *give, After::Nothing, &out, &v, failed);
                    cx.seq(room, rest)
                }
                ReadText => cx.bind(load(v[1].clone()), |cx, len| {
                    let failed = l.fns.failed();
                    // The rest comes first: a reservation can put the small blocks together and give back a part, and the others are then too few for a rest.
                    // There will be no room if none is asked for and none is there.
                    let now = sub(load(add(v[1].clone(), int(8))), len.clone());
                    let some = prim(PrimOp::Or, vec![v[2].clone(), now]);
                    cx.bind(l.fns.rest_for(v[0].clone(), some), |cx, _| {
                        let need = add(len.clone(), v[2].clone());
                        cx.bind(l.fns.str_reserve(v[1].clone(), need), |cx, s| {
                            cx.bind(sub(load(add(s.clone(), int(8))), len.clone()), |cx, room| {
                                let to = data(&s, len.clone());
                                let read = prim(PrimOp::Sys(SysOp::Read), vec![v[0].clone(), to, room.clone()]);
                                cx.bind(read, |cx, r| {
                                    let error = out.error(vec![s.clone(), call(failed, vec![v[0].clone(), r.clone(), Expr::Bool(false)])]);
                                    let bad = out.error(vec![s.clone(), int(BAD_ANSWER)]);
                                    let longer = store(s.clone(), add(len, r.clone()));
                                    let ok = cx.seq(longer, out.ok(vec![s, r.clone()]));
                                    let ty = Ty::Data(out.ty);
                                    if_(lt(r.clone(), int(0)), error, if_(lt(room, r), bad, ok, ty), ty)
                                })
                            })
                        })
                    })
                }),
                Resolve => {
                    let result = match l.fns.host_of_two {
                        true => call(l.fns.resolver(), vec![data(&v[0], int(0)), v[1].clone()]),
                        false => int(-NOT_THERE),
                    };
                    let handle = l.fns.handle();
                    given(cx, call(handle, vec![result]), Handle, None, &out, &v, None)
                }
                Append | Cut | WithCapacity | PushWord | Word | Common | How::Secret(_) | Tail | SetWord | Number | End | Pair(..) => {
                    return Err(internal(span, b.name, "has no result type"))
                }
            })
        })
    }

    /// For the operations that a socket has a time limit for.
    fn failed(&mut self, op: SysOp, args: &[Expr]) -> Option<Failed> {
        let writing = match op {
            SysOp::Read | SysOp::Accept | SysOp::Recvfrom => false,
            SysOp::Write | SysOp::Sendto | SysOp::Connect => true,
            _ => return None,
        };
        Some(Failed { f: self.fns.failed(), handle: args[0].clone(), writing })
    }

    /// What comes before an operation that may take long because nothing happens outside of the program (`rt/rest.rs`).
    fn rest_before(&mut self, op: SysOp, args: &[Expr]) -> Option<Expr> {
        match op {
            SysOp::Read => Some(self.fns.rest_for(args[0].clone(), args[2].clone())),
            SysOp::Sleep => Some(self.fns.rest_until(args[2].clone())),
            SysOp::Watch => Some(self.fns.rest_many(args[2].clone(), args[1].clone())),
            _ => None,
        }
    }

    /// The representation of the builtin's result, once it is known to be a data type
    /// `{ ok(..), error(.., code) }` with the fields that `give` fills.
    fn outcome(&self, name: &str, give: Give, want: Rt, span: Span) -> LResult<Outcome> {
        let (ok, error) = match give {
            Done => (0, 1),
            Value | Handle | Count(_) | Frees(_) => (1, 1),
            Filled(_) => (1, 2),
            Read(..) | With(_) => (2, 2),
        };
        self.outcome_of(name, ok, error, want, span)
    }

    /// The same for so many fields of `ok` and of `error`.
    fn outcome_of(&self, name: &str, ok: usize, error: usize, want: Rt, span: Span) -> LResult<Outcome> {
        let shape = |t: &vow_ir::TypeDef| {
            let is = |c: usize, name: &str, n: usize| t.ctors[c].name == name && t.ctors[c].fields == vec![Ty::I64; n];
            t.ctors.len() == 2 && is(0, "ok", ok) && is(1, "error", error)
        };
        match want {
            Some(Ty::Data(ty)) if shape(&self.types[ty.0 as usize]) => {
                self.check_built(ty, 0, span)?;
                self.check_built(ty, 1, span)?;
                Ok(Outcome { ty })
            }
            _ => Err(internal(span, name, "has no implementation for this result type")),
        }
    }
}

impl Lowerer<'_> {
    /// See [`How::Pair`]. Both numbers become at least 3.
    #[allow(clippy::too_many_arguments)]
    fn pair(&mut self, cx: &mut Cx, name: &str, op: SysOp, args: Vec<Expr>, buffer: &Expr, want: Rt, span: Span) -> LResult<Expr> {
        let out = self.outcome_of(name, 3, 2, want, span)?;
        let handle = self.fns.handle();
        let ty = Ty::Data(out.ty);
        let close = |h: Expr| prim(PrimOp::Sys(SysOp::Close), vec![h]);
        let error = |r: Expr| out.error(vec![buffer.clone(), sub(int(0), r)]);
        // Who waits for a token there has a pipe in which nothing ever comes. One for a program would need another program at its end.
        let made = match self.fns.host_of_two && op == SysOp::Pipe {
            true => int(-NOT_THERE),
            false => prim(PrimOp::Sys(op), args),
        };
        Ok(cx.bind(made, |cx, r| {
            let both = cx.bind(load(data(buffer, int(0))), |cx, both| {
                let low = prim(PrimOp::And, vec![both.clone(), int(0xFFFF_FFFF)]);
                cx.bind(call(handle, vec![low]), |cx, first| {
                    cx.bind(call(handle, vec![prim(PrimOp::ShrU, vec![both, int(32)])]), |cx, second| {
                        // A second number can be missing.
                        let no_first = cx.bind(close(second.clone()), |_, _| error(first.clone()));
                        let no_second = cx.bind(close(first.clone()), |_, _| error(second.clone()));
                        let fine = out.ok(vec![buffer.clone(), first.clone(), second.clone()]);
                        if_(lt(first, int(0)), no_first, if_(lt(second, int(0)), no_second, fine, ty), ty)
                    })
                })
            });
            if_(lt(r.clone(), int(0)), error(r), both, ty)
        }))
    }
}

/// Who says what the error of an operation is that may have a time limit.
struct Failed {
    f: FuncId,
    handle: Expr,
    writing: bool,
}

/// What is done right after an operation.
enum After {
    Nothing,
    /// This function makes a number of at least 3 of its result.
    Handle(FuncId),
    Free(Expr),
}

/// Performs `op` and gives its result the form the library sees. `failed`: from [`Lowerer::failed`].
#[allow(clippy::too_many_arguments)]
fn perform(cx: &mut Cx, op: SysOp, args: Vec<Expr>, give: Give, after: After, out: &Outcome, v: &[Expr], failed: Option<Failed>) -> Expr {
    let result = prim(PrimOp::Sys(op), args);
    let (result, free) = match after {
        After::Handle(f) => (call(f, vec![result]), None),
        After::Free(e) => (result, Some(e)),
        After::Nothing => (result, None),
    };
    given(cx, result, give, free, out, v, failed)
}

/// Gives the result of an operation the form the library sees. `free`: what is done with it before that. `failed`: from [`Lowerer::failed`].
fn given(cx: &mut Cx, result: Expr, give: Give, free: Option<Expr>, out: &Outcome, v: &[Expr], failed: Option<Failed>) -> Expr {
    cx.bind(result, |cx, r| {
        let ty = Ty::Data(out.ty);
        let code = match failed {
            Some(Failed { f, handle, writing }) => call(f, vec![handle, r.clone(), Expr::Bool(writing)]),
            None => sub(int(0), r.clone()),
        };
        let buffer = match give {
            Filled(b) | Read(b, _) | With(b) => Some(v[b].clone()),
            _ => None,
        };
        let with = |value: Option<Expr>| buffer.clone().into_iter().chain(value).collect::<Vec<Expr>>();
        let ok = match give {
            Done | Filled(_) => out.ok(with(None)),
            Value | Handle | Frees(_) => out.ok(vec![r.clone()]),
            With(_) => out.ok(with(Some(r.clone()))),
            Count(most) | Read(_, most) => {
                let bad = out.error(with(Some(int(BAD_ANSWER))));
                if_(le(r.clone(), v[most].clone()), out.ok(with(Some(r.clone()))), bad, ty)
            }
        };
        let given = if_(lt(r, int(0)), out.error(with(Some(code))), ok, ty);
        match free {
            Some(e) => cx.seq(e, given),
            None => given,
        }
    })
}

impl FnTable {
    /// `rt.handle(r) -> I64`: the result of an operation that opens something, which is not
    /// one of the numbers 0 to 2: a program started without a standard output must not find
    /// its next file there, where everything it prints would go.
    pub(crate) fn handle(&mut self) -> FuncId {
        self.memo("rt.handle", |_, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let r = fb.p(0);
            let sys = |op, args| prim(PrimOp::Sys(op), args);
            let again = sys(SysOp::Dup, vec![r.clone(), int(1030), int(FIRST_HANDLE)]);
            let again = fb.let_(Ty::I64, again, |fb, other| fb.let_(Ty::I64, sys(SysOp::Close, vec![r.clone()]), |_, _| other));
            let low = if_(lt(r.clone(), int(0)), r.clone(), again, Ty::I64);
            let body = if_(le(int(FIRST_HANDLE), r.clone()), r, low, Ty::I64);
            fb.finish("rt.handle", Ty::I64, body)
        })
    }

    /// `rt.str_append(s, from, len) -> Str`: `s` with the `len` bytes at the address `from`
    /// appended. No byte beyond them is read.
    fn str_append(&mut self) -> FuncId {
        self.memo("rt.str_append", |t, _| {
            let (words, bytes) = (t.copy(), t.copy_bytes());
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (s, from, n) = (fb.p(0), fb.p(1), fb.p(2));
            let body = fb.let_(Ty::I64, load(s.clone()), |fb, len| {
                fb.let_(Ty::I64, add(len.clone(), n.clone()), |fb, need| {
                    fb.let_(Ty::I64, t.str_reserve(s, need.clone()), |fb, s| {
                        fb.let_(Ty::I64, data(&s, len), |fb, to| {
                            let whole = prim(PrimOp::And, vec![n.clone(), int(-8)]);
                            fb.let_(Ty::I64, whole, |fb, whole| {
                                let end = |a: &Expr, n: &Expr| add(a.clone(), n.clone());
                                let first = call(words, vec![to.clone(), from.clone(), end(&from, &whole)]);
                                let last = call(bytes, vec![end(&to, &whole), end(&from, &whole), end(&from, &n)]);
                                fb.seqs(vec![first, last, store(s.clone(), need)], s)
                            })
                        })
                    })
                })
            });
            fb.finish("rt.str_append", Ty::I64, body)
        })
    }

    /// `rt.common(a, b, k, n) -> I64`: the first `i` from `k` to `n` at which the bytes at `a + i`
    /// and `b + i` differ, or `n`. No byte at or beyond `n` is read. `k <= n`.
    fn common(&mut self) -> FuncId {
        let bytes = self.memo("rt.common_bytes", |_, me| {
            let fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64, Ty::I64]);
            let (a, b, k, n) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3));
            let same = prim(PrimOp::Eq, vec![crate::rt::load8(add(a.clone(), k.clone())), crate::rt::load8(add(b.clone(), k.clone()))]);
            let next = call(me, vec![a, b, add(k.clone(), int(1)), n.clone()]);
            let body = if_(lt(k.clone(), n), if_(same, next, k.clone(), Ty::I64), k, Ty::I64);
            fb.finish("rt.common_bytes", Ty::I64, body)
        });
        self.memo("rt.common", |_, me| {
            let fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64, Ty::I64]);
            let (a, b, k, n) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3));
            let args = |k: Expr| vec![a.clone(), b.clone(), k, n.clone()];
            let same = prim(PrimOp::Eq, vec![load(add(a.clone(), k.clone())), load(add(b.clone(), k.clone()))]);
            let some = if_(same, call(me, args(add(k.clone(), int(8)))), call(bytes, args(k.clone())), Ty::I64);
            let body = if_(le(add(k.clone(), int(8)), n.clone()), some, call(bytes, args(k)), Ty::I64);
            fb.finish("rt.common", Ty::I64, body)
        })
    }

    /// `rt.copy_bytes(dst, src, end) -> Unit`: as `rt.copy`, byte by byte.
    pub(crate) fn copy_bytes(&mut self) -> FuncId {
        self.memo("rt.copy_bytes", |_, me| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (d, s, end) = (fb.p(0), fb.p(1), fb.p(2));
            let next = call(me, vec![add(d.clone(), int(1)), add(s.clone(), int(1)), end.clone()]);
            let step = fb.seq(crate::rt::store8(d, crate::rt::load8(s.clone())), next);
            fb.finish("rt.copy_bytes", Ty::Unit, if_(lt(s, end), step, Expr::Unit, Ty::Unit))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The operands of every row fit the operation's row in the table: numbers where it
    /// wants numbers, addresses where it wants addresses.
    #[test]
    fn operands_fit_the_operations() {
        use vow_ir::SysArg;
        for b in BUILTINS {
            let (Op(op, args, _) | Address(_, op, args, _)) = &b.how else { continue };
            let row = op.row();
            assert_eq!(args.len(), row.args.len(), "{}", b.name);
            for (a, want) in args.iter().zip(row.args) {
                let fits = match want {
                    SysArg::Int | SysArg::Short => matches!(a, K(_) | V(_)),
                    SysArg::Is(n) => matches!(a, K(k) if k == n),
                    _ => matches!(a, Data(..) | At(..)) || matches!((op, a), (SysOp::Write, K(0))),
                };
                assert!(fits, "{}", b.name);
                let used = match a {
                    K(_) => 0,
                    V(i) | Data(i, _) => i + 1,
                    At(i, j) => i.max(j) + 1,
                };
                assert!(used <= b.runtime && b.runtime <= b.params, "{}", b.name);
            }
        }
    }
}
