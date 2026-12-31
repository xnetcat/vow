//! Programs for a host of WASI preview 1 (`vow build --target wasi`): what a program does with the outside world
//! becomes calls of functions made here, and those call the host (`vow_backend::abi`). For WASI 0.2 ([`two`]) the same functions
//! call others that are made there.
//!
//! The library knows the numbers and the layouts of Linux, so each function takes and gives those of `vow_ir::SYS_TABLE`:
//! minus the error number of Linux, its `stat` and its entries of directories.
//!
//! A handle of the program is
//!
//! - 0 to 2: the streams the program was started with, only until it has a handle of its own for them,
//! - 3 to 5: such a handle for the stream with this number less 3. WASI has no `dup`, so closing one does nothing,
//! - from [`FILES`] on: the file with this number less [`FILES`],
//! - from [`BLOCKS`] on: that plus the address of a block. A directory needs the place where its next entries
//!   begin, and `/proc/self/cmdline` and `/proc/self/environ` are texts that the host hands out in one piece.
//!
//! # Paths
//!
//! A host gives a program some directories, each with a name, and nothing outside of them. A path belongs to
//! the longest name that it begins with, by whole parts. A name that begins with `/` is for absolute paths. A
//! path that does not is looked for under the names that do not, such as `.`, and if there is none for it, under
//! the others as if the program had been started in `/`. Where no name fits, the error is 13, "permission denied".

use crate::rt::{add, and, call, div, eq, if_, int, le, load, load8, lt, mul, ne0, prim, rem, store, store8, sub};
use crate::rt::{Fb, FnTable, STR_BYTES};
use vow_backend::abi::{canonical, EXIT, STOP};
use vow_ir::{Export, Expr, FuncId, Import, ImportId, LocalId, ParCall, PrimOp, SysOp, Ty, FIRST_HANDLE, SECRET_WORDS, STAT_BYTES};

pub(crate) mod two;

/// The first handle of a file, and of a block.
const FILES: i64 = 16;
const BLOCKS: i64 = 1 << 40;
/// The fields of a block behind a handle: the file or, for a text, -1; where to go on; and the end of a text.
const FILE: i64 = STR_BYTES;
const NEXT: i64 = STR_BYTES + 8;
const END: i64 = STR_BYTES + 16;
const TEXT: i64 = STR_BYTES + 24;

/// Errors of Linux.
const NO_ENTRY: i64 = 2;
const BAD_HANDLE: i64 = 9;
const DENIED: i64 = 13;
const NOT_ALLOWED: i64 = 1;
const NOT_A_DIRECTORY: i64 = 20;
const IS_A_DIRECTORY: i64 = 21;
const INVALID: i64 = 22;
const NOT_THERE: i64 = 38;

/// The error of Linux for each of WASI, in their order.
const ERRORS: [u8; 77] = [
    0, 7, 13, 98, 99, 97, 11, 114, 9, 74, 16, 125, 10, 103, 111, 104, 35, 89, 33, 122, 17, 14, 27, 113, 43, 84, 115, 4, 22, 5, 106, 21, 40,
    24, 31, 90, 72, 36, 100, 102, 101, 23, 105, 19, 2, 8, 37, 67, 12, 42, 92, 28, 38, 107, 20, 39, 131, 88, 95, 25, 6, 75, 130, 1, 32, 71,
    93, 91, 34, 30, 29, 3, 116, 110, 26, 18, 13,
];
/// The kind of a file as Linux has it, in the highest four bits of its mode and for an entry, for each of WASI's.
const KINDS: [u8; 8] = [0, 6, 2, 4, 8, 12, 12, 10];

/// What a host calls to run the program.
pub(crate) const START: &str = "_start";

/// What a program cannot do on such a host.
pub(crate) const NO_THREADS: &str = "WASI preview 1 has no threads, which `spawn` and channels need";
pub(crate) const NO_SOCKETS: &str = "WASI preview 1 has no way to open a socket";

/// The body of a function, step by step.
pub(crate) struct Steps {
    pub fb: Fb,
    steps: Vec<(LocalId, Expr)>,
}

impl Steps {
    pub(crate) fn new(params: &[Ty]) -> Steps {
        Steps { fb: Fb::new(params), steps: Vec::new() }
    }

    /// The value of `e`, computed here.
    pub(crate) fn set(&mut self, e: Expr) -> Expr {
        let local = self.fb.fresh(Ty::I64);
        self.steps.push((local, e));
        Expr::Local(local)
    }

    /// Does `e`, of type `Unit`.
    pub(crate) fn run(&mut self, e: Expr) {
        let local = self.fb.fresh(Ty::Unit);
        self.steps.push((local, e));
    }

    /// Steps of their own, for a branch.
    pub(crate) fn branch(&mut self, f: impl FnOnce(&mut Steps) -> Expr) -> Expr {
        let outer = std::mem::take(&mut self.steps);
        let last = f(self);
        let steps = std::mem::replace(&mut self.steps, outer);
        steps.into_iter().rev().fold(last, |body, (local, val)| Expr::Let { local, val: Box::new(val), body: Box::new(body) })
    }

    pub(crate) fn p(&self, i: u32) -> Expr {
        self.fb.p(i)
    }
}

/// Bytes of the memory that the functions use while they run: no two run at the same time, and none keeps anything
/// there for another but [`Wasi::find`].
struct Room(i64);

impl Room {
    /// Where the host writes counts and numbers of files.
    fn out(&self, i: i64) -> Expr {
        int(self.0 + 8 * i)
    }

    /// 64 bytes for what the host writes in one piece.
    fn large(&self, at: i64) -> Expr {
        int(self.0 + 64 + at)
    }

    /// 48 bytes for [`Wasi::wait`], while what is written may be in the rest of the room.
    fn question(&self, at: i64) -> Expr {
        int(self.0 + 128 + at)
    }

    /// What [`Wasi::find`] found: the directory, and the address and the length of the rest of the path.
    fn found(&self, i: i64) -> Expr {
        int(self.0 + 32 + 8 * i)
    }
}

const ROOM: usize = 176;

pub(crate) struct Wasi<'a> {
    fns: &'a mut FnTable,
    imports: &'a mut Vec<Import>,
    room: &'a Room,
    /// Where [`ERRORS`] and then [`KINDS`] are.
    errors: i64,
    /// The program opens files, so a handle can be that of a text.
    opens: bool,
    /// For a host of WASI 0.2.
    two: Option<two::Two>,
}

pub(crate) fn load32(a: Expr) -> Expr {
    and(prim(PrimOp::Load32, vec![a]), 0xFFFF_FFFF)
}

pub(crate) fn store32(a: Expr, v: Expr) -> Expr {
    prim(PrimOp::Store32, vec![a, v])
}

fn is(a: &Expr, n: i64) -> Expr {
    eq(a.clone(), int(n))
}

fn byte(a: &Expr, at: i64) -> Expr {
    load8(add(a.clone(), int(at)))
}

fn both(a: Expr, b: Expr) -> Expr {
    if_(a, b, Expr::Bool(false), Ty::Bool)
}

fn either(a: Expr, b: Expr) -> Expr {
    if_(a, Expr::Bool(true), b, Ty::Bool)
}

pub(crate) fn word(cond: Expr, then: Expr, els: Expr) -> Expr {
    if_(cond, then, els, Ty::I64)
}

/// Replaces the operations in `e` for which `by` gives something else, for which it may take the arguments.
pub(crate) fn rewrite(e: &mut Expr, by: &mut dyn FnMut(PrimOp, &mut Vec<Expr>) -> Option<Expr>) {
    // Long programs nest deeply to the right, in the body of a `Let`.
    let mut e = e;
    loop {
        match e {
            Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => return,
            Expr::Let { val, body, .. } => {
                rewrite(val, by);
                e = body;
            }
            Expr::Par { calls, body } => {
                calls.iter_mut().flat_map(|c: &mut ParCall| &mut c.args).for_each(|a| rewrite(a, by));
                e = body;
            }
            Expr::Call { args, .. } | Expr::CallImport { args, .. } | Expr::Ctor { args, .. } | Expr::Spawn { args, .. } => {
                return args.iter_mut().for_each(|a| rewrite(a, by));
            }
            Expr::If { cond, then, els, .. } => {
                rewrite(cond, by);
                rewrite(then, by);
                e = els;
            }
            Expr::Match { scrut, arms, .. } => {
                rewrite(scrut, by);
                return arms.iter_mut().for_each(|a| rewrite(&mut a.body, by));
            }
            Expr::Prim { op, args } => {
                args.iter_mut().for_each(|a| rewrite(a, by));
                if let Some(new) = by(*op, args) {
                    *e = new;
                }
                return;
            }
        }
    }
}

/// Makes a lowered program one for WASI and returns its exports: `_start`, which calls `main` and ends the program with its
/// status, and [`STOP`] if the program has sums that end it. With `two` it is one for WASI 0.2, and the first export is
/// `wasi:cli/run`. `there`: the exports that it has already.
pub(crate) fn adapt(
    fns: &mut FnTable,
    imports: &mut Vec<Import>,
    main: Option<FuncId>,
    opens: bool,
    two: Option<two::Two>,
    there: &mut [Export],
) -> Vec<Export> {
    let room = Room(fns.static_block(&[0; ROOM]));
    let errors = fns.static_block(&[&ERRORS[..], &KINDS[..]].concat());
    let mut w = Wasi { fns, imports, room: &room, errors, opens, two };
    w.resolver();
    if two.is_some() {
        w.finish_exports(there);
    }
    // Without a program that may end itself, what would end it is a trap.
    let ends = two.is_none_or(|t| t.command);
    // Also those that this adds, which may allocate.
    let (mut i, mut stops) = (0, false);
    let mut realloc = None;
    while i < w.fns.funcs.len() {
        if let Some(mut f) = w.fns.funcs[i].take() {
            rewrite(&mut f.body, &mut |op, args| {
                stops |= ends && matches!(op, PrimOp::AddOrStop | PrimOp::SubOrStop | PrimOp::MulOrStop);
                stops |= ends && two.is_some() && op == PrimOp::Abort;
                w.replaced(op, args)
            });
            if stops {
                // It writes with functions that are looked at here, too.
                w.stop();
            }
            w.fns.funcs[i] = Some(f);
        }
        i += 1;
        if i == w.fns.funcs.len() && realloc.is_none() && two.is_some() && two::gets_memory(w.imports) {
            realloc = Some(crate::component::realloc(w.fns));
        }
    }
    let stop = stops.then(|| Export { name: STOP.into(), func: w.stop() });
    let start = main.map(|main| {
        if two.is_some() {
            // The result has an error if the status is another one than 0: WASI 0.2 has no others.
            let func = w.func("wasi.run", 0, Ty::I64, |w, b, _| {
                let status = b.set(call(main, vec![]));
                b.run(w.finish());
                ne0(and(status, 0xFF), int(1), int(0), Ty::I64)
            });
            return Export { name: canonical("", "4", &format!("{}#run", two::interface(two::RUN))), func };
        }
        let func = w.func("wasi.start", 0, Ty::Unit, |w, b, _| {
            let status = b.set(call(main, vec![]));
            let end = w.host(EXIT, vec![status.clone()]);
            // To return is the same as the status 0, and leaves a host that embeds the program alone.
            ne0(and(status, 0xFF), end, Expr::Unit, Ty::Unit)
        });
        Export { name: START.into(), func }
    });
    start.into_iter().chain(stop).chain(realloc).collect()
}

impl Wasi<'_> {
    /// What does what `op` does, if that needs something else.
    fn replaced(&mut self, op: PrimOp, args: &mut Vec<Expr>) -> Option<Expr> {
        if self.two.is_some() {
            if let Some(new) = self.alone(op, args) {
                return Some(new);
            }
        }
        let func = match op {
            // The backend says what the processor has, and that is not for the host to know.
            PrimOp::Sys(op) if op.is_instruction() => return None,
            PrimOp::Sys(op) => self.operation(op),
            PrimOp::PrintI64 => self.print_i64(),
            PrimOp::PrintBytes => self.print_bytes(),
            PrimOp::Secret(k) => {
                args.push(int(i64::from(k)));
                match self.two {
                    Some(_) => crate::component::secret(self.fns, self.imports),
                    None => self.secret(),
                }
            }
            // The backend ends the program with the function that is imported here.
            PrimOp::Abort => {
                if self.two.is_none() {
                    self.import(EXIT);
                }
                return None;
            }
            _ => return None,
        };
        Some(call(func, std::mem::take(args)))
    }

    fn func(&mut self, name: &str, params: usize, ret: Ty, body: impl FnOnce(&mut Wasi, &mut Steps, FuncId) -> Expr) -> FuncId {
        let (imports, room, errors, opens, two) = (&mut *self.imports, self.room, self.errors, self.opens, self.two);
        self.fns.memo(name, |fns, me| {
            let mut w = Wasi { fns, imports, room, errors, opens, two };
            let mut steps = Steps::new(&vec![Ty::I64; params]);
            let body = steps.branch(|b| body(&mut w, b, me));
            steps.fb.finish(name, ret, body)
        })
    }

    /// `wasi.stop(code)`: ends the program with the status in the lowest byte of `code`. The rest is the address of a text to
    /// write before, or 0.
    fn stop(&mut self) -> FuncId {
        self.func("wasi.stop", 1, Ty::Unit, |w, b, _| {
            let (code, write) = (b.p(0), w.write());
            let text = b.set(prim(PrimOp::ShrU, vec![code.clone(), int(8)]));
            let say = b.branch(|b| {
                b.set(call(write, vec![int(2), add(text.clone(), int(STR_BYTES)), load(text.clone())]));
                Expr::Unit
            });
            b.run(ne0(text, say, Expr::Unit, Ty::Unit));
            w.host(EXIT, vec![and(code, 0xFF)])
        })
    }

    fn import(&mut self, name: &str) -> ImportId {
        let import = vow_backend::abi::import(name).expect("a function of WASI");
        let at = self.imports.iter().position(|i| *i == import).unwrap_or_else(|| {
            self.imports.push(import);
            self.imports.len() - 1
        });
        ImportId(at as u32)
    }

    fn host(&mut self, name: &str, args: Vec<Expr>) -> Expr {
        if self.two.is_some() {
            return self.host2(name, args);
        }
        Expr::CallImport { import: self.import(name), args }
    }

    /// `value` if the host's answer `e` is 0, else minus the error.
    fn then(&mut self, e: Expr, value: Expr) -> Expr {
        let error = call(self.error(), vec![e.clone()]);
        ne0(e, error, value, Ty::I64)
    }

    /// `wasi.error(e)`: minus the error of Linux for one of WASI that is not 0.
    fn error(&mut self) -> FuncId {
        self.func("wasi.error", 1, Ty::I64, |w, b, _| {
            const UNKNOWN: i64 = 5;
            let e = b.p(0);
            let known = load8(add(int(w.errors), e.clone()));
            sub(int(0), word(lt(e, int(ERRORS.len() as i64)), known, int(UNKNOWN)))
        })
    }

    /// The bytes of a new block for `n` bytes of the host, and what frees it.
    fn buffer(&mut self, b: &mut Steps, n: Expr) -> (Expr, Expr) {
        let block = b.set(call(self.fns.str_with_cap(), vec![n]));
        (add(block.clone(), int(STR_BYTES)), call(self.fns.str_drop(), vec![block]))
    }

    fn operation(&mut self, op: SysOp) -> FuncId {
        use SysOp::*;
        if self.two.is_some() {
            if let Some(func) = self.operation2(op) {
                return func;
            }
        }
        match op {
            Read => self.read(),
            Write => self.write(),
            Open => self.open(),
            Close => self.close(),
            Stat => self.stat("wasi.stat", 1),
            Lstat => self.stat("wasi.lstat", 0),
            Fstat => self.fstat(),
            Lseek => self.func("wasi.seek", 3, Ty::I64, |w, b, _| {
                let file = w.file(b.p(0));
                let e = w.host("fd_seek", vec![file, b.p(1), b.p(2), w.room.out(0)]);
                let e = b.set(e);
                w.then(e, load(w.room.out(0)))
            }),
            Dup => self.func("wasi.dup", 3, Ty::I64, |_, b, _| {
                let h = b.p(0);
                let own = word(lt(h.clone(), int(2 * FIRST_HANDLE)), h.clone(), int(-NOT_THERE));
                word(lt(h.clone(), int(FIRST_HANDLE)), add(h, int(FIRST_HANDLE)), own)
            }),
            Fsync => self.func("wasi.sync", 1, Ty::I64, |w, b, _| {
                let file = w.file(b.p(0));
                let e = w.host("fd_sync", vec![file]);
                let e = b.set(e);
                w.then(e, int(0))
            }),
            Truncate => self.func("wasi.resize", 2, Ty::I64, |w, b, _| {
                const INVALID: i64 = 22;
                let (h, size) = (b.p(0), b.p(1));
                // For WASI the size has no sign.
                let set = b.branch(|b| {
                    let file = w.file(h);
                    let e = w.host("fd_filestat_set_size", vec![file, size.clone()]);
                    let e = b.set(e);
                    let r = w.then(e, int(0));
                    let r = b.set(r);
                    // A directory, or a file that was not opened to be written: on Linux that is no file for this.
                    word(either(is(&r, -DENIED), is(&r, -NOT_ALLOWED)), int(-INVALID), r)
                });
                ne0(word(lt(size, int(0)), int(1), int(0)), int(-INVALID), set, Ty::I64)
            }),
            Rename => self.rename(),
            // There are no permissions, so the mode does nothing.
            Mkdir => self.on_path("wasi.mkdir", 2, "path_create_directory"),
            Rmdir => self.func("wasi.rmdir", 1, Ty::I64, |w, b, _| w.with_path(b, b.p(0), |w, b, found| w.remove_directory(b, found))),
            Unlink => self.on_path("wasi.unlink", 1, "path_unlink_file"),
            // As on Linux a longer text is cut off. For the directory where the program runs WASI has nothing.
            Readlink => self.func("wasi.readlink", 3, Ty::I64, |w, b, _| {
                w.with_path(b, b.p(0), |w, b, [dir, at, n]| {
                    let e = w.host("path_readlink", vec![dir, at, n, b.p(1), b.p(2), w.room.out(0)]);
                    let e = b.set(e);
                    w.then(e, load32(w.room.out(0)))
                })
            }),
            ReadlinkAt => self.func("wasi.readlink_at", 4, Ty::I64, |w, b, _| {
                w.in_dir(b, b.p(0), b.p(1), |w, b, [dir, at, n]| {
                    let e = w.host("path_readlink", vec![dir, at, n, b.p(2), b.p(3), w.room.out(0)]);
                    let e = b.set(e);
                    w.then(e, load32(w.room.out(0)))
                })
            }),
            OpenAt => {
                let open = self.open_at();
                self.func("wasi.open_at", 4, Ty::I64, |w, b, _| {
                    w.in_dir(b, b.p(0), b.p(1), |_, b, [dir, at, n]| call(open, vec![dir, at, n, b.p(2)]))
                })
            }
            StatAt => {
                let fill = self.fill_stat();
                self.func("wasi.stat_at", 4, Ty::I64, |w, b, _| {
                    w.in_dir(b, b.p(0), b.p(1), |w, b, [dir, at, n]| {
                        let e = w.host("path_filestat_get", vec![dir, int(0), at, n, w.room.large(0)]);
                        call(fill, vec![e, b.p(2)])
                    })
                })
            }
            MkdirAt => self.func("wasi.mkdir_at", 3, Ty::I64, |w, b, _| {
                w.in_dir(b, b.p(0), b.p(1), |w, b, found| w.plain(b, "path_create_directory", found.to_vec()))
            }),
            UnlinkAt => self.func("wasi.unlink_at", 3, Ty::I64, |w, b, _| {
                w.in_dir(b, b.p(0), b.p(1), |w, b, found| {
                    let directory = b.branch(|b| w.remove_directory(b, found.clone()));
                    let file = b.branch(|b| w.plain(b, "path_unlink_file", found.to_vec()));
                    ne0(b.p(2), directory, file, Ty::I64)
                })
            }),
            // WASI has no call that renames and replaces nothing: a second name, which cannot be one that is taken, and then the first goes. A
            // directory has only one name; the host says so.
            RenameAt => self.func("wasi.rename_at", 5, Ty::I64, |w, b, _| {
                w.in_dir(b, b.p(0), b.p(1), |w, b, [dir, at, n]| {
                    w.in_dir(b, b.p(2), b.p(3), |w, b, [to_dir, to, to_n]| {
                        let new = b.branch(|b| {
                            let args = vec![dir.clone(), int(0), at.clone(), n.clone(), to_dir.clone(), to.clone(), to_n.clone()];
                            let r = w.plain(b, "path_link", args);
                            let linked = b.set(r);
                            // The first name goes if it is still that of this file, and not of one that another process put there in the meantime.
                            let first = b.branch(|b| {
                                let e =
                                    w.host("path_filestat_get", vec![to_dir.clone(), int(0), to.clone(), to_n.clone(), w.room.large(0)]);
                                let e = b.set(e);
                                let (dev, ino) = (b.set(load(w.room.large(0))), b.set(load(w.room.large(8))));
                                let e2 = w.host("path_filestat_get", vec![dir.clone(), int(0), at.clone(), n.clone(), w.room.large(0)]);
                                let e2 = b.set(e2);
                                let same = both(eq(dev, load(w.room.large(0))), eq(ino, load(w.room.large(8))));
                                let same = b.set(word(both(is(&e, 0), both(is(&e2, 0), same)), int(1), int(0)));
                                let gone = b.branch(|b| {
                                    let r = w.plain(b, "path_unlink_file", vec![dir.clone(), at.clone(), n.clone()]);
                                    let r = b.set(r);
                                    word(is(&r, -2), int(0), r.clone())
                                });
                                ne0(same, gone, int(0), Ty::I64)
                            });
                            ne0(linked.clone(), linked, first, Ty::I64)
                        });
                        let any = b.branch(|b| w.plain(b, "path_rename", vec![dir.clone(), at.clone(), n.clone(), to_dir, to, to_n]));
                        ne0(b.p(4), new, any, Ty::I64)
                    })
                })
            }),
            Getdents => self.entries(),
            ClockGettime => self.func("wasi.clock", 2, Ty::I64, |w, b, _| {
                // The clocks have the numbers of Linux.
                let e = w.host("clock_time_get", vec![b.p(0), int(1), w.room.out(0)]);
                let e = b.set(e);
                let now = b.set(load(w.room.out(0)));
                b.run(store(b.p(1), div(now.clone(), NS)));
                b.run(store(add(b.p(1), int(8)), rem(now, NS)));
                w.then(e, int(0))
            }),
            Sleep => self.sleep(),
            Getrandom => self.func("wasi.random", 3, Ty::I64, |w, b, _| {
                let e = w.host("random_get", vec![b.p(0), b.p(1)]);
                let e = b.set(e);
                w.then(e, b.p(1))
            }),
            // Each one by its name, so that nobody forgets one that WASI has.
            Socket | Connect | Accept | Sendto | Recvfrom | Shutdown | Bind | Listen | Getsockname | Getpeername | Setsockopt | Poll
            | Pipe | Nonblock | Sigmask | Sigwait | Watch | Discard | Lock | FindLock | Spawn | Wait | Kill | Getpid | Screen | Pty
            | Hold | Release | Getcwd | Fchmod | Fchown | Getxattr | Setxattr | Listxattr | Removexattr | CopyAccess | Flags
            | Getsockopt => {
                let n = op.row().args.len();
                self.func(&format!("wasi.none{n}"), n, Ty::I64, |_, _, _| int(-NOT_THERE))
            }
            Processor | Cipher | Multiply | Digest | Digest1 | Digest512 | Fold => {
                unreachable!("instructions, which `replaced` leaves alone")
            }
        }
    }

    /// `wasi.file(h)`: the file of the host for a handle.
    fn file(&mut self, h: Expr) -> Expr {
        let f = self.func("wasi.file", 1, Ty::I64, |w, b, _| {
            let h = b.p(0);
            let stream = word(lt(h.clone(), int(FIRST_HANDLE)), h.clone(), sub(h.clone(), int(FIRST_HANDLE)));
            let block = load(add(h.clone(), int(FILE - BLOCKS)));
            let own = if w.two.is_some() { w.behind(&h) } else { sub(h.clone(), int(FILES)) };
            let file = word(lt(h.clone(), int(BLOCKS)), own, block);
            word(lt(h, int(FILES)), stream, file)
        });
        call(f, vec![h])
    }

    /// `wasi.wait(file, what) -> 0`, or minus an error: waits until the file can be read (`what` is 1) or written (2). That it does not
    /// block is a matter of the one who started the program.
    fn wait(&mut self) -> FuncId {
        self.func("wasi.wait", 2, Ty::I64, |w, b, _| {
            const PAUSE: i64 = 5_000_000;
            let at = |i: i64| w.room.question(i);
            let out = b.set(call(w.fns.str_with_cap(), vec![int(32)]));
            let event = add(out.clone(), int(STR_BYTES));
            b.run(prim(PrimOp::Fill64, vec![at(0), int(6), int(0)]));
            b.run(store(at(8), b.p(1)));
            b.run(store(at(16), b.p(0)));
            let e = w.host("poll_oneoff", vec![at(0), event.clone(), int(1), w.room.out(2)]);
            let e = b.set(e);
            let e = b.set(ne0(e.clone(), e, load8(add(event.clone(), int(8))), Ty::I64));
            // Some hosts wait only for clocks: then a while, instead of asking again and again.
            let pause = b.branch(|b| {
                b.run(store(at(8), int(0)));
                b.run(store(at(16), int(1)));
                b.run(store(at(24), int(PAUSE)));
                w.host("poll_oneoff", vec![at(0), event, int(1), w.room.out(2)])
            });
            let e = b.set(ne0(e, pause, int(0), Ty::I64));
            b.run(call(w.fns.str_drop(), vec![out]));
            w.then(e, int(0))
        })
    }

    /// `wasi.fd_read(handle, at, n)` or `wasi.fd_write`: calls that function of the host for one range of bytes, and again for as long as it
    /// would have to wait. That call has to be the last thing here, so that it is a loop: a host may return from a wait at once, any number of times.
    fn transfer(&mut self, name: &str) -> FuncId {
        const AGAIN: i64 = 6;
        if self.two.is_some() {
            // Those wait themselves, and know for how long they may.
            let func = if name == "fd_read" { self.read2() } else { self.write2() };
            return self.func(&format!("wasi.{name}"), 3, Ty::I64, |w, b, _| {
                let file = w.file(b.p(0));
                call(func, vec![file, b.p(1), b.p(2)])
            });
        }
        self.func(&format!("wasi.{name}"), 3, Ty::I64, |w, b, me| {
            let file = w.file(b.p(0));
            let (range, done) = (w.room.out(0), w.room.out(1));
            b.run(store32(range.clone(), b.p(1)));
            b.run(store32(add(range.clone(), int(4)), b.p(2)));
            let e = w.host(name, vec![file, range, int(1), done.clone()]);
            let e = b.set(e);
            let again = b.branch(|b| {
                let file = w.file(b.p(0));
                let waited = b.set(call(w.wait(), vec![file, int(if name == "fd_read" { 1 } else { 2 })]));
                ne0(waited.clone(), waited, call(me, (0..3).map(|i| b.p(i)).collect()), Ty::I64)
            });
            let r = w.then(e.clone(), load32(done));
            word(is(&e, AGAIN), again, r)
        })
    }

    /// The result `r` of reading or writing. A file that was not opened for that is a bad handle, as on Linux; hosts say that it is not
    /// allowed, in one way or another.
    fn by_mode(&mut self, b: &mut Steps, r: Expr) -> Expr {
        let r = b.set(r);
        word(either(is(&r, -DENIED), is(&r, -NOT_ALLOWED)), int(-BAD_HANDLE), r)
    }

    fn read(&mut self) -> FuncId {
        self.func("wasi.read", 3, Ty::I64, |w, b, _| {
            let transfer = call(w.transfer("fd_read"), (0..3).map(|i| b.p(i)).collect());
            let h = b.p(0);
            let is_text = both(le(int(BLOCKS), h.clone()), lt(load(add(h.clone(), int(FILE - BLOCKS))), int(0)));
            if !w.opens {
                return w.by_mode(b, transfer);
            }
            let from_text = b.branch(|b| {
                let next = add(h, int(NEXT - BLOCKS));
                let at = b.set(load(next.clone()));
                let left = b.set(sub(load(add(next.clone(), int(END - NEXT))), at.clone()));
                let n = b.set(word(lt(b.p(2), left.clone()), b.p(2), left));
                let end = b.set(add(at.clone(), n.clone()));
                b.run(call(w.fns.copy_bytes(), vec![b.p(1), at, end.clone()]));
                b.run(store(next, end));
                n
            });
            let from_file = b.branch(|b| {
                let r = b.set(transfer);
                // What a host says of a directory differs: that it is no file, or that it may not be read.
                let odd = either(is(&r, -BAD_HANDLE), either(is(&r, -DENIED), is(&r, -NOT_ALLOWED)));
                let file = w.file(b.p(0));
                let e = w.host("fd_fdstat_get", vec![file, w.room.large(0)]);
                let directory = both(both(odd, eq(e, int(0))), eq(load8(w.room.large(0)), int(3)));
                {
                    let other = b.branch(|b| w.by_mode(b, r));
                    word(directory, int(-IS_A_DIRECTORY), other)
                }
            });
            word(is_text, from_text, from_file)
        })
    }

    fn write(&mut self) -> FuncId {
        self.func("wasi.write", 3, Ty::I64, |w, b, _| {
            let transfer = call(w.transfer("fd_write"), (0..3).map(|i| b.p(i)).collect());
            w.by_mode(b, transfer)
        })
    }

    /// `wasi.print(at, n)`: writes to standard output, or ends the program with status 1 as on other systems.
    fn print_bytes(&mut self) -> FuncId {
        self.func("wasi.print", 2, Ty::Unit, |w, b, me| {
            let (at, n) = (b.p(0), b.p(1));
            let write = w.write();
            let rest = b.branch(|b| {
                let done = b.set(call(write, vec![int(1), at.clone(), n.clone()]));
                let next = call(me, vec![add(at, done.clone()), sub(n.clone(), done.clone())]);
                if_(lt(int(0), done), next, w.host(EXIT, vec![int(1)]), Ty::Unit)
            });
            if_(lt(int(0), n), rest, Expr::Unit, Ty::Unit)
        })
    }

    /// `wasi.print_i64(n)`: its digits and the end of the line.
    fn print_i64(&mut self) -> FuncId {
        // `wasi.digits(at, n)`: writes the digits of `n <= 0` up to `at`, and says where the first is.
        let digits = self.func("wasi.digits", 2, Ty::I64, |_, b, me| {
            let (at, n) = (b.p(0), b.p(1));
            b.run(store8(at.clone(), sub(int(i64::from(b'0')), rem(n.clone(), 10))));
            word(lt(int(-10), n.clone()), at.clone(), call(me, vec![sub(at, int(1)), div(n, 10)]))
        });
        let print = self.print_bytes();
        self.func("wasi.print_i64", 1, Ty::Unit, |w, b, _| {
            let n = b.p(0);
            let end = w.room.large(32);
            b.run(store8(end.clone(), int(10)));
            let negative = word(lt(n.clone(), int(0)), n.clone(), sub(int(0), n.clone()));
            let first = b.set(call(digits, vec![w.room.large(31), negative]));
            let sign = b.set(sub(first.clone(), int(1)));
            let from = b.branch(|b| {
                b.run(store8(sign.clone(), int(i64::from(b'-'))));
                sign
            });
            let from = b.set(word(lt(n, int(0)), from, first));
            call(print, vec![from.clone(), sub(add(end, int(1)), from)])
        })
    }

    /// `wasi.secret(k)`: this word of the secret, which is drawn when the first is needed.
    fn secret(&mut self) -> FuncId {
        self.func("wasi.secret", 1, Ty::I64, |w, b, _| {
            // Whether it is there, and the words.
            let at = w.fns.static_block(&[0; 8 + 8 * SECRET_WORDS as usize]);
            let draw = b.branch(|b| {
                let e = w.host("random_get", vec![int(at + 8), int(8 * i64::from(SECRET_WORDS))]);
                let e = b.set(e);
                // No program starts without one elsewhere.
                b.run(ne0(e, w.host(EXIT, vec![int(1)]), Expr::Unit, Ty::Unit));
                store(int(at), int(1))
            });
            b.run(ne0(load(int(at)), Expr::Unit, draw, Ty::Unit));
            load(add(int(at + 8), mul(b.p(0), int(8))))
        })
    }

    fn sleep(&mut self) -> FuncId {
        self.func("wasi.sleep", 4, Ty::I64, |w, b, me| {
            // The time of the clock with the number `p(0)` until which to wait. Hosts disagree about such times, so
            // each round waits for what is left, and looks again as some return too early.
            let e = w.host("clock_time_get", vec![b.p(0), int(1), w.room.out(0)]);
            let now = b.set(e);
            let until = b.set(add(mul(load(b.p(2)), int(NS)), load(add(b.p(2), int(8)))));
            let left = b.set(sub(until, load(w.room.out(0))));
            let wait = b.branch(|b| {
                // One subscription to a clock: 48 bytes.
                let at = |i: i64| w.room.large(i);
                b.run(prim(PrimOp::Fill64, vec![at(0), int(6), int(0)]));
                b.run(store(at(16), b.p(0)));
                b.run(store(at(24), left.clone()));
                let out = b.set(call(w.fns.str_with_cap(), vec![int(32)]));
                let e = w.host("poll_oneoff", vec![at(0), add(out.clone(), int(STR_BYTES)), int(1), w.room.out(0)]);
                let e = b.set(e);
                b.run(call(w.fns.str_drop(), vec![out]));
                let again = call(me, (0..4).map(|i| b.p(i)).collect());
                w.then(e, again)
            });
            w.then(now, word(lt(int(0), left), wait, int(0)))
        })
    }

    // ----- Paths -----

    /// `wasi.skip(p)`: the text at `p` without the `/` and `./` it begins with, and without a `.` that is all of it.
    fn skip(&mut self) -> FuncId {
        self.func("wasi.skip", 1, Ty::I64, |_, b, me| {
            let p = b.p(0);
            let next = |n: i64| call(me, vec![add(p.clone(), int(n))]);
            let second = b.set(ne0(byte(&p, 0), byte(&p, 1), int(0), Ty::I64));
            let alone = word(is(&second, 0), add(p.clone(), int(1)), p.clone());
            let dot = word(is(&second, i64::from(b'/')), next(2), alone);
            let other = word(eq(byte(&p, 0), int(i64::from(b'.'))), dot, p.clone());
            word(eq(byte(&p, 0), int(i64::from(b'/'))), next(1), other)
        })
    }

    /// `wasi.under(name, p)`: what follows in `p` after the directory `name`, or 0 if `p` is not in it.
    fn under(&mut self) -> FuncId {
        self.func("wasi.under", 2, Ty::I64, |_, b, me| {
            let (q, p) = (b.p(0), b.p(1));
            let slash = i64::from(b'/');
            let at_end = either(eq(byte(&q, 0), int(0)), both(eq(byte(&q, 0), int(slash)), eq(byte(&q, 1), int(0))));
            let whole = either(eq(byte(&p, 0), int(0)), eq(byte(&p, 0), int(slash)));
            let next = call(me, vec![add(q.clone(), int(1)), add(p.clone(), int(1))]);
            let on = word(eq(byte(&q, 0), byte(&p, 0)), next, int(0));
            word(at_end, word(whole, p, int(0)), on)
        })
    }

    /// `wasi.search(file, absolute, p, best)`: looks through the directories from the number `file` on. Returns whether one
    /// has the path, or `best`, and leaves it in the room.
    fn search(&mut self) -> FuncId {
        let (skip, under) = (self.skip(), self.under());
        self.func("wasi.search", 4, Ty::I64, |w, b, me| {
            let (file, absolute, p, best) = (b.p(0), b.p(1), b.p(2), b.p(3));
            let e = w.host("fd_prestat_get", vec![file.clone(), w.room.out(0)]);
            let e = b.set(e);
            let look = b.branch(|b| {
                let n = b.set(load32(add(w.room.out(0), int(4))));
                let (name, free) = w.buffer(b, add(n.clone(), int(1)));
                let name = b.set(name);
                let e = w.host("fd_prestat_dir_name", vec![file.clone(), name.clone(), n.clone()]);
                let e = b.set(e);
                b.run(store8(add(name.clone(), n), int(0)));
                let same = eq(absolute.clone(), word(eq(byte(&name, 0), int(i64::from(b'/'))), int(1), int(0)));
                let q = b.set(call(skip, vec![name]));
                // The directory of all paths has an empty name here.
                let rest = word(eq(byte(&q, 0), int(0)), p.clone(), call(under, vec![q, p.clone()]));
                let rest = b.set(word(both(is(&e, 0), same), rest, int(0)));
                b.run(free);
                let better = b.set(word(lt(best.clone(), rest.clone()), int(1), int(0)));
                b.run(ne0(better.clone(), store(w.room.found(0), file.clone()), Expr::Unit, Ty::Unit));
                let best = ne0(better, rest, best.clone(), Ty::I64);
                call(me, vec![add(file, int(1)), absolute, p, best])
            });
            ne0(e, best, look, Ty::I64)
        })
    }

    /// `wasi.length(p, 0)`: how long the text at `p` is.
    fn length(&mut self) -> FuncId {
        self.func("wasi.length", 2, Ty::I64, |_, b, me| {
            let (p, n) = (b.p(0), b.p(1));
            ne0(load8(add(p.clone(), n.clone())), call(me, vec![p, add(n.clone(), int(1))]), n, Ty::I64)
        })
    }

    /// `wasi.find(path)`: finds the directory of a path, for [`Room::found`]. Returns 0 or minus an error.
    fn find(&mut self) -> FuncId {
        let (skip, search) = (self.skip(), self.search());
        let length = self.length();
        self.func("wasi.find", 1, Ty::I64, |w, b, _| {
            const FIRST: i64 = 3;
            let path = b.p(0);
            let p = b.set(call(skip, vec![path.clone()]));
            let absolute = b.set(word(eq(byte(&path, 0), int(i64::from(b'/'))), int(1), int(0)));
            let look = |absolute: Expr| call(search, vec![int(FIRST), absolute, p.clone(), int(0)]);
            let rest = b.set(look(absolute.clone()));
            let rest = b.set(word(both(is(&rest, 0), is(&absolute, 0)), look(int(1)), rest));
            let found = b.branch(|b| {
                let rest = b.set(call(skip, vec![rest.clone()]));
                let here = w.fns.static_block(b".\0");
                let rest = b.set(ne0(load8(rest.clone()), rest, int(here), Ty::I64));
                b.run(store(w.room.found(1), rest.clone()));
                b.run(store(w.room.found(2), call(length, vec![rest, int(0)])));
                int(0)
            });
            let found = ne0(rest, found, int(-DENIED), Ty::I64);
            ne0(load8(path), found, int(-NO_ENTRY), Ty::I64)
        })
    }

    /// Finds the path `p` and does what `then` says with its directory, the address of the rest and its length.
    fn with_path(&mut self, b: &mut Steps, p: Expr, then: impl FnOnce(&mut Self, &mut Steps, [Expr; 3]) -> Expr) -> Expr {
        let e = b.set(call(self.find(), vec![p]));
        let then = b.branch(|b| {
            let found = [0, 1, 2].map(|i| b.set(load(self.room.found(i))));
            then(self, b, found)
        });
        ne0(e.clone(), e, then, Ty::I64)
    }

    /// A call of the host that gives nothing back: 0, or minus the error.
    fn plain(&mut self, b: &mut Steps, name: &str, args: Vec<Expr>) -> Expr {
        let e = self.host(name, args);
        let e = b.set(e);
        self.then(e, int(0))
    }

    /// Does what `then` says with the host's number of the open directory `h`, the address of the name `p` and its length.
    fn in_dir(&mut self, b: &mut Steps, h: Expr, p: Expr, then: impl FnOnce(&mut Self, &mut Steps, [Expr; 3]) -> Expr) -> Expr {
        let length = self.length();
        let dir = self.file(h);
        let dir = b.set(dir);
        let n = b.set(call(length, vec![p.clone(), int(0)]));
        then(self, b, [dir, p, n])
    }

    /// Removes an empty directory. Of a file Node says on Windows that it is not there; here that is ENOTDIR, as elsewhere.
    fn remove_directory(&mut self, b: &mut Steps, [dir, at, n]: [Expr; 3]) -> Expr {
        let e = self.plain(b, "path_remove_directory", vec![dir.clone(), at.clone(), n.clone()]);
        let e = b.set(e);
        let absent = b.set(word(is(&e, -2), int(1), int(0)));
        let look = b.branch(|b| {
            let r = self.host("path_filestat_get", vec![dir, int(0), at, n, self.room.large(0)]);
            let r = b.set(r);
            const DIRECTORY: i64 = 3;
            let other = word(eq(load8(self.room.large(16)), int(DIRECTORY)), e.clone(), int(-NOT_A_DIRECTORY));
            word(is(&r, 0), other, e.clone())
        });
        ne0(absent, look, e, Ty::I64)
    }

    fn on_path(&mut self, name: &str, params: usize, host: &str) -> FuncId {
        self.func(name, params, Ty::I64, |w, b, _| {
            w.with_path(b, b.p(0), |w, b, found| {
                let e = w.host(host, found.to_vec());
                let e = b.set(e);
                w.then(e, int(0))
            })
        })
    }

    fn rename(&mut self) -> FuncId {
        self.func("wasi.rename", 2, Ty::I64, |w, b, _| {
            w.with_path(b, b.p(0), |w, b, from| {
                w.with_path(b, b.p(1), |w, b, to| {
                    let e = w.host("path_rename", from.into_iter().chain(to).collect());
                    let e = b.set(e);
                    w.then(e, int(0))
                })
            })
        })
    }

    // ----- Files -----

    fn open(&mut self) -> FuncId {
        // `wasi.same(a, b)`: whether two texts are equal up to the zero at their ends.
        let same = self.func("wasi.same", 2, Ty::I64, |_, b, me| {
            let (x, y) = (b.p(0), b.p(1));
            let next = call(me, vec![add(x.clone(), int(1)), add(y.clone(), int(1))]);
            word(eq(byte(&x, 0), byte(&y, 0)), ne0(byte(&x, 0), next, int(1), Ty::I64), int(0))
        });
        let file = self.two.is_none_or(|t| t.files).then(|| self.open_file());
        self.func("wasi.open", 3, Ty::I64, |w, b, _| {
            const NO_ENTRY: i64 = 2;
            let mut r = file.map_or(int(-NO_ENTRY), |f| call(f, vec![b.p(0), b.p(1)]));
            for (path, name, what) in [("/proc/self/environ", "wasi.environ", "environ"), ("/proc/self/cmdline", "wasi.args", "args")] {
                if !w.has_path(path) {
                    continue;
                }
                let text = match w.two {
                    Some(_) => w.text2(name, what),
                    None => w.text(name, what),
                };
                let at = w.fns.static_block(&[path.as_bytes(), b"\0"].concat());
                r = ne0(call(same, vec![b.p(0), int(at)]), call(text, vec![]), r, Ty::I64);
            }
            // Links to pipes on Linux, which a host follows as if they were names.
            for (stream, path) in two::STREAMS {
                if !w.has_path(path) {
                    continue;
                }
                let at = w.fns.static_block(&[path.as_bytes(), b"\0"].concat());
                r = ne0(call(same, vec![b.p(0), int(at)]), int(FIRST_HANDLE + stream), r, Ty::I64);
            }
            r
        })
    }

    /// Whether a path stands for something else than a file. For what is not there for its `main` that is so if the program says the path: what the
    /// host has to give is only what it uses.
    fn has_path(&self, path: &str) -> bool {
        self.two.is_none_or(|t| t.command) || self.fns.said.contains(path.as_bytes())
    }

    /// Opens the texts that the host gives with `{what}_get`, each with a zero at its end.
    fn text(&mut self, name: &str, what: &str) -> FuncId {
        self.func(name, 0, Ty::I64, |w, b, _| {
            let e = w.host(&format!("{what}_sizes_get"), vec![w.room.out(0), w.room.out(1)]);
            let e = b.set(e);
            let open = b.branch(|b| {
                let pointers = b.set(and(add(mul(load32(w.room.out(0)), int(4)), int(7)), -8));
                let size = b.set(load32(w.room.out(1)));
                let need = add(add(pointers.clone(), size.clone()), int(TEXT - STR_BYTES));
                let block = b.set(call(w.fns.str_with_cap(), vec![need]));
                let at = b.set(add(add(block.clone(), int(TEXT)), pointers));
                let e = w.host(&format!("{what}_get"), vec![add(block.clone(), int(TEXT)), at.clone()]);
                let e = b.set(e);
                b.run(store(add(block.clone(), int(FILE)), int(-1)));
                b.run(store(add(block.clone(), int(NEXT)), at.clone()));
                b.run(store(add(block.clone(), int(END)), add(at, size)));
                b.run(ne0(e.clone(), call(w.fns.str_drop(), vec![block.clone()]), Expr::Unit, Ty::Unit));
                w.then(e, add(block, int(BLOCKS)))
            });
            w.then(e, open)
        })
    }

    fn open_file(&mut self) -> FuncId {
        let open = self.open_at();
        self.func("wasi.open_file", 2, Ty::I64, |w, b, _| w.with_path(b, b.p(0), |_, b, [dir, at, n]| call(open, vec![dir, at, n, b.p(1)])))
    }

    /// `wasi.open_in(dir, at, n, flags)`: opens a path of `n` bytes from the directory of the host with this number on.
    fn open_at(&mut self) -> FuncId {
        // Errors of WASI.
        const NOT_A_DIRECTORY: i64 = 54;
        const IS_ONE: i64 = 31;
        const LOOP: i64 = 32;
        // `wasi.bare(p, n)`: the length of the path without the `/` at its end.
        let bare = self.func("wasi.bare", 2, Ty::I64, |_, b, me| {
            let (p, n) = (b.p(0), b.p(1));
            let less = b.set(sub(n.clone(), int(1)));
            let slash = eq(load8(add(p.clone(), less.clone())), int(i64::from(b'/')));
            word(lt(int(0), less.clone()), word(slash, call(me, vec![p, less]), n.clone()), n)
        });
        self.func("wasi.open_in", 4, Ty::I64, |w, b, _| {
            // Flags of Linux.
            const HOW: i64 = 3;
            const CREATE: i64 = 0o100;
            const NEW: i64 = 0o200;
            const EMPTY: i64 = 0o1000;
            const APPEND: i64 = 0o2000;
            const NO_WAIT: i64 = 0o4000;
            const DIRECTORY: i64 = 0o200_000;
            const NO_LINK: i64 = 0o400_000;
            // Rights of WASI: to read a file or a directory; and to write, sync the data, allocate and set the size.
            const READS: i64 = 1 << 1 | 1 << 14;
            const WRITES: i64 = 1 | 1 << 6 | 1 << 8 | 1 << 22;
            let flags = b.p(3);
            // `to` if the flag `of` is set.
            let flag = |of: i64, to: i64| ne0(and(flags.clone(), of), int(to), int(0), Ty::I64);
            let (dir, at, n) = (b.p(0), b.p(1), b.p(2));
            // As much as the directory allows its files, but only for what is asked: a host opens a file for writing if
            // it gets the right to write.
            let e = w.host("fd_fdstat_get", vec![dir.clone(), w.room.large(0)]);
            let e = b.set(e);
            let all = b.set(ne0(e, int(-1), load(w.room.large(16)), Ty::I64));
            let how = b.set(and(flags.clone(), HOW));
            let rights = word(is(&how, 0), and(all.clone(), !WRITES), word(is(&how, 1), and(all.clone(), !READS), all.clone()));
            let rights = b.set(rights);
            // Below a directory that is open to be read a program may still make and write files.
            let below = b.set(ne0(and(flags.clone(), DIRECTORY), all, rights.clone(), Ty::I64));
            let kind = add(add(flag(CREATE, 1), flag(DIRECTORY, 2)), add(flag(NEW, 4), flag(EMPTY, 8)));
            let follow = ne0(and(flags.clone(), NO_LINK), int(0), int(1), Ty::I64);
            let args = vec![dir, follow, at, n, kind, rights, below, add(flag(APPEND, 1), flag(NO_WAIT, 4)), w.room.out(0)];
            let (dir, at, n) = (args[0].clone(), args[2].clone(), args[3].clone());
            // Node follows a link here although it is told not to, so there is a look first: 7 is a link, and the errors are ENOTDIR and ELOOP.
            let link = b.branch(|b| {
                let e = w.host("path_filestat_get", vec![dir.clone(), int(0), at.clone(), n.clone(), w.room.large(0)]);
                let e = b.set(e);
                let kind = b.set(ne0(e, int(0), load8(w.room.large(16)), Ty::I64));
                word(is(&kind, 7), ne0(and(flags.clone(), DIRECTORY), int(NOT_A_DIRECTORY), int(LOOP), Ty::I64), int(0))
            });
            // A new file is never behind a link: the host says that something has the name.
            let new = both(eq(flag(CREATE, 1), int(1)), eq(flag(NEW, 1), int(1)));
            let link = b.set(word(new, int(0), ne0(and(flags.clone(), NO_LINK), link, int(0), Ty::I64)));
            let open = b.branch(|_| w.host("path_open", args));
            let e = b.set(ne0(link.clone(), link, open, Ty::I64));
            // `f/`, where there is a file `f`, cannot be made: Linux says that this is a directory. A host that looks first whether the name
            // is a link says that something is none, which is right only for what comes before.
            let last = b.set(word(lt(int(0), n.clone()), load8(sub(add(at.clone(), n.clone()), int(1))), int(0)));
            let odd = both(is(&e, NOT_A_DIRECTORY), both(is(&last, i64::from(b'/')), eq(flag(CREATE, 1), int(1))));
            let there = b.branch(|b| {
                let n = b.set(call(bare, vec![at.clone(), n]));
                let found = w.host("path_filestat_get", vec![dir, int(1), at, n, w.room.large(0)]);
                ne0(found, e.clone(), int(IS_ONE), Ty::I64)
            });
            let e = b.set(word(odd, there, e.clone()));
            let file = b.set(load32(w.room.out(0)));
            if w.two.is_some() {
                // A directory needs no more than a file.
                return w.then(e, w.handle(&file));
            }
            let directory = b.branch(|b| {
                let block = b.set(call(w.fns.str_with_cap(), vec![int(END - FILE)]));
                b.run(store(add(block.clone(), int(FILE)), file.clone()));
                b.run(store(add(block.clone(), int(NEXT)), int(0)));
                add(block, int(BLOCKS))
            });
            w.then(e, ne0(and(flags.clone(), DIRECTORY), directory, add(file, int(FILES)), Ty::I64))
        })
    }

    fn close(&mut self) -> FuncId {
        self.func("wasi.close", 1, Ty::I64, |w, b, _| {
            let h = b.p(0);
            let file = b.set(w.file(h.clone()));
            let free = call(w.fns.str_drop(), vec![sub(h.clone(), int(BLOCKS))]);
            b.run(if_(le(int(BLOCKS), h.clone()), free, Expr::Unit, Ty::Unit));
            let close = b.branch(|b| {
                let e = w.host("fd_close", vec![file.clone()]);
                let e = b.set(e);
                w.then(e, int(0))
            });
            word(either(lt(h, int(FILES)), lt(file, int(0))), int(0), close)
        })
    }

    /// `wasi.fill_stat(e, to) -> 0`, or minus the error if `e` is one: makes the `stat` of Linux from that of WASI. There are no
    /// permissions, so those bits are 0.
    fn fill_stat(&mut self) -> FuncId {
        // WASI has nanoseconds since 1970 without a sign, up to the year 2554, and hosts give a time before 1970 as minus so many.
        // No file system of 32 bits goes back further than 2^31 seconds, so what seems to be before that is after the year 2262.
        let time = self.func("wasi.time", 1, Ty::I64, |_, b, _| word(lt(b.p(0), int(-NS << 31)), int(i64::MAX), b.p(0)));
        self.func("wasi.fill_stat", 2, Ty::I64, |w, b, _| {
            let (e, to) = (b.p(0), b.p(1));
            let fill = b.branch(|b| {
                let from = |at: i64| load(w.room.large(at));
                let mut put = |at: i64, v: Expr| b.run(store(add(to.clone(), int(at)), v));
                put(0, from(0)); // device
                put(8, from(8)); // number
                put(16, from(24)); // links
                let kind = load8(add(int(w.errors + ERRORS.len() as i64), and(load8(w.room.large(16)), 7)));
                put(24, mul(kind, int(1 << 12)));
                put(48, from(32)); // size
                for (i, at) in [72, 88, 104].into_iter().enumerate() {
                    let time = call(time, vec![from(40 + 8 * i as i64)]);
                    b.run(store(add(to.clone(), int(at)), div(time.clone(), NS)));
                    b.run(store(add(to.clone(), int(at + 8)), rem(time, NS)));
                }
                int(0)
            });
            b.run(prim(PrimOp::Fill64, vec![to, int(STAT_BYTES / 8), int(0)]));
            w.then(e, fill)
        })
    }

    fn stat(&mut self, name: &str, follow: i64) -> FuncId {
        let fill = self.fill_stat();
        self.func(name, 2, Ty::I64, |w, b, _| {
            w.with_path(b, b.p(0), |w, b, [dir, at, n]| {
                let e = w.host("path_filestat_get", vec![dir, int(follow), at, n, w.room.large(0)]);
                call(fill, vec![e, b.p(1)])
            })
        })
    }

    fn fstat(&mut self) -> FuncId {
        let fill = self.fill_stat();
        self.func("wasi.fstat", 2, Ty::I64, |w, b, _| {
            let file = b.set(w.file(b.p(0)));
            // A text is a file of unknown size, as in `/proc`.
            let text = b.branch(|b| {
                b.run(prim(PrimOp::Fill64, vec![w.room.large(0), int(8), int(0)]));
                b.run(store8(w.room.large(16), int(4)));
                int(0)
            });
            let e = w.host("fd_filestat_get", vec![file.clone(), w.room.large(0)]);
            call(fill, vec![word(lt(file, int(0)), text, e), b.p(1)])
        })
    }

    /// `wasi.entries(h, to, n)`: the next entries of a directory as Linux writes them, at most `n` bytes.
    fn entries(&mut self) -> FuncId {
        const HEAD: i64 = 24;
        // `wasi.entry(from, end, to, last, next)`: turns the entries between `from` and `end` into those from `to` up to `last`,
        // and stores after each where to go on. Returns the end of them.
        let entry = self.func("wasi.entry", 5, Ty::I64, |w, b, me| {
            let [from, end, to, last, next] = [0, 1, 2, 3, 4].map(|i| b.p(i));
            let name = b.set(add(from.clone(), int(HEAD)));
            // The last entry may be cut off anywhere.
            let some = b.branch(|b| {
                let behind = b.set(add(name.clone(), load32(add(from.clone(), int(16)))));
                // The name of Linux begins at 19 and has a zero at its end.
                let size = b.set(and(add(sub(behind.clone(), from.clone()), int(3)), -8));
                let copy = b.branch(|b| {
                    b.run(store(to.clone(), load(add(from.clone(), int(8)))));
                    b.run(store(add(to.clone(), int(8)), load(from.clone())));
                    b.run(store(next.clone(), load(from.clone())));
                    let kind = load8(add(int(w.errors + ERRORS.len() as i64), and(byte(&from, 20), 7)));
                    b.run(prim(PrimOp::Store16, vec![add(to.clone(), int(16)), size.clone()]));
                    b.run(store8(add(to.clone(), int(18)), kind));
                    let text = add(to.clone(), int(19));
                    let zero = add(text.clone(), sub(behind.clone(), name.clone()));
                    b.run(call(w.fns.copy_bytes(), vec![text, name.clone(), behind.clone()]));
                    b.run(store8(zero, int(0)));
                    call(me, vec![behind.clone(), end.clone(), add(to.clone(), size.clone()), last.clone(), next.clone()])
                });
                word(both(le(behind, end.clone()), le(add(to.clone(), size), last)), copy, to.clone())
            });
            word(le(name, end), some, to)
        });
        self.func("wasi.entries", 3, Ty::I64, |w, b, _| {
            let (h, to, n) = (b.p(0), b.p(1), b.p(2));
            let read = b.branch(|b| {
                let block = b.set(sub(h.clone(), int(BLOCKS)));
                let next = b.set(add(block.clone(), int(NEXT)));
                let (from, free) = w.buffer(b, n.clone());
                let from = b.set(from);
                let args = vec![load(add(block, int(FILE))), from.clone(), n.clone(), load(next.clone()), w.room.out(0)];
                let e = w.host("fd_readdir", args);
                let e = b.set(e);
                let used = b.set(ne0(e.clone(), int(0), load32(w.room.out(0)), Ty::I64));
                let end = call(entry, vec![from.clone(), add(from, used.clone()), to.clone(), add(to.clone(), n), next]);
                let r = b.set(sub(end, to));
                b.run(free);
                // Not even one fits.
                let r = word(both(is(&r, 0), lt(int(0), used)), int(-INVALID), r);
                w.then(e, r)
            });
            word(lt(h, int(BLOCKS)), int(-NOT_A_DIRECTORY), read)
        })
    }
}

/// Nanoseconds in a second.
const NS: i64 = 1_000_000_000;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_error_and_kind_has_a_number() {
        assert_eq!(ERRORS[1..].iter().filter(|e| **e == 0).count(), 0);
        // success, badf, noent, nosys, notcapable
        assert_eq!([0, 8, 44, 52, 76].map(|e: usize| ERRORS[e]), [0, 9, 2, 38, 13]);
        assert_eq!(KINDS.map(|k| u32::from(k) << 12)[3..5], [0o040_000, 0o100_000]);
    }
}
