//! Starting programs and holding a terminal on ARM64, for Linux and macOS: what `x86proc.rs` says about the operations holds
//! here, too. Of macOS only the functions of libSystem are used, which has no way to share the memory with the child that all
//! of them allow: there `fork` copies the tables of the pages, and the child tells of an error through a pipe.

use crate::a64::{self, access_at, addsub_imm, load, mov, pair, store, Asm, Cc, Label, Mem, Order, Shift, Step, SP, ZR};
use crate::a64low::MEMORY;
use crate::a64opt::COMMITTED;
use crate::a64rt::{back, keep, Runtime, EINTR};
use vow_ir::{hold, spawn, HOLD_TEXT, SPAWN_WORDS};

/// As in `x86proc.rs`, by their places in the state: the process that waits for the end, and the end of its pipe plus one.
const WAITER: u64 = 640;
const PIPE: u64 = 648;

const EAGAIN: u64 = 11;
const EBUSY: i64 = 16;
const EINVAL: i64 = 22;
/// What [`every_file`] needs: a `struct proc_bsdinfo` of macOS, and the beginning of `/proc/self/status`, up to its `FDSize`.
const FILES_ROOM: i64 = 528;
/// SIGHUP, SIGINT, SIGQUIT and SIGTERM, on both systems.
pub(crate) const SIGNALS: [i64; 4] = [1, 2, 3, 15];
/// The same on both systems and all processors.
const O_RDWR: i64 = 2;

/// What a call gets in a register, from `x0` on.
enum To {
    N(i64),
    R(u8),
    /// The 32 bits at this place from `sp` on, with zeros above.
    W(i64),
    /// The address of this place.
    A(i64),
}
use To::*;

/// A system call on Linux, by its number, and a function of libSystem that returns an `int`. `x0` is the result, or minus the number
/// of an error. `x0`-`x17` are destroyed.
fn call(rt: &mut Runtime, asm: &mut Asm, number: i64, name: &'static str, args: &[To]) {
    for (to, arg) in (0..).zip(args) {
        match arg {
            N(n) => asm.mov_imm(to, *n),
            R(r) => asm.put(mov(to, *r)),
            W(at) => asm.put(load(Mem::W, to, SP, *at)),
            A(at) => asm.add_imm(to, SP, *at),
        }
    }
    if rt.linux() {
        rt.svc(asm, number);
    } else {
        rt.checked(asm, name);
    }
}

/// `ioctl(file, request, argument)`, whose last one macOS expects at `sp`: the 16 bytes there are free.
fn ioctl(rt: &mut Runtime, asm: &mut Asm, file: To, [linux, mac]: [i64; 2], argument: To) {
    if !rt.linux() {
        match argument {
            N(n) => asm.mov_imm(9, n),
            R(r) => asm.put(mov(9, r)),
            A(at) => asm.add_imm(9, SP, at),
            W(at) => asm.put(load(Mem::W, 9, SP, at)),
        }
        asm.put(store(Mem::X, 9, SP, 0));
    }
    let request = if rt.linux() { linux } else { mac };
    call(rt, asm, 29, "_ioctl", &[file, N(request), argument]);
}

/// Blocks the signals of the set at `set`, and all others not; keeps those that were blocked at `old`.
fn mask(rt: &mut Runtime, asm: &mut Asm, set: i64, old: Option<i64>) {
    let how = if rt.linux() { 2 } else { 3 }; // SIG_SETMASK
    call(rt, asm, 135, "_sigprocmask", &[N(how), A(set), old.map_or(N(0), A), N(8)]);
}

/// A pipe whose ends other programs do not get, at `at`. Neither end is one of the numbers 0 to 2, which are free in a program that
/// was started without its standard files: what it prints would go there.
fn pipe(rt: &mut Runtime, asm: &mut Asm, at: i64, failed: Label) {
    call(rt, asm, 59, "_pipe", &[A(at), N(0x80000)]);
    asm.jump_not_zero(0, failed);
    if !rt.linux() {
        for end in [at, at + 4] {
            close_later(rt, asm, W(end));
        }
    }
    for end in [at, at + 4] {
        let high = asm.label();
        asm.put(load(Mem::W, 9, SP, end));
        asm.put(a64::cmp_imm(9, 3));
        asm.jump_if(Cc::Hs, high);
        asm.mov_imm(9, 3);
        asm.put(store(Mem::X, 9, SP, 0));
        call(rt, asm, 25, "_fcntl", &[W(end), N(if rt.linux() { 1030 } else { 67 }), N(3)]); // F_DUPFD_CLOEXEC
        asm.jump_bit(true, 0, 63, high);
        asm.put(store(Mem::X, 0, SP, 8));
        call(rt, asm, 57, "_close", &[W(end)]);
        asm.put(load(Mem::W, 9, SP, 8));
        asm.put(store(Mem::W, 9, SP, end));
        asm.bind(high);
    }
}

/// On macOS: other programs do not get this file.
fn close_later(rt: &mut Runtime, asm: &mut Asm, file: To) {
    asm.mov_imm(9, 1); // FD_CLOEXEC
    asm.put(store(Mem::X, 9, SP, 0));
    call(rt, asm, 25, "_fcntl", &[file, N(2)]); // F_SETFD
}

/// Closes all files from 3 on (`close_range` with these flags) or, on macOS and an older Linux, does `one` with each number in `r`
/// for which this process has room. The [`FILES_ROOM`] bytes at `room` are free.
fn every_file(rt: &mut Runtime, asm: &mut Asm, flags: i64, r: u8, room: i64, one: impl FnOnce(&mut Runtime, &mut Asm)) {
    let [done, next, known] = std::array::from_fn(|_| asm.label());
    if rt.linux() {
        call(rt, asm, 436, "", &[N(3), N(0xFFFF_FFFF), N(flags)]);
        asm.jump_zero(0, done);
        // How large the table of the files is. The limit may be lower: it says what can be opened from now on.
        let [name, find, digit, limit] = std::array::from_fn(|_| asm.label());
        asm.mov_imm(0, -100); // AT_FDCWD
        asm.address(1, name);
        asm.mov_imm(2, 0x80000);
        call(rt, asm, 56, "", &[]); // openat
        asm.jump_bit(true, 0, 63, limit);
        asm.put(mov(r, 0));
        call(rt, asm, 63, "", &[R(r), A(room), N(FILES_ROOM - 16)]); // read
        asm.put(store(Mem::X, 0, SP, room + FILES_ROOM - 8));
        call(rt, asm, 57, "", &[R(r)]);
        asm.put(load(Mem::X, 12, SP, room + FILES_ROOM - 8));
        asm.add_imm(12, 12, -16); // the last place to look at
        asm.add_imm(10, SP, room);
        asm.mov_imm(11, i64::from_le_bytes(*b"\nFDSize:"));
        asm.mov_imm(9, -1);
        asm.bind(find);
        asm.add_imm(9, 9, 1);
        asm.put(a64::cmp(9, 12));
        asm.jump_if(Cc::Gt, limit);
        asm.put(access_at(true, Mem::X, 13, 10, 9, false));
        asm.put(a64::cmp(13, 11));
        asm.jump_if(Cc::Ne, find);
        asm.put(a64::add(10, 10, 9));
        asm.add_imm(10, 10, 9);
        asm.mov_imm(r, 0);
        asm.mov_imm(12, 10);
        asm.bind(digit);
        asm.put(load(Mem::B, 9, 10, 0));
        asm.add_imm(9, 9, -i64::from(b'0'));
        asm.put(a64::cmp_imm(9, 10));
        asm.jump_if(Cc::Hs, known);
        asm.put(a64::madd(false, r, r, 12, 9));
        asm.add_imm(10, 10, 1);
        asm.jump(digit);
        asm.bind(name);
        asm.bytes(b"/proc/self/status\0");
        asm.align(4);
        asm.bind(limit);
        call(rt, asm, 163, "", &[N(7), A(room)]); // getrlimit: RLIMIT_NOFILE
        asm.put(load(Mem::X, r, SP, room));
        // What a kernel allows if nobody has told it otherwise. A limit of a thousand million would take a minute.
        asm.mov_imm(9, 1 << 20);
        asm.put(a64::cmp(r, 9));
        asm.jump_if(Cc::Lo, known);
        asm.put(mov(r, 9));
    } else {
        // proc_pidinfo(.., PROC_PIDTBSDINFO, ..) says how large the table of the files is: `pbi_nfiles`.
        call(rt, asm, 0, "_getpid", &[]);
        asm.put(mov(9, 0));
        call(rt, asm, 0, "_proc_pidinfo", &[R(9), N(3), N(0), A(room), N(136)]);
        asm.put(load(Mem::W, r, SP, room + 96));
        asm.put(a64::cmp_imm(0, 136));
        asm.jump_if(Cc::Eq, known);
        call(rt, asm, 0, "_getdtablesize", &[]);
        asm.put(mov(r, 0));
    }
    asm.bind(known);
    asm.bind(next);
    asm.add_imm(r, r, -1);
    asm.put(a64::cmp_imm(r, 3));
    asm.jump_if(Cc::Lt, done);
    one(rt, asm);
    asm.jump(next);
    asm.bind(done);
}

/// `dup2`
fn dup(rt: &mut Runtime, asm: &mut Asm, file: To, to: i64) {
    call(rt, asm, 24, "_dup2", &[file, N(to), N(0)]);
}

fn fork(rt: &mut Runtime, asm: &mut Asm) {
    call(rt, asm, 220, "_fork", &[N(17), N(0), N(0), N(0), N(0)]);
}

fn end(rt: &mut Runtime, asm: &mut Asm, status: i64) {
    asm.mov_imm(0, status);
    rt.leave(asm);
}

/// Waits for the end of the child whose number `from` puts into `x0`.
fn reap(rt: &mut Runtime, asm: &mut Asm, from: impl Fn(&Runtime, &mut Asm)) {
    let again = asm.label();
    asm.bind(again);
    from(rt, asm);
    asm.mov_imm(1, 0);
    asm.mov_imm(2, 0);
    asm.mov_imm(3, 0);
    call(rt, asm, 260, "_wait4", &[]);
    asm.put(addsub_imm(false, true, ZR, 0, EINTR));
    asm.jump_if(Cc::Eq, again);
}

/// `Spawn`: `x0` = the description, `x1` its size, `x2`, `x3`, `x4` the files, `x5` = [`spawn`].
pub(crate) fn emit_spawn(rt: &mut Runtime, asm: &mut Asm) {
    // From 16 on: all signals, those that waited before, the error of the child, its number, 32 zeros, a pipe, and room for `every_file`.
    const ALL: i64 = 16;
    const OLD: i64 = 24;
    const ERROR: i64 = 32;
    const CHILD: i64 = 40;
    const ZEROS: i64 = 48;
    const PIPES: i64 = 80;
    const KEPT: i64 = 96;
    const FILES: i64 = KEPT + 64;
    const FRAME: i64 = FILES + FILES_ROOM;
    let [this, input, output, errors, how, around]: [u8; 6] = [19, 20, 21, 22, 23, 24];
    let [bad, next, done, child, out, fail, fine] = std::array::from_fn(|_| asm.label());
    let mac = !rt.linux();
    asm.add_imm(SP, SP, -FRAME);
    (0..4).for_each(|k| keep(asm, 19 + 2 * k, 20 + 2 * k, KEPT + 16 * i64::from(k)));
    for (to, from) in [(this, 0), (input, 2), (output, 3), (errors, 4), (how, 5)] {
        asm.put(mov(to, from));
    }

    // The words lie inside, the arguments and the environment end with a 0, and all ends with a zero byte.
    let least = SPAWN_WORDS as u64 + 2;
    asm.put(a64::cmp_imm(1, 8 * least));
    asm.jump_if(Cc::Lo, bad);
    asm.add_imm(9, 1, -1);
    asm.put(access_at(true, Mem::B, 9, this, 9, false));
    asm.jump_not_zero(9, bad);
    asm.put(load(Mem::X, 10, this, 0));
    asm.put(a64::addsub(true, true, ZR, 10, 1, Shift::Lsr, 3));
    asm.jump_if(Cc::Hi, bad);
    asm.put(a64::cmp_imm(10, least));
    asm.jump_if(Cc::Lo, bad);
    asm.put(load(Mem::X, 11, this, 8));
    asm.put(a64::cmp_imm(11, least - 1));
    asm.jump_if(Cc::Lo, bad);
    asm.put(a64::cmp(11, 10));
    asm.jump_if(Cc::Hs, bad);
    for end in [10, 11] {
        asm.add_imm(9, end, -1);
        asm.put(access_at(true, Mem::X, 9, this, 9, true));
        asm.jump_not_zero(9, bad);
    }
    asm.put(load(Mem::X, 9, this, 16));
    asm.jump_zero(9, bad);
    asm.put(a64::addsub(false, false, around, this, 11, Shift::Lsl, 3));
    // Distances become addresses.
    asm.bind(next);
    asm.add_imm(10, 10, -1);
    asm.put(a64::cmp_imm(10, 2));
    asm.jump_if(Cc::Lo, done);
    asm.put(access_at(true, Mem::X, 9, this, 10, true));
    asm.jump_zero(9, next);
    asm.put(a64::cmp(9, 1));
    asm.jump_if(Cc::Hs, bad);
    asm.put(a64::add(9, 9, this));
    asm.put(access_at(false, Mem::X, 9, this, 10, true));
    asm.jump(next);
    asm.bind(done);

    asm.mov_imm(9, -1);
    keep(asm, 9, ZR, ALL);
    keep(asm, ZR, ZR, ERROR);
    keep(asm, ZR, ZR, ZEROS);
    keep(asm, ZR, ZR, ZEROS + 16);
    if mac {
        pipe(rt, asm, PIPES, out);
    }
    mask(rt, asm, ALL, Some(OLD));
    // CLONE_VM | CLONE_VFORK | SIGCHLD: the child has this stack until the other program runs.
    call(rt, asm, 220, "_fork", &[N(0x4111), N(0), N(0), N(0), N(0)]);
    asm.jump_zero(0, child);
    asm.put(store(Mem::X, 0, SP, CHILD));
    mask(rt, asm, OLD, None);
    if mac {
        let again = asm.label();
        call(rt, asm, 57, "_close", &[W(PIPES + 4)]);
        asm.bind(again);
        call(rt, asm, 63, "_read", &[W(PIPES), A(ERROR), N(8)]);
        asm.put(addsub_imm(false, true, ZR, 0, EINTR));
        asm.jump_if(Cc::Eq, again);
        call(rt, asm, 57, "_close", &[W(PIPES)]);
    }
    asm.put(load(Mem::X, 0, SP, CHILD));
    asm.jump_bit(true, 0, 63, out);
    asm.put(load(Mem::X, 9, SP, ERROR));
    asm.jump_zero(9, out);
    reap(rt, asm, |_, asm| asm.put(load(Mem::X, 0, SP, CHILD)));
    asm.put(load(Mem::X, 0, SP, ERROR));
    asm.jump(out);

    asm.bind(child);
    for (bit, number, name) in [(spawn::SESSION, 157, "_setsid"), (spawn::GROUP, 154, "_setpgid")] {
        let no = asm.label();
        asm.jump_bit(false, how, bit.trailing_zeros() as u8, no);
        call(rt, asm, number, name, &[N(0), N(0)]);
        asm.jump_bit(true, 0, 63, fail);
        asm.bind(no);
    }
    // What this program ignores, the other one is not to: SIGPIPE
    call(rt, asm, 134, "_sigaction", &[N(13), A(ZEROS), N(0), N(8)]);
    for (file, to) in [(input, 0), (output, 1), (errors, 2)] {
        let same = asm.label();
        asm.put(a64::cmp_imm(file, to as u64));
        asm.jump_if(Cc::Eq, same);
        dup(rt, asm, R(file), to);
        asm.jump_bit(true, 0, 63, fail);
        asm.bind(same);
    }
    let no = asm.label();
    asm.jump_bit(false, how, spawn::TERMINAL.trailing_zeros() as u8, no);
    ioctl(rt, asm, N(0), [0x540E, 0x2000_7461], N(0)); // TIOCSCTTY
    asm.jump_bit(true, 0, 63, fail);
    asm.bind(no);
    let here = asm.label();
    asm.put(load(Mem::X, 9, this, 24));
    asm.jump_zero(9, here);
    call(rt, asm, 49, "_chdir", &[R(9)]);
    asm.jump_bit(true, 0, 63, fail);
    asm.bind(here);
    // The other program gets no other file, also none that this one was started with, or that another thread of it has opened on
    // macOS and not marked yet.
    every_file(rt, asm, 4, input, FILES, |rt, asm| {
        if mac {
            close_later(rt, asm, R(input));
        } else {
            call(rt, asm, 25, "", &[R(input), N(2), N(1)]); // fcntl: F_SETFD, FD_CLOEXEC
        }
    });
    mask(rt, asm, ZEROS, None);
    asm.put(load(Mem::X, 0, this, 16));
    asm.add_imm(1, this, 8 * SPAWN_WORDS);
    asm.put(mov(2, around));
    call(rt, asm, 221, "_execve", &[]);
    asm.bind(fail);
    asm.put(store(Mem::X, 0, SP, ERROR));
    if mac {
        call(rt, asm, 64, "_write", &[W(PIPES + 4), A(ERROR), N(8)]);
    }
    end(rt, asm, 127);

    asm.bind(bad);
    asm.mov_imm(0, -EINVAL);
    asm.jump(fine);
    asm.bind(out);
    asm.bind(fine);
    (0..4).for_each(|k| back(asm, 19 + 2 * k, 20 + 2 * k, KEPT + 16 * i64::from(k)));
    asm.add_imm(SP, SP, FRAME);
}

/// `Pty`: `x0` = where the two numbers go.
pub(crate) fn emit_pty(rt: &mut Runtime, asm: &mut Asm) {
    let [name, bad, out] = std::array::from_fn(|_| asm.label());
    let linux = rt.linux();
    // [16]: x19 and x20, [32]: the lock, or the name of the other end (128 bytes)
    const FRAME: i64 = 176;
    let flags = O_RDWR | if linux { 0o400 | 0x80000 } else { 0x20000 | 0x100_0000 }; // O_NOCTTY | O_CLOEXEC
    asm.add_imm(SP, SP, -FRAME);
    keep(asm, 19, 20, 16);
    asm.put(mov(19, 0));
    if linux {
        asm.address(1, name);
        asm.mov_imm(0, -100); // AT_FDCWD
        asm.mov_imm(2, flags);
        asm.mov_imm(3, 0);
        rt.svc(asm, 56); // openat
        asm.jump_bit(true, 0, 63, out);
        asm.put(mov(20, 0));
        keep(asm, ZR, ZR, 32);
        call(rt, asm, 29, "", &[R(20), N(0x4004_5431), A(32)]); // TIOCSPTLCK
        asm.jump_not_zero(0, bad);
        call(rt, asm, 29, "", &[R(20), N(0x5441), N(flags)]); // TIOCGPTPEER
    } else {
        call(rt, asm, 0, "_posix_openpt", &[N(O_RDWR | 0x20000)]);
        asm.jump_bit(true, 0, 63, out);
        asm.put(mov(20, 0));
        close_later(rt, asm, R(20));
        for step in ["_grantpt", "_unlockpt"] {
            call(rt, asm, 0, step, &[R(20)]);
            asm.jump_not_zero(0, bad);
        }
        asm.add_imm(9, SP, 32);
        asm.put(store(Mem::X, 9, SP, 0));
        call(rt, asm, 0, "_ioctl", &[R(20), N(0x4080_7453)]); // TIOCPTYGNAME
        asm.jump_not_zero(0, bad);
        call(rt, asm, 0, "_open", &[A(32), N(flags)]);
    }
    asm.jump_bit(true, 0, 63, bad);
    asm.put(store(Mem::W, 20, 19, 0));
    asm.put(store(Mem::W, 0, 19, 4));
    asm.mov_imm(0, 0);
    asm.jump(out);
    asm.bind(bad);
    asm.put(mov(19, 0));
    call(rt, asm, 57, "_close", &[R(20)]);
    asm.put(mov(0, 19));
    asm.bind(out);
    back(asm, 19, 20, 16);
    asm.add_imm(SP, SP, FRAME);
    if linux {
        let after = asm.label();
        asm.jump(after);
        asm.bind(name);
        asm.bytes(b"/dev/ptmx\0");
        asm.align(4);
        asm.bind(after);
    }
}

/// `Screen`: `x0` = the terminal, `x1` = its `struct winsize`, `x2` = whether to set it.
pub(crate) fn emit_screen(rt: &mut Runtime, asm: &mut Asm) {
    let [get, out] = std::array::from_fn(|_| asm.label());
    asm.add_imm(SP, SP, -16);
    asm.put(mov(10, 1));
    asm.jump_bit(false, 2, 0, get);
    ioctl(rt, asm, R(0), [0x5414, 0x8008_7467], R(10)); // TIOCSWINSZ
    asm.jump(out);
    asm.bind(get);
    ioctl(rt, asm, R(0), [0x5413, 0x4008_7468], R(10)); // TIOCGWINSZ
    asm.bind(out);
    asm.add_imm(SP, SP, 16);
}

/// `x9` = what was at this place of the state, where `new` is now.
fn exchange(rt: &Runtime, asm: &mut Asm, at: u64, new: u8) {
    let again = asm.label();
    rt.state(asm, 10, at);
    asm.bind(again);
    asm.put(a64::load_exclusive(true, Order::Both, 9, 10));
    asm.put(a64::store_exclusive(true, Order::Both, 11, new, 10));
    asm.jump_not_zero(11, again);
}

/// `Hold`: `x0` = the terminal, `x1` = [`hold`], `x2` and `x3` = the text and its length, `x4` = where it is written. `release` is the
/// label of [`emit_release`].
pub(crate) fn emit_hold(rt: &mut Runtime, asm: &mut Asm, release: Label) {
    let linux = rt.linux();
    /// `struct termios` as it was, as this program has it, and as it is at the end: 36 bytes on Linux, 72 on macOS.
    const WAS: i64 = 32;
    const NEW: i64 = 112;
    const NOW: i64 = 192;
    const PIPES: i64 = 16;
    const ALL: i64 = 272;
    const OLD: i64 = 280;
    const KEPT: i64 = 288;
    const TEXT: i64 = KEPT + 64;
    const FRAME: i64 = TEXT + HOLD_TEXT;
    let size: i64 = if linux { 36 } else { 72 };
    let [file, mode, from, length, to, come, waiter]: [u8; 7] = [19, 20, 21, 22, 23, 24, 25];
    let [out, bad, busy, free, child, failed] = std::array::from_fn(|_| asm.label());
    asm.add_imm(SP, SP, -FRAME);
    (0..4).for_each(|k| keep(asm, 19 + 2 * k, 20 + 2 * k, KEPT + 16 * i64::from(k)));
    for (r, operand) in [(file, 0), (mode, 1), (from, 2), (length, 3), (to, 4)] {
        asm.put(mov(r, operand));
    }
    for handle in [file, to] {
        asm.put(a64::cmp_imm(handle, 3));
        asm.jump_if(Cc::Lo, bad);
    }
    asm.put(a64::cmp_imm(length, HOLD_TEXT as u64));
    asm.jump_if(Cc::Hi, bad);
    asm.put(a64::cmp_imm(mode, hold::SILENT as u64));
    asm.jump_if(Cc::Hi, bad);
    // One terminal at a time.
    let take = asm.label();
    rt.state(asm, 10, WAITER);
    asm.mov_imm(9, -1);
    asm.bind(take);
    asm.put(a64::load_exclusive(true, Order::Both, 12, 10));
    asm.jump_not_zero(12, busy);
    asm.put(a64::store_exclusive(true, Order::Both, 11, 9, 10));
    asm.jump_not_zero(11, take);
    attributes(rt, asm, R(file), false, WAS);
    asm.jump_not_zero(0, free);
    if !linux && !rt.is_library() && rt.memory_at().is_none() {
        let_go_on_signals(rt, asm, PIPES, release);
    }
    pipe(rt, asm, PIPES, free);
    // No signal ends the child before it is out of the way.
    asm.mov_imm(9, -1);
    asm.put(store(Mem::X, 9, SP, ALL));
    mask(rt, asm, ALL, Some(OLD));
    fork(rt, asm);
    asm.jump_zero(0, child);
    asm.put(mov(waiter, 0));
    mask(rt, asm, OLD, None);
    call(rt, asm, 57, "_close", &[W(PIPES)]);
    asm.jump_bit(true, waiter, 63, failed);
    rt.state(asm, 9, WAITER);
    asm.put(a64::store_release(true, waiter, 9));
    for k in 0..5 {
        back(asm, 9, 10, WAS + 16 * k);
        keep(asm, 9, 10, NEW + 16 * k);
    }
    let [raw, set, send, fine] = std::array::from_fn(|_| asm.label());
    asm.jump_zero(mode, send);
    asm.put(a64::cmp_imm(mode, hold::RAW as u64));
    asm.jump_if(Cc::Eq, raw);
    // ECHO, in the flags of the line, is 8 on both.
    let local = NEW + if linux { 12 } else { 24 };
    clear(asm, local, 0o10, linux);
    asm.jump(set);
    asm.bind(raw);
    if linux {
        clear(asm, NEW, 0o1 | 0o2 | 0o10 | 0o40 | 0o100 | 0o200 | 0o400 | 0o2000, true); // IGNBRK .. ICRNL, IXON
        clear(asm, NEW + 4, 1, true); // OPOST
        clear(asm, NEW + 8, 0o60 | 0o400, true); // CSIZE, PARENB
        asm.put(load(Mem::W, 9, SP, NEW + 8));
        asm.put(a64::logic_imm(a64::Logic::Orr, 9, 9, 0o60)); // CS8
        asm.put(store(Mem::W, 9, SP, NEW + 8));
        clear(asm, local, 0o1 | 0o2 | 0o10 | 0o100 | 0o100_000, true); // ISIG, ICANON, ECHO, ECHONL, IEXTEN
        asm.mov_imm(9, 0x100); // VTIME = 0, VMIN = 1
        asm.put(store(Mem::H, 9, SP, NEW + 22));
    } else {
        asm.add_imm(0, SP, NEW);
        rt.function(asm, "_cfmakeraw");
        asm.mov_imm(9, 1); // VMIN = 1, VTIME = 0
        asm.put(store(Mem::H, 9, SP, NEW + 32 + 16));
    }
    asm.bind(set);
    attributes(rt, asm, R(file), true, NEW);
    asm.put(mov(mode, 0));
    attributes(rt, asm, R(file), false, NEW); // what the system made of it
    asm.bind(send);
    // Into an empty pipe that nobody else has: all at once.
    call(rt, asm, 64, "_write", &[W(PIPES + 4), A(NEW), N(size)]);
    // From here on `Release` works. Before, one of another thread would have the process end that this terminal needs.
    asm.put(load(Mem::W, 10, SP, PIPES + 4));
    asm.add_imm(10, 10, 1);
    rt.state(asm, 9, PIPE);
    asm.put(a64::store_release(true, 10, 9));
    asm.jump_bit(false, mode, 63, fine);
    asm.call(release);
    asm.put(mov(0, mode));
    asm.jump(out);
    asm.bind(fine);
    asm.mov_imm(0, 0);
    asm.jump(out);
    // No process.
    asm.bind(failed);
    call(rt, asm, 57, "_close", &[W(PIPES + 4)]);
    asm.put(mov(0, waiter));
    asm.bind(free);
    rt.state(asm, 9, WAITER);
    asm.put(a64::store_release(true, ZR, 9));
    asm.jump(out);
    asm.bind(busy);
    asm.mov_imm(0, -EBUSY);
    asm.jump(out);
    asm.bind(bad);
    asm.mov_imm(0, -EINVAL);
    asm.bind(out);
    (0..4).for_each(|k| back(asm, 19 + 2 * k, 20 + 2 * k, KEPT + 16 * i64::from(k)));
    asm.add_imm(SP, SP, FRAME);
    let after = asm.label();
    asm.jump(after);

    asm.bind(child);
    let [copy, copied, wait, over, restore, same, end_] = std::array::from_fn(|_| asm.label());
    if linux {
        call(rt, asm, 157, "", &[]); // setsid
    } else {
        // It stays in the session, as `/dev/tty` is the terminal of whoever uses it there. A process in the background may set the
        // terminal and write to it if `SIGTTOU` waits, as all signals do here.
        call(rt, asm, 0, "_setpgid", &[N(0), N(0)]);
    }
    // The files of the caller have numbers from 3 on, so none is lost here.
    dup(rt, asm, W(PIPES), 1);
    dup(rt, asm, R(to), 2);
    dup(rt, asm, R(file), 0);
    call(rt, asm, 57, "_close", &[W(PIPES + 4)]);
    every_file(rt, asm, 0, come, TEXT, |rt, asm| call(rt, asm, 57, "_close", &[R(come)]));
    asm.mov_imm(9, 0);
    asm.add_imm(10, SP, TEXT);
    asm.bind(copy);
    asm.put(a64::cmp(9, length));
    asm.jump_if(Cc::Hs, copied);
    asm.put(access_at(true, Mem::B, 11, from, 9, false));
    asm.put(access_at(false, Mem::B, 11, 10, 9, false));
    asm.add_imm(9, 9, 1);
    asm.jump(copy);
    asm.bind(copied);
    match rt.memory_at() {
        // All of it: a page that nobody may touch costs nothing.
        Some((start, size)) => {
            asm.mov_imm(0, start);
            asm.mov_imm(1, size);
        }
        None => {
            asm.put(load(Mem::X, 1, MEMORY, COMMITTED));
            asm.put(mov(0, MEMORY));
        }
    }
    call(rt, asm, 215, "_munmap", &[]);
    asm.mov_imm(come, 0);
    asm.bind(wait);
    asm.add_imm(1, SP, NEW);
    asm.put(a64::add(1, 1, come));
    asm.mov_imm(2, size);
    asm.put(a64::addsub(true, true, 2, 2, come, Shift::Lsl, 0));
    asm.jump_if(Cc::Ne, over);
    // All has come: what is read now is the end.
    asm.add_imm(1, SP, NOW);
    asm.mov_imm(2, 1);
    asm.bind(over);
    asm.mov_imm(0, 1);
    call(rt, asm, 63, "_read", &[]);
    asm.put(addsub_imm(false, true, ZR, 0, EINTR));
    asm.jump_if(Cc::Eq, wait);
    asm.put(a64::cmp_imm(0, 0));
    asm.jump_if(Cc::Le, restore);
    asm.put(a64::add(come, come, 0));
    asm.jump(wait);
    asm.bind(restore);
    // There may be no room now: up to five seconds. A write that waits for it would keep the terminal as it is, so it is asked first
    // each time, and one byte always has room then.
    let [again, full, written] = std::array::from_fn(|_| asm.label());
    let [sent, tries] = [from, to];
    asm.mov_imm(sent, 0);
    asm.mov_imm(tries, 50);
    asm.bind(again);
    asm.put(a64::cmp(sent, length));
    asm.jump_if(Cc::Eq, written);
    asm.mov_imm(9, 2 | 4 << 32); // { 2, POLLOUT }
    asm.put(store(Mem::X, 9, SP, PIPES));
    if linux {
        asm.mov_imm(9, 100_000_000); // ns
        keep(asm, ZR, 9, NOW);
        call(rt, asm, 73, "", &[A(PIPES), N(1), A(NOW), N(0)]); // ppoll
    } else {
        call(rt, asm, 0, "_poll", &[A(PIPES), N(1), N(100)]);
    }
    asm.jump_zero(0, full);
    asm.add_imm(1, SP, TEXT);
    asm.put(a64::add(1, 1, sent));
    asm.mov_imm(0, 2);
    asm.mov_imm(2, 1);
    call(rt, asm, 64, "_write", &[]);
    asm.put(addsub_imm(false, true, ZR, 0, EINTR));
    asm.jump_if(Cc::Eq, again);
    asm.put(addsub_imm(false, true, ZR, 0, EAGAIN));
    asm.jump_if(Cc::Eq, full);
    asm.put(a64::cmp_imm(0, 0));
    asm.jump_if(Cc::Le, written);
    asm.put(a64::add(sent, sent, 0));
    asm.jump(again);
    asm.bind(full);
    asm.add_imm(tries, tries, -1);
    asm.jump_not_zero(tries, again);
    asm.bind(written);
    // It ended before it sent anything: then nobody else can have set the terminal.
    asm.put(a64::cmp_imm(come, size as u64));
    asm.jump_if(Cc::Ne, same);
    attributes(rt, asm, N(0), false, NOW);
    for at in (0..size).step_by(4) {
        asm.put(load(Mem::W, 9, SP, NOW + at));
        asm.put(load(Mem::W, 10, SP, NEW + at));
        if !linux && at == 24 {
            // PENDIN, which an editor of lines leaves: the system takes it away when somebody reads.
            asm.mov_imm(11, 0x2000_0000);
            for r in [9, 10] {
                asm.put(a64::logic(a64::Logic::And, true, r, r, 11, Shift::Lsl, 0));
                // bic
            }
        }
        asm.put(a64::cmp(9, 10));
        asm.jump_if(Cc::Ne, end_);
    }
    asm.bind(same);
    attributes(rt, asm, N(0), true, WAS);
    asm.bind(end_);
    end(rt, asm, 0);
    asm.bind(after);
}

/// macOS takes the terminal away from everybody when the process that leads its session ends, and then nothing can be restored
/// afterwards. So the signals that end programs in a terminal first let go of it, and then end the program as before; if it
/// ignores one or waits for it itself, that stays so. The 16 bytes at `room` are free. (`x86mac::let_go_on_signals` is the same.)
fn let_go_on_signals(rt: &mut Runtime, asm: &mut Asm, room: i64, release: Label) {
    let (handler, after) = (asm.label(), asm.label());
    for signal in SIGNALS {
        let other = asm.label();
        call(rt, asm, 0, "_sigaction", &[N(signal), N(0), A(room)]);
        asm.put(load(Mem::X, 9, SP, room));
        asm.jump_not_zero(9, other);
        // { handler, no signals (32 bits), SA_ONSTACK | SA_RESETHAND (32 bits) }
        asm.address(9, handler);
        asm.mov_imm(10, 5 << 32);
        keep(asm, 9, 10, room);
        call(rt, asm, 0, "_sigaction", &[N(signal), A(room), N(0)]);
        asm.bind(other);
    }
    asm.jump(after);
    asm.bind(handler);
    asm.put(pair(false, 19, a64::LR, SP, -16, Step::Before));
    asm.put(mov(19, 0));
    asm.call(release);
    asm.put(mov(0, 19));
    // It waits until the handler returns.
    rt.function(asm, "_raise");
    asm.put(pair(true, 19, a64::LR, SP, 16, Step::After));
    asm.put(a64::RET);
    asm.bind(after);
}

/// Reads how the terminal `file` reads into the place `at`, or sets it so.
fn attributes(rt: &mut Runtime, asm: &mut Asm, file: To, set: bool, at: i64) {
    match (rt.linux(), set) {
        (true, false) => call(rt, asm, 29, "", &[file, N(0x5401), A(at)]), // TCGETS
        (true, true) => call(rt, asm, 29, "", &[file, N(0x5402), A(at)]),  // TCSETS
        (false, false) => call(rt, asm, 0, "_tcgetattr", &[file, A(at)]),
        (false, true) => call(rt, asm, 0, "_tcsetattr", &[file, N(0), A(at)]), // TCSANOW
    }
}

/// Takes these bits out of the word of 32 bits at `sp + at`, or of 64 if it is not `half`.
fn clear(asm: &mut Asm, at: i64, bits: u64, half: bool) {
    let m = if half { Mem::W } else { Mem::X };
    asm.put(load(m, 9, SP, at));
    asm.mov_imm(10, bits as i64);
    asm.put(a64::logic(a64::Logic::And, true, 9, 9, 10, Shift::Lsl, 0)); // bic
    asm.put(store(m, 9, SP, at));
}

/// `Release`, a routine of its own: closes the pipe and waits until the process has done its work. Destroys what a call may.
pub(crate) fn emit_release(rt: &mut Runtime, asm: &mut Asm) {
    let none = asm.label();
    asm.put(pair(false, a64::LR, ZR, SP, -16, Step::Before));
    exchange(rt, asm, PIPE, ZR);
    asm.jump_zero(9, none);
    asm.add_imm(0, 9, -1);
    call(rt, asm, 57, "_close", &[]);
    reap(rt, asm, |rt, asm| {
        rt.state(asm, 9, WAITER);
        asm.put(load(Mem::X, 0, 9, 0));
    });
    rt.state(asm, 9, WAITER);
    asm.put(a64::store_release(true, ZR, 9));
    asm.bind(none);
    asm.mov_imm(0, 0);
    asm.put(pair(true, a64::LR, ZR, SP, 16, Step::After));
    asm.put(a64::RET);
}
