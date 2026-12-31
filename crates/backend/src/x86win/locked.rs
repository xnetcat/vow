//! The locks of files in `system.rt`, compared with those of `fcntl`, on the rules of `LockFileEx`.

use super::eval::{translated, Machine, Memory};
use super::lang::{Has, Module};
use std::cell::RefCell;

const BYTES: usize = 24;
const ROOM: usize = 1 << 20;

/// A lock that Windows keeps: whose, the first and the last byte, and whether it is a `write` lock.
type Lock = (i64, u64, u64, bool);

/// What Windows does, as its documentation says it: a `write` lock needs bytes without any lock, a `read` lock bytes without a `write` lock of
/// somebody else, and a lock goes with exactly the bytes with which it came, of two the `write` lock first.
fn windows(locks: &RefCell<Vec<Lock>>, last_error: &mut i64, heap: &mut i64, memory: &mut Memory, name: &str, args: &[i64]) -> i64 {
    let range = |low: i64, high: i64, place: i64| {
        let first = u64::from_le_bytes(memory.get(place + 16, 8).try_into().expect("8 bytes"));
        assert_eq!(memory.get(place, 16), [0; 16]);
        assert_eq!(memory.get(place + 24, 8), [0; 8]);
        (first, first + (low as u64 | (high as u64) << 32) - 1)
    };
    let mut locks = locks.borrow_mut();
    match name {
        "GetStdHandle" => -1,
        "GetEnvironmentVariableW" => 0,
        "GetProcessHeap" | "HeapFree" | "AcquireSRWLockExclusive" | "ReleaseSRWLockExclusive" | "CloseHandle" => 1,
        "HeapAlloc" => {
            *heap += (args[2] + 15) & -16;
            *heap - ((args[2] + 15) & -16)
        }
        "GetLastError" => *last_error,
        "LockFileEx" => {
            assert!(args[1] & 1 == 1 && args[2] == 0, "it must not wait");
            let (strong, (first, last)) = (args[1] & 2 != 0, range(args[3], args[4], args[5]));
            let busy = locks.iter().any(|l| l.1 <= last && first <= l.2 && (strong || l.3 && l.0 != args[0]));
            if busy {
                *last_error = 33;
                return 0;
            }
            locks.push((args[0], first, last, strong));
            1
        }
        "UnlockFileEx" => {
            let (first, last) = range(args[2], args[3], args[4]);
            let mine = |strong| locks.iter().position(|l| *l == (args[0], first, last, strong));
            let found = mine(true).or_else(|| mine(false)).expect("a lock to give back");
            locks.remove(found);
            1
        }
        other => panic!("{other} is not asked for"),
    }
}

/// A machine with memory for `HeapAlloc`, and where it is.
fn machine<'a>(module: &'a Module, mut windows: impl FnMut(&mut i64, &mut Memory, &str, &[i64]) -> i64 + 'a) -> (Machine<'a>, i64) {
    let mut first = Machine::new(module, |_, _, _| 0);
    let start = first.memory.put(&vec![0; ROOM]);
    drop(first);
    let mut heap = start + 0x1000;
    let mut m = Machine::new(module, move |memory, name, args| windows(&mut heap, memory, name, args));
    assert_eq!(m.memory.put(&vec![0; ROOM]), start);
    (m, start)
}

/// `F_OFD_SETLK` or `F_OFD_GETLK`: the result, and the kind that is there afterwards.
fn ask(m: &mut Machine, room: i64, find: bool, number: i64, kind: u16, first: i64, count: i64) -> (i64, u16) {
    let lock = [i64::from(kind), first, count, 0].map(i64::to_le_bytes).concat();
    m.memory.set(room, &lock);
    let r = if find { m.call("sys_findlock", &[number, 36, room]) } else { m.call("sys_lock", &[number, 37, room]) };
    (r, m.memory.units(room, 1)[0])
}

const READ: u16 = 0;
const WRITE: u16 = 1;
const NONE: u16 = 2;

/// Random locks of two files, on every byte what `fcntl` says. The last of the bytes stands for all behind it.
#[test]
fn the_locks_of_linux() {
    let module = Module::read(super::text(), Has::ALL);
    let (mut refused, mut busy, mut fine) = (0, 0, 0);
    for seed in 1..400_u64 {
        let locks = RefCell::new(Vec::new());
        let mut error = 0;
        let (mut m, room) = machine(&module, |heap, memory, name, args| windows(&locks, &mut error, heap, memory, name, args));
        let numbers = [70, 80].map(|handle| m.call("number_for", &[handle, 1, 2, 0, 0]));
        let mut have = [[NONE; BYTES]; 2];
        let mut state = seed;
        let mut below = |n: u64| {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) % n
        };
        for step in 0..60 {
            let (who, find, first) = (below(2) as usize, below(4) == 0, below(BYTES as u64 - 4) as usize);
            let kind = [READ, WRITE, WRITE, NONE][below(if find { 3 } else { 4 }) as usize];
            let count = [0, 1, 2, 3, 4, 9][below(6) as usize];
            let end = if count == 0 { BYTES } else { (first + count).min(BYTES - 1) };
            let count = if count == 0 { 0 } else { (end - first) as i64 };
            let asked = first..end;
            let what = format!("seed {seed}, step {step}: {who} {find} {kind} {asked:?} with {have:?}");
            let theirs = have[1 - who][asked.clone()].iter().copied().filter(|k| *k != NONE && (kind == WRITE || *k == WRITE)).max();
            let (r, there) = ask(&mut m, room, find, numbers[who], kind, first as i64, count);
            if find {
                if kind == WRITE && have[who][asked.clone()].contains(&READ) {
                    // What comes first is said.
                    assert!(r == -38 || r == 0 && there != NONE && theirs.is_some(), "{what}: {r}");
                } else {
                    assert!(r == 0 && (there == NONE) == theirs.is_none(), "{what}: {r} {there}");
                }
            } else {
                let own = have[who];
                let cuts = |a: usize, b: usize| a > 0 && b < BYTES && own[a - 1..=b] == [WRITE; 2];
                if kind != WRITE && (cuts(first, first) || end < BYTES && cuts(end, end)) {
                    // Two locks may lie side by side.
                    refused += i32::from(r == -38);
                } else {
                    assert_ne!(r, -38, "{what}");
                }
                if r != -38 {
                    assert_eq!(r, if kind != NONE && theirs.is_some() { -11 } else { 0 }, "{what}");
                }
                if r == 0 {
                    have[who][asked].fill(kind);
                    fine += 1;
                }
                busy += i32::from(r == -11);
            }
            for (who, handle) in [70, 80].into_iter().enumerate() {
                for (byte, want) in have[who].iter().enumerate() {
                    let byte = byte as u64;
                    let mine = locks.borrow().iter().filter(|l| l.0 == handle && l.1 <= byte && byte <= l.2).map(|l| u16::from(l.3)).max();
                    assert_eq!(mine.unwrap_or(NONE), *want, "{what}: {r}, byte {byte} of {who}: {:?}", locks.borrow());
                }
            }
        }
        // They end with the last number of the file, and those of the other one stay.
        let other = m.call("sys_dup", &[numbers[0], 0, 0]);
        let before = locks.borrow().len();
        assert_eq!(m.call("sys_close", &[numbers[0]]), 0);
        assert_eq!(locks.borrow().len(), before);
        assert_eq!(m.call("sys_close", &[other]), 0);
        assert!(locks.borrow().iter().all(|l| l.0 == 80));
        assert_eq!(m.call("sys_close", &[numbers[1]]), 0);
        assert!(locks.borrow().is_empty());
    }
    assert!(refused > 100 && busy > 1000 && fine > 5000, "{refused} {busy} {fine}");
}

/// Between a `read` lock that is given back and the `write` lock that shall take its place, another program may be faster. Then nothing is left,
/// and nobody hears that he still has the lock.
#[test]
fn a_lock_that_is_lost() {
    let module = Module::read(super::text(), Has::ALL);
    let locks = RefCell::new(Vec::new());
    let mut error = 0;
    let (mut m, room) = machine(&module, |heap, memory, name, args| {
        let r = windows(&locks, &mut error, heap, memory, name, args);
        if name == "UnlockFileEx" && locks.borrow().is_empty() {
            locks.borrow_mut().push((99, 5, 5, true));
        }
        r
    });
    let number = m.call("number_for", &[70, 1, 2, 0, 0]);
    assert_eq!(ask(&mut m, room, false, number, READ, 0, 10).0, 0);
    assert_eq!(ask(&mut m, room, false, number, WRITE, 0, 10).0, -37);
    assert_eq!(*locks.borrow(), [(99, 5, 5, true)]);
    locks.borrow_mut().clear();
    assert_eq!(ask(&mut m, room, false, number, WRITE, 0, 10).0, 0);
}

#[test]
fn locks_that_are_none() {
    let module = Module::read(super::text(), Has::ALL);
    let locks = RefCell::new(Vec::new());
    let mut error = 0;
    let (mut m, room) = machine(&module, |heap, memory, name, args| windows(&locks, &mut error, heap, memory, name, args));
    let [reads, writes, both, pipe] = [(0, 1), (1, 1), (2, 1), (2, 3)].map(|(flags, kind)| m.call("number_for", &[70, kind, flags, 0, 0]));
    let mut set = |number, kind, first, count| ask(&mut m, room, false, number, kind, first, count).0;
    assert_eq!([set(reads, READ, 0, 1), set(reads, WRITE, 1, 1), set(writes, READ, 1, 1), set(writes, WRITE, 1, 1)], [0, -9, -9, 0]);
    assert_eq!([set(pipe, READ, 0, 1), set(99, READ, 0, 1), set(both, 3, 0, 1)], [-9, -9, -22]);
    for (first, count, want) in [
        (-1, 1, -22),
        (i64::MIN, 1, -22),
        (0, -1, -22),
        (5, -6, -22),
        (5, i64::MIN, -22),
        (i64::MAX, 1, 0),
        (i64::MAX, 2, -75),
        (3, i64::MAX, -75),
        (i64::MAX, 0, 0),
        (12, -2, 0),
    ] {
        assert_eq!(set(both, READ, first, count), want, "{first} {count}");
    }
    assert!(locks.borrow().contains(&(70, 10, 11, false)));
}

/// The tests above, with the translation to ARM64.
pub(super) fn on_arm64() {
    let all: &[fn()] = &[the_locks_of_linux, a_lock_that_is_lost, locks_that_are_none];
    all.iter().for_each(translated);
}
