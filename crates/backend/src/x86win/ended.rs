//! How `system.rt` ends a group of programs: who hears a Ctrl-Break, and who is ended because it could not hear one.

use super::eval::{translated, Machine, Memory};
use super::lang::{Has, Module};

const JOB: i64 = 70;
const ROOM: usize = 1 << 16;

/// A program of the group.
#[derive(Clone, Copy)]
struct Program {
    /// Whether it is at the console of the program that asks.
    console: bool,
    /// The block that a process has about itself: whether something is loaded, and the flags.
    block: Option<(bool, u32)>,
    /// The second one of a program with 32 bits.
    small: Option<(bool, u32)>,
}

/// Flags of programs that run, as Windows 11 has them.
const RUNS: Program = Program { console: true, block: Some((true, 5)), small: None };
const BEGINS: Program = Program { block: Some((true, 3)), ..RUNS };

/// What `end_child` does with a group of these programs, whose first one has the number 4 and the others 8, 12, ..: what it calls, and its result.
fn asked(programs: &[Program], signal: i64) -> (Vec<String>, i64) {
    let module = Module::read(super::text(), Has::ALL);
    let mut first = Machine::new(&module, |_, _, _| 0);
    let mut heap = first.memory.put(&vec![0; ROOM]);
    drop(first);
    let (mut done, mut more) = (Vec::new(), false);
    let r = {
        let (done, more) = (&mut done, &mut more);
        let windows = move |memory: &mut Memory, name: &str, args: &[i64]| {
            let one = |handle: i64| programs[(handle - 1000) as usize / 4 - 1];
            match name {
                "GetProcessHeap" | "HeapFree" | "CloseHandle" => 1,
                "HeapAlloc" => {
                    heap += (args[2] + 15) & -16;
                    heap - ((args[2] + 15) & -16)
                }
                "GetLastError" => 234 * i64::from(*more),
                "GetConsoleProcessList" => {
                    let here: Vec<usize> = (0..programs.len()).filter(|k| programs[*k].console).collect();
                    if here.len() <= args[1] as usize {
                        here.iter().zip(0..).for_each(|(k, at)| memory.set(args[0] + 4 * at, &(4 * (*k as u32 + 1)).to_le_bytes()));
                    }
                    here.len() as i64
                }
                "QueryInformationJobObject" => {
                    assert_eq!(args[..2], [JOB, 3]);
                    let n = programs.len().min((args[3] as usize - 8) / 8);
                    memory.set(args[2], &(programs.len() as u32).to_le_bytes());
                    memory.set(args[2] + 4, &(n as u32).to_le_bytes());
                    (0..n as i64).for_each(|k| memory.set(args[2] + 8 + 8 * k, &(4 * (k + 1)).to_le_bytes()));
                    *more = n < programs.len();
                    i64::from(!*more)
                }
                "OpenProcess" => 1000 + args[2],
                "IsProcessInJob" => {
                    memory.set(args[2], &1_u32.to_le_bytes());
                    1
                }
                // The address of a block is the handle, and one more for the small one.
                "NtQueryInformationProcess" => {
                    let (at, value) = match args[1] {
                        0 => (8, args[0] << 8),
                        26 => (0, one(args[0]).small.map_or(0, |_| args[0] << 8 | 1)),
                        other => panic!("{other} about a process"),
                    };
                    memory.set(args[2] + at, &value.to_le_bytes());
                    0
                }
                "ReadProcessMemory" => {
                    let small = args[1] & 1 == 1;
                    let p = one(args[1] >> 8);
                    let Some((loaded, flags)) = (if small { p.small } else { p.block }) else { return 0 };
                    let (at, flags_at) = if small { (0xC, 0x28) } else { (0x18, 0x50) };
                    let mut block = [0xAA; 96];
                    block[at..at + if small { 4 } else { 8 }].fill(0);
                    block[at + 1] = u8::from(loaded);
                    block[flags_at..flags_at + 4].copy_from_slice(&flags.to_le_bytes());
                    memory.set(args[2], &block);
                    1
                }
                "TerminateProcess" | "TerminateJobObject" => {
                    assert_eq!(args[1], 128 + signal);
                    done.push(if name == "TerminateProcess" { format!("end {}", args[0] - 1000) } else { "end all".into() });
                    1
                }
                "GenerateConsoleCtrlEvent" => {
                    assert_eq!(args[..2], [1, 4]);
                    done.push("ask".into());
                    1
                }
                other => panic!("{other} is not asked for"),
            }
        };
        let mut m = Machine::new(&module, windows);
        m.memory.put(&vec![0; ROOM]);
        let child = m.memory.put(&[0; 40]);
        m.memory.set(child, &1004_i64.to_le_bytes());
        m.memory.set(child + 8, &JOB.to_le_bytes());
        m.memory.set(child + 16, &4_u32.to_le_bytes());
        m.call("end_child", &[child, 1, signal])
    };
    (done, r)
}

/// A request reaches only programs that have begun. One that Windows is still loading would not hear it and run on, so it is ended.
#[test]
fn a_program_that_has_not_begun_is_ended() {
    let says = |programs: &[Program]| {
        let (done, r) = asked(programs, 15);
        assert_eq!(r, 0);
        done.join(", ")
    };
    assert_eq!(says(&[RUNS]), "ask");
    assert_eq!(says(&[BEGINS]), "end 4, ask");
    // Nothing is loaded yet, and the flag is not there either.
    assert_eq!(says(&[Program { block: Some((false, 1)), ..RUNS }]), "end 4, ask");
    // The others of the group hear it.
    assert_eq!(says(&[RUNS, BEGINS, RUNS, Program { console: false, ..BEGINS }]), "end 8, end 16, ask");
    // Of a program with 32 bits both blocks count.
    let small = |block, small| Program { block: Some((true, block)), small: Some((true, small)), ..RUNS };
    assert_eq!(says(&[small(5, 5)]), "ask");
    assert_eq!(says(&[small(5, 3)]), "end 4, ask");
    assert_eq!(says(&[small(3, 0)]), "end 4, ask");
    // It ends just now.
    assert_eq!(says(&[Program { block: None, ..RUNS }]), "ask");
    // Nobody hears anything.
    assert_eq!(says(&[Program { console: false, ..RUNS }]), "end all");
    // More than there is room for at first.
    let mut many = [RUNS; 150];
    many[149] = BEGINS;
    assert_eq!(says(&many), "end 600, ask");
    assert_eq!(asked(&[BEGINS], 9), (vec!["end all".to_string()], 0));
}

pub(super) fn on_arm64() {
    translated(a_program_that_has_not_begun_is_ended);
}
