//! What can be said of the runtime for FreeBSD without a FreeBSD. `ci/freebsd.py` runs programs on one, and `ci/freebsd_constants.py` compares the
//! numbers with the headers.

use super::*;

/// A program that has begun, with all of `system.rt` that `has` leaves in it.
fn begun(has: lang::Has) -> Asm {
    let mut asm = Asm::default();
    start(&mut asm, &Uses::default(), Settings { most_memory: None });
    let module = Module::read(text(), has);
    let names = module.names();
    used(&mut asm).names = names.iter().cloned().chain(OWN.map(String::from)).collect();
    let first = asm.labels(names.len() + OWN.len());
    used(&mut asm).first = first;
    used(&mut asm).module = Some(module);
    names.iter().filter(|n| n.starts_with("sys_")).for_each(|n| request(&mut asm, n));
    asm
}

/// Every operation that is a call of the system is in `system.rt`.
#[test]
fn no_operation_is_forgotten() {
    let names = Module::read(text(), lang::Has::ALL).names();
    for row in vow_ir::SYS_TABLE.iter().filter(|r| r.op < SysOp::Processor) {
        assert!(names.contains(&format!("sys_{:?}", row.op).to_lowercase()), "{:?}", row.op);
    }
}

/// Everything can be translated, none of it goes round in a circle, and what it takes of a stack has a bound.
#[test]
fn all_of_the_runtime_translates() {
    for has in [lang::Has::NOTHING, lang::Has::ALL] {
        let mut asm = begun(has);
        for name in ["say", "pause", "map", "protect", "terminal", "quit", "park", "wake", "launch", "signal_stack", "stack_limit"] {
            request(&mut asm, name);
        }
        routines(&mut asm);
        let needs = needs(&asm);
        // Renaming goes the deepest: several paths are on the stack at once.
        assert!((4 << 10..64 << 10).contains(&needs), "{needs}");
        // The state fits between its beginning and what else is in front of the memory.
        let (at, bytes) = segment(&asm);
        assert_eq!(at + bytes, HEAP as u64);
    }
}

/// These run while a lock of the runtime is held, after [`probe`] has made sure of so much of the stack. A fault there would wait for that lock.
#[test]
fn what_runs_with_a_lock_takes_little() {
    let mut asm = begun(lang::Has::ALL);
    let locked = ["say", "pause", "park", "wake", "terminal"];
    locked.iter().for_each(|n| request(&mut asm, n));
    routines(&mut asm);
    let frames = &used(&mut asm).frames;
    for name in locked {
        let takes = BRIDGE + lang::deepest(frames, name, &mut BTreeMap::new());
        assert!(takes < PROBE as u64, "{name}: {takes}");
    }
}

/// The numbers of Linux mean something else here, so nothing but `kernel` and `system.rt` may enter the system.
#[test]
#[should_panic(expected = "a `syscall`")]
fn a_program_has_no_system_call_of_linux() {
    let mut asm = Asm::default();
    start(&mut asm, &Uses::default(), Settings { most_memory: None });
    asm.bytes(&x86rt::SYSCALL);
}

#[test]
#[should_panic(expected = "system call 202 has no counterpart on FreeBSD")]
fn an_unknown_number_is_refused() {
    let mut asm = Asm::default();
    start(&mut asm, &Uses::default(), Settings { most_memory: None });
    kernel(&mut asm, 202);
}

/// `system.rt` repeats these.
#[test]
fn the_runtime_and_this_module_agree() {
    let constant = |name: &str| {
        let line = text().lines().find_map(|l| l.strip_prefix(&format!("const {name} = "))).expect("it is there");
        let value = line.trim_end_matches(';');
        value.strip_prefix("0x").map_or_else(|| value.parse(), |v| u64::from_str_radix(v, 16)).expect("a number")
    };
    assert_eq!(constant("OUR_ERRORS"), ERRORS.len() as u64);
    assert_eq!(constant("OUR_HEAP"), HEAP as u64);
}

/// The file says for whom it is in both places where the kernel looks, and no page can be written and executed.
#[test]
fn the_file_is_one_for_freebsd() {
    let file = elf::executable(&[0xC3], (0x1FFC_0000, 0x4_0000));
    assert_eq!((&file[..4], file[7]), (&b"\x7fELF"[..], 9));
    let long = |at: usize| u64::from_le_bytes(file[at..at + 8].try_into().expect("eight bytes"));
    let word = |at: usize| u32::from_le_bytes(file[at..at + 4].try_into().expect("four bytes"));
    let entry = long(24);
    assert_eq!((entry, file[(entry - crate::x86::BASE) as usize]), (elf::ORIGIN, 0xC3));
    let segments: Vec<usize> = (0..usize::from(file[56])).map(|k| 64 + 56 * k).collect();
    assert!(segments.iter().all(|s| word(s + 4) & 3 != 3), "a segment can be written and executed");
    let note = segments.iter().find(|s| word(**s) == 4).expect("a note");
    let at = long(note + 8) as usize;
    assert_eq!((word(at), word(at + 4), word(at + 8), &file[at + 12..at + 20], word(at + 20)), (8, 4, 1, &b"FreeBSD\0"[..], 1_404_000));
}

/// The constants are put in while the text is read, so a second one of the same name would count from there on only, and nobody would see it.
#[test]
fn a_name_that_is_there_twice_is_refused() {
    let first = "kernel { 3 read(file); }\nconst ONE = 1;\nstate two[8];\nfn three() {\n}\n";
    let read = |more: &str| {
        let text = format!("{first}{more}\n");
        std::panic::catch_unwind(|| Module::read(&text, lang::Has::NOTHING)).err().map(|e| *e.downcast::<String>().expect("a text"))
    };
    assert_eq!(read("const FOUR = ONE;"), None);
    for name in ["read", "ONE", "two", "three", "SOCKETS"] {
        for item in
            [format!("const {name} = 1;"), format!("state {name}[8];"), format!("fn {name}() {{ }}"), format!("kernel {{ 4 {name}(); }}")]
        {
            assert_eq!(read(&item), Some(format!("system.rt:6: {name} is there twice")), "{item}");
        }
    }
}
