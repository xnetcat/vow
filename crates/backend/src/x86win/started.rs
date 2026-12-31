//! What `system.rt` writes for a program that it starts, read again by the rules of the reader: the C library of Windows, and `cmd.exe`.

use super::eval::{le, translated, Machine, Memory};
use super::lang::{Has, Module};
use std::cmp::Ordering;

const ROOM: usize = 1 << 20;

/// A small part of Windows: memory from `heap` on, a directory, and the variable `SystemRoot`.
fn windows(memory: &mut Memory, heap: &mut (i64, i64), here: &str, name: &str, args: &[i64]) -> i64 {
    let mut say = |at: i64, text: &str| {
        let units: Vec<u16> = text.encode_utf16().chain([0]).collect();
        memory.set(at, &le(&units));
        units.len() as i64 - 1
    };
    match name {
        "GetProcessHeap" | "HeapFree" => 1,
        "HeapAlloc" => {
            let at = heap.0;
            heap.0 = (at + args[2] + 15) & -16;
            assert!(heap.0 <= heap.1, "the memory of the test is used up");
            at
        }
        "GetCurrentDirectoryW" => say(args[1], here),
        "GetSystemDirectoryW" => say(args[0], "C:\\Windows\\system32"),
        "GetEnvironmentVariableW" => say(args[1], "C:\\Windows"),
        "MultiByteToWideChar" => {
            let Ok(text) = std::str::from_utf8(memory.get(args[2], args[3] as usize)) else { return 0 };
            let units: Vec<u16> = text.encode_utf16().collect();
            assert!(units.len() <= args[5] as usize, "no room");
            memory.set(args[4], &le(&units));
            units.len() as i64
        }
        "CompareStringOrdinal" => {
            let text = |memory: &Memory, at: i64, size: i64| {
                let count =
                    if size == -1 { (0..).position(|k| memory.units(at + 2 * k, 1) == [0]).expect("an end") } else { size as usize };
                let text = String::from_utf16_lossy(&memory.units(at, count));
                if args[4] == 0 {
                    text
                } else {
                    text.to_uppercase()
                }
            };
            match text(memory, args[0], args[1]).encode_utf16().cmp(text(memory, args[2], args[3]).encode_utf16()) {
                Ordering::Less => 1,
                Ordering::Equal => 2,
                Ordering::Greater => 3,
            }
        }
        other => panic!("{other} is not asked for"),
    }
}

/// The description of a program without a path, as `vow_ir::SPAWN_WORDS` says.
fn description(args: &[&str], variables: &[&str]) -> Vec<u8> {
    let count = vow_ir::SPAWN_WORDS as usize + args.len() + variables.len() + 2;
    let mut words = vec![count as u64, vow_ir::SPAWN_WORDS as u64 + args.len() as u64 + 1, 8 * count as u64, 0];
    let mut texts = b"x\0".to_vec();
    for list in [args, variables] {
        for text in list {
            words.push((8 * count + texts.len()) as u64);
            texts.extend(text.bytes().chain([0]));
        }
        words.push(0);
    }
    words.iter().flat_map(|w| w.to_le_bytes()).chain(texts).collect()
}

/// What `function` leaves at the start of its room, or its error: called with a description, `room` and the place for a line of
/// `most` units, or with the description alone.
fn call(module: &Module, here: &str, function: &str, d: &[u8], program: &str, most: usize) -> Result<(String, String), i64> {
    let mut heap = (0, 0);
    // The memory for the test comes first, and the frames are above it.
    let mut first = Machine::new(module, |_, _, _| 0);
    let start = first.memory.put(&vec![0; ROOM]);
    drop(first);
    heap.0 = start + ROOM as i64 / 2;
    heap.1 = start + ROOM as i64;
    let mut m = Machine::new(module, move |memory, name, args| windows(memory, &mut heap, here, name, args));
    assert_eq!(m.memory.put(&vec![0; ROOM]), start);
    let (at, room, line, text) = (start, start + 0x10000, start + 0x20000, start + 0x20020);
    m.memory.set(at, d);
    m.memory.set(room, &le(&program.encode_utf16().chain([0]).collect::<Vec<_>>()));
    m.memory.set(line, &[text, text, text + 2 * most as i64].map(i64::to_le_bytes).concat());
    let args = [at, room, line];
    let e = match function {
        "command_line" => m.call(function, &[at, line]),
        _ => m.call(function, &args),
    };
    if e != 0 {
        return Err(e);
    }
    let end = i64::from_le_bytes(m.memory.get(line + 8, 8).try_into().expect("8 bytes"));
    let units = m.memory.units(text, (end - text) as usize / 2);
    assert_eq!(units.iter().position(|u| *u == 0), Some(units.len() - 1), "one 0, at the end");
    let path = m.memory.units(room, 300);
    let path = &path[..path.iter().position(|u| *u == 0).expect("an end")];
    Ok((String::from_utf16(&units[..units.len() - 1]).expect("text"), String::from_utf16(path).expect("text")))
}

/// The arguments that the C library makes of a command line, as Microsoft describes it: `2n` backslashes before a mark are `n`, and one more
/// makes the mark a character; two marks inside of a quoted part are one.
fn split(line: &str) -> Vec<String> {
    let mut rest = line.chars().peekable();
    let mut all = Vec::new();
    // The name of the program goes to the next mark, or to the next space.
    let first: String = if rest.next_if_eq(&'"').is_some() {
        rest.by_ref().take_while(|c| *c != '"').collect()
    } else {
        std::iter::from_fn(|| rest.next_if(|c| *c != ' ')).collect()
    };
    all.push(first);
    loop {
        while rest.next_if(|c| matches!(c, ' ' | '\t')).is_some() {}
        if rest.peek().is_none() {
            return all;
        }
        let (mut word, mut quoted) = (String::new(), false);
        loop {
            let slashes = std::iter::from_fn(|| rest.next_if_eq(&'\\')).count();
            if rest.peek() == Some(&'"') {
                rest.next();
                word.extend(std::iter::repeat_n('\\', slashes / 2));
                if slashes % 2 == 1 || quoted && rest.next_if_eq(&'"').is_some() {
                    word.push('"');
                } else {
                    quoted = !quoted;
                }
                continue;
            }
            word.extend(std::iter::repeat_n('\\', slashes));
            match rest.next_if(|c| quoted || !matches!(c, ' ' | '\t')) {
                Some(c) => word.push(c),
                None => break,
            }
        }
        all.push(word);
    }
}

/// Every text up to four characters of those that mean something to a reader.
fn texts() -> Vec<String> {
    let mut all = vec![String::new()];
    let mut from = 0;
    for _ in 0..4 {
        let to = all.len();
        for k in from..to {
            for c in ['a', ' ', '"', '\\', '&'] {
                all.push(format!("{}{c}", all[k]));
            }
        }
        from = to;
    }
    all.extend(
        ["\t", "a\nb", "a\u{b}b", "%PATH%", "^", "!a!", "ü😀", "a\r", "*", "'x y'", "C:\\Program Files\\x\\", "\u{1}"].map(String::from),
    );
    all
}

#[test]
fn a_program_gets_its_arguments() {
    let module = Module::read(super::text(), Has::ALL);
    let all = texts();
    for some in all.chunks(40) {
        let args: Vec<&str> = std::iter::once("C:/a b/x.exe").chain(some.iter().map(String::as_str)).collect();
        let (line, _) = call(&module, "", "command_line", &description(&args, &[]), "", 32767).expect("a line");
        assert_eq!(split(&line), args, "{line}");
    }
    let line = |args: &[&str], most| call(&module, "", "command_line", &description(args, &[]), "", most).map(|l| l.0);
    // Without quotation marks where none are needed: some programs read their line on their own.
    assert_eq!(line(&["x", "/a:b", "c\\", "d e\\"], 99), Ok("\"x\" /a:b c\\ \"d e\\\\\"".into()));
    assert_eq!(line(&[], 99), Ok(String::new()));
    assert_eq!(line(&["a\"b"], 99), Err(-22));
    // The end takes one more unit.
    assert_eq!((line(&["x", "1234"], 9), line(&["x", "1234"], 8)), (Ok("\"x\" 1234".into()), Err(-7)));
    assert_eq!(line(&["x", &"\"".repeat(40000)], 32767), Err(-7));
}

/// What `cmd /v:OFF /s /c` makes of its line: one command, whose words are the file and its arguments with their marks. `None` if there is anything in it that
/// `cmd` would act upon.
fn read_by_cmd(line: &str) -> Option<Vec<String>> {
    let inside = line.split_once(" /c \"")?.1.strip_suffix('"')?;
    let (mut words, mut quoted) = (vec![String::new()], false);
    for c in inside.chars() {
        match c {
            '%' | '\n' | '\r' => return None,
            '"' => quoted = !quoted,
            '&' | '|' | '<' | '>' | '^' | '(' | ')' | '@' if !quoted => return None,
            ' ' | '\t' | ',' | ';' | '=' if !quoted => {
                words.push(String::new());
                continue;
            }
            _ => {}
        }
        words.last_mut().expect("a word").push(c);
    }
    (!quoted).then_some(words)
}

/// A batch file gets the argument as it is, or is not started. See CVE-2024-24576.
#[test]
fn a_batch_file_gets_no_orders() {
    let module = Module::read(super::text(), Has::ALL);
    let path = "C:\\a b\\x & y.bat";
    let batch = |args: &[&str], path: &str, here: &str| call(&module, here, "batch_line", &description(args, &[]), path, 32767);
    let mut given = 0;
    for text in texts() {
        let refused = text.contains(['"', '%', '\n', '\r']);
        match batch(&["x", &text, "end"], path, "C:\\") {
            Ok((line, program)) => {
                assert!(!refused, "{line}");
                assert!(line.starts_with("\"C:\\Windows\\system32\\cmd.exe\" /e:ON /v:OFF /d /s /c \""), "{line}");
                assert_eq!(program, "C:\\Windows\\system32\\cmd.exe");
                let words = read_by_cmd(&line).unwrap_or_else(|| panic!("an order in {line}"));
                assert_eq!((words.len(), &words[0][..], &words[2][..]), (3, "\"C:\\a b\\x & y.bat\"", "end"), "{line}");
                assert_eq!(words[1].trim_matches('"'), text, "{line}");
                assert!(words[1] == text || words[1] == format!("\"{text}\""), "{line}");
                // And a program that the file hands it to reads the same.
                assert_eq!(split(&format!("x {} end", words[1]))[1..], [&text[..], "end"], "{line}");
                given += 1;
            }
            Err(e) => {
                assert_eq!(e, -22, "{text:?}");
                assert!(refused || text.ends_with('\\'), "{text:?} can be given");
            }
        }
    }
    assert!(given > 200, "{given}");
    assert_eq!(batch(&["x"], "C:\\100%\\x.bat", "C:\\").map(drop), Err(-22));
    assert_eq!(batch(&["x"], "\\\\?\\C:\\x.bat", "C:\\").map(drop), Err(-36));
    // `cmd` would start in the directory of Windows.
    assert_eq!(batch(&["x"], "C:\\x.bat", "\\\\machine\\share").map(drop), Err(-22));
    // It reads no line that is longer.
    let long = |n: usize| batch(&["x", &"a".repeat(n)], "C:\\x.bat", "C:\\").map(|l| l.0.len());
    let most = 8190 - long(1).expect("a line") + 1;
    assert_eq!((long(most), long(most + 1)), (Ok(8190), Err(-7)));
}

#[test]
fn which_files_are_batch_files() {
    let module = Module::read(super::text(), Has::ALL);
    let mut m = Machine::new(&module, |_, name, _| panic!("{name} is not asked for"));
    let at = m.memory.put(&[0; 64]);
    for (name, is) in [
        ("C:\\x.bat", true),
        ("C:\\x.CmD", true),
        ("x.y.bAT", true),
        ("C:\\x.exe", false),
        ("C:\\xbat", false),
        ("C:\\x.bat.exe", false),
        ("bat", false),
        ("", false),
    ] {
        m.memory.set(at, &le(&name.encode_utf16().chain([0]).collect::<Vec<_>>()));
        assert_eq!(m.call("is_batch", &[at]) != 0, is, "{name}");
    }
}

/// Sorted by name without regard to capitals, each name once, the last one counts, and `SystemRoot` is there.
#[test]
fn the_variables_of_a_program() {
    let module = Module::read(super::text(), Has::ALL);
    let variables = |given: &[&str]| -> Result<Vec<String>, i64> {
        let mut heap = (0, 0);
        let mut first = Machine::new(&module, |_, _, _| 0);
        let start = first.memory.put(&vec![0; ROOM]);
        drop(first);
        heap.0 = start + ROOM as i64 / 2;
        heap.1 = start + ROOM as i64;
        let mut m = Machine::new(&module, move |memory, name, args| windows(memory, &mut heap, "", name, args));
        m.memory.put(&vec![0xA5; ROOM]);
        m.memory.set(start, &description(&["x"], given));
        let block = m.call("environment_of", &[start]);
        let e = i64::from_le_bytes(m.memory.get(block, 8).try_into().expect("8 bytes"));
        if e != 0 {
            return Err(e);
        }
        let units = m.memory.units(block + 8, 4000);
        let end = units.windows(2).position(|w| w == [0, 0]).expect("an end");
        Ok(units[..end].split(|u| *u == 0).map(|u| String::from_utf16(u).expect("text")).collect())
    };
    const ROOT: &str = "SystemRoot=C:\\Windows";
    assert_eq!(variables(&[]), Ok(vec![ROOT.into()]));
    assert_eq!(
        variables(&["b=1", "Path=x;y", "a_b=2", "aB=3", "PATH=z", "z=ü=😀", "no", "=C:=C:\\x", "empty="]).expect("variables"),
        ["=C:=C:\\x", "aB=3", "a_b=2", "b=1", "empty=", "PATH=z", ROOT, "z=ü=😀"]
    );
    // The same value in capitals, as `/proc/self/environ` gives it, leaves the name as it was.
    assert_eq!(variables(&["Path=x", "PATH=x", "SYSTEMROOT=C:\\Windows"]).expect("variables"), ["Path=x", ROOT]);
    assert_eq!(variables(&["SYSTEMROOT=D:\\"]).expect("variables"), ["SYSTEMROOT=D:\\"]);
    // A name alone takes the variable away, as Windows compares names, until it is set again.
    assert_eq!(variables(&["a=1", "Ünï_Secret=1", "ÜNÏ_SECRET=1", "z=2", "üNÏ_secret"]).expect("variables"), ["a=1", ROOT, "z=2"]);
    assert_eq!(variables(&["a=1", "b=1", "A", "a=2", "B", "c", "SystemRoot"]).expect("variables"), ["a=2", ROOT]);
}

/// As `wait4` writes it: the numbers of Windows have 32 bits.
#[test]
fn how_a_program_ended() {
    let module = Module::read(super::text(), Has::ALL);
    let mut m = Machine::new(&module, |_, name, _| panic!("{name} is not asked for"));
    let exited = |n: i64| n << 8;
    for (code, signal, want) in [
        (0, 0, exited(0)),
        (1, 0, exited(1)),
        (3010, 0, exited(3010)),
        (0xFF_FFFF, 0, exited(0xFF_FFFF)),
        (0x100_0000, 0, exited(255)),
        (0xFFFF_FFFF, 0, exited(255)),
        (0xC000_0005, 0, 11),
        (0xC000_00FD, 0, 11),
        (0xC000_0094, 0, 8),
        (0xC000_001D, 0, 4),
        (0xC000_0409, 0, 6),
        (0xC000_013A, 0, 2),
        // It was ended, or it was asked and ended as it liked.
        (128 + 9, 9, 9),
        (128 + 9, 0, exited(137)),
        (0xC000_013A, 15, 15),
        (0xC000_0142, 15, 15),
        (0xC000_0142, 0, exited(255)),
        (0, 15, exited(0)),
        (3, 9, exited(3)),
    ] {
        assert_eq!(m.call("status_word", &[code, signal]), want, "{code:x} after {signal}");
    }
}

/// The tests above, with the translation to ARM64.
pub(super) fn on_arm64() {
    let all: &[fn()] = &[
        a_program_gets_its_arguments,
        a_batch_file_gets_no_orders,
        which_files_are_batch_files,
        the_variables_of_a_program,
        how_a_program_ended,
    ];
    all.iter().for_each(translated);
}
