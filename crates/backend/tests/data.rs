//! `Program::data`: what the memory holds at the start, on the interpreter, under Node (Wasm)
//! and natively, and what `validate` refuses.

mod common;
use common::*;

fn with_data(mut p: Program, data: &[(i64, &[u8])]) -> Program {
    p.data = data.iter().map(|(at, bytes)| (*at, bytes.to_vec())).collect();
    p
}

/// Prints the bytes at each address and returns the size of the memory.
fn show(addresses: &[i64]) -> Program {
    main_only(|fb| addresses.iter().rev().fold(mem_size(), |rest, at| fb.seq(print(load8(int(*at))), rest)))
}

#[test]
fn the_bytes_are_there_and_the_rest_is_zero() {
    let p = with_data(show(&[0, 7, 8, 10, 11, 4000, 4001, 4002, 65535]), &[(8, &[1, 2, 3]), (11, &[]), (4001, &[255])]);
    expect("pieces", p, &[0, 0, 1, 3, 0, 0, 255, 0, 0], INITIAL_MEMORY);
    let p = with_data(show(&[0, 65535]), &[(0, &[9]), (65535, &[8])]);
    expect("first and last byte", p, &[9, 8], INITIAL_MEMORY);
}

/// Data past the usual size gives a memory of as many times that size as it needs, which
/// grows as any other and is written as any other.
#[test]
fn the_memory_is_large_enough() {
    let long: Vec<u8> = (0..200_000u32).map(|i| (i % 251) as u8 + 1).collect();
    let end = 3456 + long.len() as i64;
    let p = with_data(show(&[3455, 3456, 65536, 131_072, end - 1, end, 262_143]), &[(3456, &long)]);
    let at = |a: i64| i64::from(long[(a - 3456) as usize]);
    expect("large", p, &[0, at(3456), at(65536), at(131_072), at(end - 1), 0, 0], 4 * INITIAL_MEMORY);
    let p = with_data(show(&[65536]), &[(65536, &[5])]);
    expect("one byte more", p, &[5], 2 * INITIAL_MEMORY);

    let p = main_only(|fb| {
        let stmts = [
            print(mem_grow(int(100_000))),
            print(load8(int(2 * INITIAL_MEMORY + 99_999))),
            store8(int(65537), int(200)),
            print(load64(int(65536))),
            print_bytes(int(65530), int(4)),
        ];
        stmts.into_iter().rev().fold(mem_size(), |rest, s| fb.seq(s, rest))
    });
    let p = with_data(p, &[(65530, b"text\n\0\x07\x07")]);
    let mut output = lines(&[2 * INITIAL_MEMORY, 0, 7 + (200 << 8)]);
    output.extend(b"text");
    // `at 65536` is the first of the two last bytes, and the second is overwritten.
    let exit = Exit::Return(2 * INITIAL_MEMORY + 100_000);
    expect_outcome("grown", p, Outcome { output, exit });
}

/// A program that uses no memory operation of its own but has data has a memory.
#[test]
fn data_that_nothing_reads() {
    let p = with_data(main_only(|_| int(3)), &[(100, b"unused")]);
    expect("unused", p, &[], 3);
}

#[test]
fn invalid_data() {
    let refused = |data: &[(i64, &[u8])], kind: ErrorKind, message: &str| {
        let p = with_data(show(&[0]), data);
        let e = vow_backend::validate(&p).expect_err(message);
        assert!(e.kind == kind && e.message.contains(message), "{e:?}");
        assert!(emit_wasm(&p).is_err() && emit_executable(&p).is_err() && Interpreter::new(&p).is_err());
    };
    refused(&[(-1, b"x")], ErrorKind::Invalid, "before the end 0");
    refused(&[(8, b"abc"), (10, b"d")], ErrorKind::Invalid, "piece 1 of the data is at address 10, before the end 11");
    refused(&[(20, b"abc"), (8, b"d")], ErrorKind::Invalid, "before the end 23");
    refused(&[(1 << 28, b"x")], ErrorKind::Limit, "implementation limit");
    refused(&[(i64::MAX, b"xy")], ErrorKind::Limit, "implementation limit");
    vow_backend::validate(&with_data(show(&[0]), &[(0, b"abc"), (3, b"d"), (4, b"")])).unwrap();
}
