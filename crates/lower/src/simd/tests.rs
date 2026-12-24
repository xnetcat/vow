use super::*;
use std::collections::HashSet;
use vow_core::builtins::*;
use vow_core::Term;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// The declarations of the two files.
fn declared() -> Vec<Decl> {
    let mut globals = Globals::with_builtins();
    let files = [
        include_str!("../../../../std/builtins.vow"),
        include_str!("../../../../std/simd.vow"),
        include_str!("../../../../std/simd32.vow"),
    ];
    let decls = files.iter().enumerate().map(|(i, src)| {
        parse_file(&mut globals, i as u32, src, &ParseOptions { allow_builtin: true, visible: None }).unwrap_or_else(|d| panic!("{d:#?}"))
    });
    decls.skip(1).flatten().collect()
}

/// The representation of a type, and its lanes if it is a vector.
fn read(t: &TermRef) -> (Ty, Option<Lanes>) {
    let head = match &**t {
        Term::App { fun, .. } => return (read(fun).0, None),
        Term::Global { name, .. } => name.clone(),
        t => panic!("{t:?}"),
    };
    match &*head {
        UNIT => (Ty::Unit, None),
        F64 => (Ty::F64, None),
        I64 | STR | BYTES | ARRAY | I16S | I32S | F32S => (Ty::I64, None),
        name => vector(name).map_or_else(|| panic!("{name}"), |(l, wide)| (ty(wide), Some(l))),
    }
}

/// Integer lanes of the same size, which a comparison gives and `select` takes.
fn mask(l: Lanes) -> Lanes {
    match l {
        Lanes::F32 => Lanes::I32,
        Lanes::F64 => Lanes::I64,
        l => l,
    }
}

/// Every declaration has an implementation for just its types, and every operation of the IR has a declaration.
#[test]
fn the_library_declares_the_operations_that_there_are() {
    let mut found = HashSet::new();
    for d in declared() {
        let Decl::Extern(e) = d else { continue };
        let (lanes, wide, what) = operation(&e.name).unwrap_or_else(|| panic!("{} has no implementation", e.name));
        assert!(e.kind == vow_core::FnKind::Total, "{}", e.name);
        let params: Vec<_> = e.params.iter().filter(|p| p.mult != Mult::Ghost).map(|p| read(&p.ty)).collect();
        let (want, ret) = signature(lanes, wide, what);
        assert_eq!(params.iter().map(|p| p.0).collect::<Vec<_>>(), want, "{}", e.name);
        let (got, result) = read(&e.ret);
        assert_eq!(got, ret, "{}", e.name);
        // What the lanes of the operands and of the result are.
        use SimdOp::{Eq, High, Join, Le, Low, Lt, Narrow, OfInt, Select, WidenHigh, WidenLow};
        let of: Vec<Lanes> = params.iter().filter_map(|p| p.1).collect();
        let (operands, to) = match what {
            What::Op(Eq | Lt | Le) => (vec![lanes; 2], mask(lanes)),
            What::Op(Select) => (vec![mask(lanes), lanes, lanes], lanes),
            What::Op(Narrow) => (vec![lanes.double().unwrap(); 2], lanes),
            What::Op(WidenLow | WidenHigh) => (vec![lanes.half().unwrap()], lanes),
            What::Op(OfInt) => (vec![Lanes::I32], lanes),
            What::Op(Low | High | Join) => (of.clone(), lanes),
            What::Same if e.name.ends_with(".bytes") => (vec![lanes], Lanes::U8),
            What::Same => (vec![Lanes::U8], lanes),
            _ => (vec![lanes; of.len()], lanes),
        };
        assert_eq!(of, operands, "{}", e.name);
        assert!(
            result.is_none_or(|r| r == to) && of.iter().all(|l| *l == lanes || !matches!(what, What::Op(Low | High | Join))),
            "{}",
            e.name
        );
        if let What::Op(op) | What::At(op, _) = what {
            found.insert(Simd { op, lanes, wide });
        }
    }
    for s in Simd::all() {
        assert!(found.contains(&s), "{s:?} is not declared");
    }
}

/// What keeps a load, a store and a lane within what is there: the proof that each declaration asks for.
#[test]
fn every_access_asks_for_a_proof_that_all_lanes_are_there() {
    let text = [include_str!("../../../../std/simd.vow"), include_str!("../../../../std/simd32.vow")]
        .map(|f| f.split_whitespace().collect::<Vec<_>>().join(" ").replace("( ", "(").replace(", )", ")").replace(" )", ")"));
    let mut accesses = 0;
    for decl in text.iter().flat_map(|t| t.split("builtin fn ").skip(1)) {
        let decl = decl.split_once(';').expect("an end").0;
        let (name, rest) = decl.split_once('(').expect("parameters");
        let Some((lanes, wide, what)) = operation(name) else { continue };
        let n = lanes.count() << u32::from(wide);
        let (params, result) = rest.split_once(") -> ").expect("a result");
        let facts = result.split_once(" where ").map_or("", |r| r.1);
        let element = match lanes {
            Lanes::U8 => "Bytes(n)",
            Lanes::I16 => "I16s(n)",
            Lanes::I32 => "I32s(n)",
            Lanes::I64 => "Array(i64, n)",
            Lanes::F32 => "F32s(n)",
            Lanes::F64 => "Array(f64, n)",
        };
        let number = if lanes.float() { "f64" } else { "i64" };
        let ty = name.rsplit_once('.').unwrap().0;
        let (within, lane) = (format!("0 <= i, i <= n - {n}"), format!("0 <= k, k < {n}"));
        let want = match what {
            What::At(..) if name.ends_with("load_str") => ("ref s: Str, i: i64".into(), format!("0 <= i, i <= Str.len(s) - {n}")),
            What::At(SimdOp::Load, _) => (format!("ghost n: i64, ref a: {element}, i: i64"), within),
            What::At(..) => (format!("ghost n: i64, a: {element}, i: i64, v: {ty}"), within),
            What::Op(SimdOp::Get) => (format!("v: {ty}, k: i64"), lane),
            What::Op(SimdOp::Set) => (format!("v: {ty}, k: i64, x: {number}"), lane),
            _ => {
                assert!(facts.is_empty() && !params.contains("ghost") && !params.contains("ref"), "{name} is one more access");
                continue;
            }
        };
        assert_eq!((params.to_string(), facts.to_string()), want, "{name}");
        accesses += 1;
    }
    assert_eq!(accesses, 2 * (6 * 4 + 1));
}

#[test]
fn only_the_types_that_there_are() {
    assert_eq!(vector("simd.u8x16"), Some((Lanes::U8, false)));
    assert_eq!(vector("simd32.f64x4"), Some((Lanes::F64, true)));
    for no in [
        "simd.u8x32",
        "simd32.u8x16",
        "simd.u8",
        "simd.u8x",
        "simd.u8x016 ",
        "simd.i8x16",
        "u8x16",
        "simd",
        "simd.u8x16.add",
        "simd3.u8x16",
    ] {
        assert_eq!(vector(no), None, "{no}");
    }
    for no in [
        "simd.u8x16.mul",
        "simd.u8x16",
        "simd.f32x4.and",
        "simd.f32x4.bytes",
        "simd.i64x2.min",
        "simd.u8x16.lo",
        "simd.i16x8.shuffle",
        "simd32.i64x4.make",
        "simd.add",
    ] {
        assert!(!is_operation(no), "{no}");
    }
}
