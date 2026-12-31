use super::*;
use std::process::Command;

/// Assembles the lines with `clang` and gives their code, or `None` where there is no `clang`.
fn assembled(name: &str, lines: &[String]) -> Option<Vec<u32>> {
    let clang = if std::path::Path::new("/usr/bin/clang").exists() { "/usr/bin/clang" } else { "clang" };
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../target/tmp/a64-{}-{}", name, std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (text, object) = (dir.join("forms.s"), dir.join("forms.o"));
    std::fs::write(&text, format!(".text\n{}\n", lines.join("\n"))).unwrap();
    let run = Command::new(clang).args(["-target", "aarch64-linux-gnu", "-march=armv8.1-a", "-c", "-o"]).arg(&object).arg(&text).output();
    let bytes = match run {
        Err(_) => {
            println!("skipped: no clang to compare with");
            return None;
        }
        Ok(out) => {
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            std::fs::read(&object).unwrap()
        }
    };
    std::fs::remove_dir_all(&dir).unwrap();
    // The section `.text` of an ELF object: the first one with code (flag 4) that is not empty.
    let number = |at: usize, n: usize| bytes[at..at + n].iter().rev().fold(0usize, |k, b| k << 8 | usize::from(*b));
    let (sections, size, count) = (number(0x28, 8), number(0x3A, 2), number(0x3C, 2));
    let at = (0..count)
        .map(|k| sections + k * size)
        .find(|s| number(s + 8, 8) & 4 != 0 && number(s + 0x20, 8) > 0)
        .expect("a section with code");
    let code = &bytes[number(at + 0x18, 8)..][..number(at + 0x20, 8)];
    Some(code.chunks(4).map(|w| u32::from_le_bytes(w.try_into().unwrap())).collect())
}

/// The registers of a text, as `names` gives them.
fn registers(text: &str) -> u32 {
    let words = text.split(|c: char| !c.is_ascii_alphanumeric() && c != '.' && c != '_').skip(1);
    let numbers = words.filter_map(|w| w.strip_prefix(['x', 'w'])?.parse::<u32>().ok());
    // `ret` does not say where it goes.
    numbers.fold(if text == "ret" { 1 << LR } else { 0 }, |all, n| all | 1 << n)
}

/// No code may name `x18`. Data may look like it, and one instruction asks Windows for the end of the stack.
#[test]
fn code_with_the_register_of_the_system_is_refused() {
    let made = |f: &dyn Fn(&mut Asm)| {
        let mut asm = Asm::new(Reach::FULL);
        let l = asm.label();
        asm.bind(l);
        f(&mut asm);
        asm.jump_zero(1, l);
        asm.finish(0, 1 << 20, |_| 0).map(|_| ())
    };
    let wrong: [&dyn Fn(&mut Asm); 5] = [
        &|a| a.put(add(1, 18, 2)),
        &|a| a.put(store(Mem::X, 18, 2, 0)),
        &|a| a.data(18, 8),
        &|a| a.constant(18, 0x1234_5678_9ABC_DEF0),
        &|a| {
            a.bytes(&add(18, 1, 2).to_le_bytes());
            a.put(add(18, 1, 2));
        },
    ];
    assert!(wrong.iter().all(|f| made(*f).is_err()));
    assert_eq!(made(&|a| a.bytes(&add(18, 1, 2).to_le_bytes())), Ok(()));
    assert_eq!(made(&|a| a.put(load(Mem::X, 0, 18, 0x10))), Ok(()));
    assert_eq!(made(&|a| a.constant(V0 + 18, 0x1234_5678_9ABC_DEF0)), Ok(()));
}

/// Compares each word with what `clang` makes of its text, and the registers that `names` finds with those in it.
fn compare(name: &str, forms: Vec<(u32, String)>) {
    for (ours, text) in &forms {
        assert_eq!(names::names(*ours), registers(text), "{text}: {ours:08x}");
    }
    let lines: Vec<String> = forms.iter().map(|f| f.1.clone()).collect();
    let Some(code) = assembled(name, &lines) else { return };
    assert_eq!(code.len(), forms.len());
    for ((ours, text), theirs) in forms.iter().zip(code) {
        assert_eq!(*ours, theirs, "{}: {:08x} and not {:08x}", text, ours, theirs);
    }
}

/// `xN`, with `xzr` for 31.
fn r(n: u8) -> String {
    if n == ZR {
        "xzr".into()
    } else {
        format!("x{}", n)
    }
}

/// The same with `sp`.
fn rs(n: u8) -> String {
    if n == SP {
        "sp".into()
    } else {
        format!("x{}", n)
    }
}

/// The lower half.
fn w(n: u8) -> String {
    if n == ZR {
        "wzr".into()
    } else {
        format!("w{}", n)
    }
}

fn d(n: u8) -> String {
    format!("d{}", n - V0)
}

const CCS: [(Cc, &str); 12] = [
    (Cc::Eq, "eq"),
    (Cc::Ne, "ne"),
    (Cc::Hs, "hs"),
    (Cc::Lo, "lo"),
    (Cc::Mi, "mi"),
    (Cc::Pl, "pl"),
    (Cc::Hi, "hi"),
    (Cc::Ls, "ls"),
    (Cc::Ge, "ge"),
    (Cc::Lt, "lt"),
    (Cc::Gt, "gt"),
    (Cc::Le, "le"),
];
const SHIFTS: [(Shift, &str); 4] = [(Shift::Lsl, "lsl"), (Shift::Lsr, "lsr"), (Shift::Asr, "asr"), (Shift::Ror, "ror")];
/// Three registers at a time: every bit of every field is once 0 and once 1, and all differ.
const THREE: [(u8, u8, u8); 5] = [(0, 1, 2), (31, 0, 30), (30, 31, 0), (21, 10, 31), (10, 21, 15)];

#[test]
fn sums_are_encoded_as_clang_does() {
    let mut forms = Vec::new();
    for (sub, name) in [(false, "add"), (true, "sub")] {
        for k in [0, 1, 0x555, 0xAAA, 0xFFF, 0x1000, 0x55_5000, 0xAA_A000, 0xFF_F000] {
            for (a, b) in [(0, 1), (31, 0), (0, 31), (31, 31), (21, 10), (10, 21)] {
                forms.push((addsub_imm(sub, false, a, b, k), format!("{} {}, {}, #{}", name, rs(a), rs(b), k)));
                forms.push((addsub_imm(sub, true, a, b, k), format!("{}s {}, {}, #{}", name, r(a), rs(b), k)));
            }
        }
        for (a, b, c) in THREE {
            for (shift, s) in &SHIFTS[..3] {
                for by in [0, 1, 31, 32, 63] {
                    forms.push((addsub(sub, false, a, b, c, *shift, by), format!("{} {}, {}, {}, {} #{}", name, r(a), r(b), r(c), s, by)));
                    forms.push((addsub(sub, true, a, b, c, *shift, by), format!("{}s {}, {}, {}, {} #{}", name, r(a), r(b), r(c), s, by)));
                }
            }
        }
        for (a, b, c) in [(31, 31, 16), (0, 31, 1), (31, 5, 30), (2, 3, 4)] {
            forms.push((addsub_sp(sub, a, b, c), format!("{} {}, {}, {}, uxtx", name, rs(a), rs(b), r(c))));
        }
    }
    forms.push((add(1, 2, 3), "add x1, x2, x3".into()));
    forms.push((super::sub(1, 2, 3), "sub x1, x2, x3".into()));
    forms.push((cmp(7, 9), "cmp x7, x9".into()));
    forms.push((cmp_imm(7, 4095), "cmp x7, #4095".into()));
    compare("sums", forms);
}

#[test]
fn products_shifts_and_choices_are_encoded_as_clang_does() {
    let mut forms = Vec::new();
    for (a, b, c) in THREE {
        for e in [0, 21, 31] {
            forms.push((madd(false, a, b, c, e), format!("madd {}, {}, {}, {}", r(a), r(b), r(c), r(e))));
            forms.push((madd(true, a, b, c, e), format!("msub {}, {}, {}, {}", r(a), r(b), r(c), r(e))));
        }
        let of = |f: fn(u8, u8, u8) -> u32, name: &str| (f(a, b, c), format!("{} {}, {}, {}", name, r(a), r(b), r(c)));
        forms.extend([of(smulh, "smulh"), of(umulh, "umulh"), of(sdiv, "sdiv"), of(udiv, "udiv")]);
        for (shift, s) in SHIFTS {
            forms.push((shift_by(shift, a, b, c), format!("{} {}, {}, {}", s, r(a), r(b), r(c))));
        }
        for (cc, name) in CCS {
            for (other, op) in [(Else::Same, "csel"), (Else::Inc, "csinc"), (Else::Inv, "csinv"), (Else::Neg, "csneg")] {
                forms.push((select(other, a, b, c, cc), format!("{} {}, {}, {}, {}", op, r(a), r(b), r(c), name)));
            }
            forms.push((cset(a, cc), format!("cset {}, {}", r(a), name)));
        }
    }
    for (a, b) in [(0, 1), (31, 0), (0, 31), (21, 10), (10, 21)] {
        for by in 0..64 {
            for (shift, s) in SHIFTS {
                forms.push((shift_imm(shift, a, b, by), format!("{} {}, {}, #{}", s, r(a), r(b), by)));
            }
            for width in [1, 2, 31, 32, 33, 63, 64].into_iter().filter(|w| by + w <= 64) {
                for (signed, s) in [(false, "u"), (true, "s")] {
                    forms.push((extract(signed, a, b, by, width), format!("{}bfx {}, {}, #{}, #{}", s, r(a), r(b), by, width)));
                    forms.push((insert_zero(signed, a, b, by, width), format!("{}bfiz {}, {}, #{}, #{}", s, r(a), r(b), by, width)));
                }
            }
        }
        for by in 0..32 {
            forms.push((rotate_half(a, b, by), format!("ror {}, {}, #{}", w(a), w(b), by)));
        }
        forms.push((mov(a, b), format!("mov {}, {}", r(a), r(b))));
        for at in 0..4 {
            for k in [0, 1, 0x5555, 0xAAAA, 0xFFFF] {
                for (f, s) in [(movz as fn(u8, u16, u8) -> u32, "movz"), (movn, "movn"), (movk, "movk")] {
                    forms.push((f(a, k, at), format!("{} {}, #{}, lsl #{}", s, r(a), k, 16 * at)));
                }
            }
        }
    }
    compare("products", forms);
}

/// Every constant the logical instructions can hold.
fn masks() -> Vec<u64> {
    let mut all = Vec::new();
    for size in [2, 4, 8, 16, 32, 64] {
        for ones in 1..size {
            for turn in 0..size {
                let run = u64::MAX >> (64 - ones);
                let part = (0..size).filter(|b| run >> b & 1 == 1).fold(0u64, |m, b| m | 1 << ((b + turn) % size));
                all.push((0..64 / size).fold(0, |m, k| m | part << (k * size)));
            }
        }
    }
    all.sort_unstable();
    all.dedup();
    all
}

#[test]
fn logic_is_encoded_as_clang_does() {
    let all = masks();
    assert_eq!(all.len(), 5334);
    let ops = [(Logic::And, "and", "bic"), (Logic::Orr, "orr", "orn"), (Logic::Eor, "eor", "eon"), (Logic::Ands, "ands", "bics")];
    let mut forms = Vec::new();
    for (i, k) in all.iter().enumerate() {
        let (op, name, _) = ops[i % 4];
        let a = [0, 21, 10, 30, 31][i % 5];
        let to = if op == Logic::Ands { r(a) } else { rs(a) };
        forms.push((logic_imm(op, a, 7, *k), format!("{} {}, x7, #{:#x}", name, to, k)));
    }
    for (op, name, inverted) in ops {
        for (a, b, c) in THREE {
            for (shift, s) in SHIFTS {
                for by in [0, 1, 31, 32, 63] {
                    forms.push((logic(op, false, a, b, c, shift, by), format!("{} {}, {}, {}, {} #{}", name, r(a), r(b), r(c), s, by)));
                    forms.push((logic(op, true, a, b, c, shift, by), format!("{} {}, {}, {}, {} #{}", inverted, r(a), r(b), r(c), s, by)));
                }
            }
        }
    }
    compare("logic", forms);
}

#[test]
fn no_other_constant_counts_as_one_of_the_logical_instructions() {
    let all = masks();
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let near = all.iter().flat_map(|k| [k ^ 1, k.wrapping_add(1), k ^ 1 << 40, k << 1, !k]);
    let random = (0..20_000).map(|_| {
        state = state.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
        state >> (state >> 59)
    });
    for k in near.chain(random).chain([0, u64::MAX]) {
        assert_eq!(bitmask(k).is_some(), all.binary_search(&k).is_ok(), "{:#x}", k);
    }
}

/// What `movz`, `movn`, `movk` and `orr` leave in the register.
fn run_constant(code: &[u32]) -> u64 {
    let mut value = 0u64;
    for word in code {
        let (k, at) = (u64::from(word >> 5 & 0xFFFF), 16 * (word >> 21 & 3));
        value = match word >> 23 {
            0x1A5 => k << at,
            0x125 => !(k << at),
            0x1E5 => value & !(0xFFFF << at) | k << at,
            0x164 => masks().into_iter().find(|m| logic_imm(Logic::Orr, 3, ZR, *m) == *word).expect("a mask"),
            other => panic!("{:#x} makes no constant", other),
        };
    }
    value
}

#[test]
fn constants_are_what_they_should_be_and_short() {
    let cases: [(u64, usize); 16] = [
        (0, 1),
        (1, 1),
        (0xFFFF, 1),
        (0x1_0000, 1),
        (0x1_0001, 2),
        (u64::MAX, 1),
        (u64::MAX - 1, 1),
        (0xFFFF_FFFF, 1),
        (0xFFFF_FFFF_0000_0000, 1),
        (i64::MIN as u64, 1),
        (i64::MAX as u64, 1),
        (0xCCCC_CCCC_CCCC_CCCD, 2),
        (0x5555_5555_5555_5556, 2),
        (0x1234_5678_9ABC_DEF0, 4),
        (0xFFFF_1234_FFFF_5678, 2),
        (0x0000_1234_0000_5678, 2),
    ];
    for (k, words) in cases {
        let code = constant(3, k);
        assert_eq!((run_constant(&code), code.len()), (k, words), "{:#x}", k);
    }
    let parts = [0u64, 1, 0x7FFF, 0x8000, 0xAAAA, 0xFFFF, 0x1234];
    for n in 0..7 * 7 * 7 * 7 {
        let k = (0..4).fold(0, |k, at| k << 16 | parts[n / 7usize.pow(at) % 7]);
        let code = constant(3, k);
        assert!(code.len() <= 4);
        assert_eq!(run_constant(&code), k);
    }
}

#[test]
fn accesses_are_encoded_as_clang_does() {
    let mut forms = Vec::new();
    type Kind = (Mem, &'static str, &'static str, fn(u8) -> String);
    let kinds: [Kind; 10] = [
        (Mem::B, "ldrb", "strb", w),
        (Mem::H, "ldrh", "strh", w),
        (Mem::W, "ldr", "str", w),
        (Mem::X, "ldr", "str", r),
        (Mem::Sb, "ldrsb", "", r),
        (Mem::Sh, "ldrsh", "", r),
        (Mem::Sw, "ldrsw", "", r),
        (Mem::S, "ldr", "str", |n| format!("s{}", n - V0)),
        (Mem::D, "ldr", "str", d),
        (Mem::Q, "ldr", "str", |n| format!("q{}", n - V0)),
    ];
    for (m, load_name, store_name, reg) in kinds {
        let base = if matches!(m, Mem::S | Mem::D | Mem::Q) { V0 } else { 0 };
        let s = m.scale();
        for (t, n) in [(0, 1), (31, 0), (0, 31), (21, 10), (10, 21)] {
            let t = t + base;
            for load in [true, false] {
                let name = if load { load_name } else { store_name };
                if name.is_empty() {
                    continue;
                }
                for k in [0, 1, 0x555, 0xAAA, 0xFFF].map(|k| k << s) {
                    assert!(offset(m, k));
                    forms.push((access(load, m, t, n, k), format!("{} {}, [{}, #{}]", name, reg(t), rs(n), k)));
                }
                let unscaled = name.replacen("r", "ur", 1);
                for k in [-256i64, -1, -171, 1, 85, 255].into_iter().filter(|k| *k < 0 || k & ((1 << s) - 1) != 0) {
                    assert!(offset(m, k));
                    forms.push((access(load, m, t, n, k), format!("{} {}, [{}, #{}]", unscaled, reg(t), rs(n), k)));
                }
                for i in [0, 21, 30, 31] {
                    forms.push((access_at(load, m, t, n, i, false), format!("{} {}, [{}, {}]", name, reg(t), rs(n), r(i))));
                    forms.push((access_at(load, m, t, n, i, true), format!("{} {}, [{}, {}, lsl #{}]", name, reg(t), rs(n), r(i), s)));
                }
            }
        }
        for k in [-257i64, (4096 << s), 4096 << s | 1, i64::MIN, i64::MAX] {
            assert!(!offset(m, k), "{:?} {}", m, k);
        }
        assert_eq!(offset(m, 257), s == 0);
    }
    for (load, name) in [(true, "ldp"), (false, "stp")] {
        for (t, u, n) in [(0, 1, 2), (31, 0, 31), (0, 31, 0), (21, 10, 21), (10, 21, 10)] {
            for k in [-512, -8, 0, 8, 168, 504] {
                for (kind, reg) in [(0, r as fn(u8) -> String), (V0, d)] {
                    let (t, u) = (t + kind, u + kind);
                    let regs = format!("{} {}, {}", name, reg(t), reg(u));
                    forms.push((pair(load, t, u, n, k, Step::None), format!("{}, [{}, #{}]", regs, rs(n), k)));
                    if n == SP {
                        forms.push((pair(load, t, u, n, k, Step::Before), format!("{}, [sp, #{}]!", regs, k)));
                        forms.push((pair(load, t, u, n, k, Step::After), format!("{}, [sp], #{}", regs, k)));
                    }
                }
            }
        }
    }
    assert!(!pair_offset(-520) && !pair_offset(512) && !pair_offset(4) && pair_offset(504));
    compare("accesses", forms);
}

#[test]
fn accesses_of_several_threads_are_encoded_as_clang_does() {
    let mut forms = Vec::new();
    let sized = |wide: bool, k: u8| if wide { r(k) } else { w(k) };
    for wide in [false, true] {
        for (s, t, n) in [(0, 1, 2), (30, 0, 21), (10, 21, 30), (21, 10, 15), (15, 30, 0), (5, 31, 31)] {
            forms.push((load_acquire(wide, t, n), format!("ldar {}, [{}]", sized(wide, t), rs(n))));
            forms.push((store_release(wide, t, n), format!("stlr {}, [{}]", sized(wide, t), rs(n))));
            for (order, a, l) in [(Order::None, "", ""), (Order::Acquire, "a", ""), (Order::Release, "", "l"), (Order::Both, "a", "l")] {
                forms.push((load_exclusive(wide, order, t, n), format!("ld{}xr {}, [{}]", a, sized(wide, t), rs(n))));
                forms.push((store_exclusive(wide, order, s, t, n), format!("st{}xr {}, {}, [{}]", l, w(s), sized(wide, t), rs(n))));
                let ends = |s: u8, t: u8| format!("{a}{l} {}, {}, [{}]", sized(wide, s), sized(wide, t), rs(n));
                forms.push((compare_swap(wide, order, s, t, n), format!("cas{}", ends(s, t))));
                if t != ZR {
                    forms.push((fetch(false, wide, order, s, t, n), format!("swp{}", ends(s, t))));
                    forms.push((fetch(true, wide, order, s, t, n), format!("ldadd{}", ends(s, t))));
                }
            }
        }
    }
    forms.push((again(17, 4), "cbnz x17, .-16".into()));
    forms.push((again(0, 1), "cbnz x0, .-4".into()));
    forms.push((PAUSE, "isb".into()));
    compare("shared", forms);
}

#[test]
fn floats_are_encoded_as_clang_does() {
    let mut forms = Vec::new();
    for (a, b, c) in [(0, 1, 2), (31, 0, 30), (30, 31, 0), (21, 10, 31), (10, 21, 15)] {
        let (i, j) = (a.min(30), b.min(30));
        let (a, b, c) = (a + V0, b + V0, c + V0);
        for (op, name) in [(F2::Mul, "fmul"), (F2::Div, "fdiv"), (F2::Add, "fadd"), (F2::Sub, "fsub"), (F2::Max, "fmax"), (F2::Min, "fmin")]
        {
            forms.push((float2(op, a, b, c), format!("{} {}, {}, {}", name, d(a), d(b), d(c))));
        }
        for (op, name) in [
            (F1::Abs, "fabs"),
            (F1::Neg, "fneg"),
            (F1::Sqrt, "fsqrt"),
            (F1::Nearest, "frintn"),
            (F1::Up, "frintp"),
            (F1::Down, "frintm"),
            (F1::Zero, "frintz"),
        ] {
            forms.push((float1(op, a, b), format!("{} {}, {}", name, d(a), d(b))));
        }
        forms.push((float1(F1::Narrow, a, b), format!("fcvt s{}, {}", a - V0, d(b))));
        forms.push((widen(a, b), format!("fcvt {}, s{}", d(a), b - V0)));
        forms.push((from_int(a, j), format!("scvtf {}, {}", d(a), r(j))));
        forms.push((to_int(i, b), format!("fcvtzs {}, {}", r(i), d(b))));
        forms.push((from_bits(a, j), format!("fmov {}, {}", d(a), r(j))));
        forms.push((to_bits(i, b), format!("fmov {}, {}", r(i), d(b))));
        forms.push((fcmp(a, b), format!("fcmp {}, {}", d(a), d(b))));
        forms.push((fcmp_zero(a), format!("fcmp {}, #0.0", d(a))));
        forms.push((fzero(a), format!("movi {}, #0", d(a))));
        for (cc, name) in CCS {
            forms.push((fselect(a, b, c, cc), format!("fcsel {}, {}, {}, {}", d(a), d(b), d(c), name)));
        }
    }
    // The 256 numbers that `fmov` can hold.
    let mut held = Vec::new();
    for sign in [1.0, -1.0] {
        for exponent in -3..=4 {
            for fraction in 16..32 {
                let k = sign * f64::from(fraction) / 16.0 * 2f64.powi(exponent);
                let imm = fmov_imm(k.to_bits()).unwrap();
                forms.push((fmov(V0 + 9, imm), format!("fmov d9, #{:?}", k)));
                held.push(k.to_bits());
            }
        }
    }
    compare("floats", forms);
    for k in [0.0, -0.0, 0.1, 33.0, 32.0, 0.12, 0.0625, f64::NAN, f64::INFINITY, 1e300, 1.0 + f64::EPSILON] {
        assert_eq!(fmov_imm(k.to_bits()), None, "{}", k);
    }
    held.sort_unstable();
    for k in held.iter().flat_map(|k| (0..64).map(move |b| k ^ 1 << b)) {
        assert_eq!(fmov_imm(k).is_some(), held.binary_search(&k).is_ok(), "{:#x}", k);
    }
}

#[test]
fn jumps_are_encoded_as_clang_does() {
    let mut forms = vec![(RET, "ret".to_string()), (NOP, "nop".into()), (UDF, "udf #0".into()), (SVC, "svc #0".into())];
    for n in [0, 16, 21, 30] {
        forms.push((br(n), format!("br {}", r(n))));
        forms.push((blr(n), format!("blr {}", r(n))));
    }
    for words in [0, 1, -1, (1 << 25) - 1, -(1 << 25), 0x155_5555] {
        forms.push((b(false, words), format!("b #{}", 4 * words)));
        forms.push((b(true, words), format!("bl #{}", 4 * words)));
    }
    for words in [0, 1, -1, (1 << 18) - 1, -(1 << 18), 0x1_5555] {
        for (cc, name) in CCS {
            forms.push((b_cond(cc, words), format!("b.{} #{}", name, 4 * words)));
        }
        for n in [0, 21, 31] {
            forms.push((cbz(false, n, words), format!("cbz {}, #{}", r(n), 4 * words)));
            forms.push((cbz(true, n, words), format!("cbnz {}, #{}", r(n), 4 * words)));
        }
        for (m, d, name) in [(Mem::X, 5, "x5"), (Mem::D, V0 + 5, "d5"), (Mem::Q, V0 + 26, "q26")] {
            forms.push((ldr_near(m, d, words), format!("ldr {}, #{}", name, 4 * words)));
        }
    }
    for words in [0, 1, -1, (1 << 13) - 1, -(1 << 13), 0x1555] {
        for bit in [0, 31, 32, 63] {
            forms.push((tbz(false, 9, bit, words), format!("tbz x9, #{}, #{}", bit, 4 * words)));
            forms.push((tbz(true, 22, bit, words), format!("tbnz x22, #{}, #{}", bit, 4 * words)));
        }
    }
    for k in [0, 1, 2, 3, 4, -1, (1 << 20) - 1, -(1 << 20), 0xA_AAAA] {
        forms.push((adr(9, k), format!("adr x9, #{}", k)));
        forms.push((adrp(9, k), format!("adrp x9, #{}", k << 12)));
    }
    compare("jumps", forms);
}

/// Follows the jump at the byte `at` of code loaded at `origin`, and gives the address where
/// it ends, if it is taken. `taken`: what the condition says.
fn follow(code: &[u8], origin: u64, at: u64, taken: bool) -> u64 {
    let word = |at: u64| u32::from_le_bytes(code[at as usize..][..4].try_into().unwrap());
    let sign = |k: u32, bits: u32| i64::from((k << (32 - bits)) as i32 >> (32 - bits));
    let i = word(at);
    let near = |words: i64| (at as i64 + 4 * words) as u64;
    match i >> 24 {
        0x14..=0x17 | 0x94..=0x97 => origin + near(sign(i & 0x3FF_FFFF, 26)),
        // The opposite of the condition jumps over what follows.
        0x54 | 0xB4 | 0xB5 => {
            let to = near(sign(i >> 5 & 0x7_FFFF, 19));
            if to == at + 8 || to == at + 16 {
                if taken {
                    follow(code, origin, at + 4, true)
                } else {
                    origin + to
                }
            } else {
                origin + to
            }
        }
        0x36 | 0x37 | 0xB6 | 0xB7 => {
            let to = near(sign(i >> 5 & 0x3FFF, 14));
            if to == at + 8 || to == at + 16 {
                if taken {
                    follow(code, origin, at + 4, true)
                } else {
                    origin + to
                }
            } else {
                origin + to
            }
        }
        _ if i >> 31 == 1 && i >> 24 & 0x1F == 0x10 => {
            let page = ((origin + at) >> 12) as i64 + sign((i >> 5 & 0x7_FFFF) << 2 | i >> 29 & 3, 21);
            let low = word(at + 4);
            assert_eq!((low >> 22, low & 0x3FF), (0x244, 16 << 5 | 16), "add x16, x16");
            assert!(matches!(word(at + 8), 0xD61F_0200 | 0xD63F_0200), "br x16 or blr x16");
            ((page << 12) + i64::from(low >> 10 & 0xFFF)) as u64
        }
        _ => panic!("{:08x} is no jump", i),
    }
}

/// Every kind of reference, at exactly the last distance it reaches and one word further, in both directions.
#[test]
fn references_reach_whatever_the_distance_is() {
    let origin = 0x1_0000_4000;
    type Kind = (&'static str, fn(&mut Asm, Label), i64);
    let kinds: [Kind; 5] = [
        ("b", |a, l| a.jump(l), 1 << 27),
        ("bl", |a, l| a.call(l), 1 << 27),
        ("b.cond", |a, l| a.jump_if(Cc::Lt, l), 1 << 20),
        ("cbz", |a, l| a.jump_zero(3, l), 1 << 20),
        ("tbz", |a, l| a.jump_bit(true, 3, 40, l), 1 << 15),
    ];
    for (name, make, reach) in kinds {
        for back in [false, true] {
            for (over, words) in [(0, 1), (1, if reach == 1 << 27 { 3 } else { 2 })] {
                // In words, from the jump to its target.
                let far = reach / 4 - i64::from(!back) + over;
                let mut a = Asm::new(Reach::FULL);
                let l = a.label();
                a.put(NOP);
                let at;
                if back {
                    a.bind(l);
                    a.words.resize(1 + far as usize, NOP);
                    at = 4 + 4 * far as u64;
                    make(&mut a, l);
                } else {
                    at = 4;
                    make(&mut a, l);
                    a.words.resize(far as usize, NOP);
                    a.bind(l);
                }
                a.put(RET);
                let code = a.finish(origin, 1 << 30, |_| 0).unwrap();
                let length = if back { code.len() as u64 - 4 - at } else { code.len() as u64 - 4 - 4 * far as u64 };
                let to = if back { origin + 4 } else { origin + code.len() as u64 - 4 };
                assert_eq!(length, 4 * words, "{} back: {} over: {}", name, back, over);
                assert_eq!(follow(&code, origin, at, true), to, "{} back: {} over: {}", name, back, over);
            }
        }
    }
}

/// A condition whose target is further away than a `b` reaches, and its other way out.
#[test]
fn conditions_reach_beyond_128_megabytes() {
    let origin = 0x40_0000;
    let mut a = Asm::new(Reach::FULL);
    let l = a.label();
    a.jump_if(Cc::Eq, l);
    a.jump_bit(false, 3, 63, l);
    a.jump_not_zero(9, l);
    a.words.resize((1 << 25) + 10, NOP);
    a.bind(l);
    a.put(RET);
    let code = a.finish(origin, 1 << 30, |_| 0).unwrap();
    let to = origin + code.len() as u64 - 4;
    for at in [0, 16, 32] {
        assert_eq!(follow(&code, origin, at, true), to);
        assert_eq!(follow(&code, origin, at, false), origin + at + 16);
    }
}

#[test]
fn addresses_and_constants_are_found_near_and_far() {
    let origin = 0x1_0000_4000u64;
    for far in [0, 1 << 18, 1 << 19] {
        let mut a = Asm::new(Reach::FULL);
        let l = a.label();
        a.address(5, l);
        a.constant(V0 + 6, 0x3FB9_9999_9999_999A);
        a.constant(7, 0x1234_5678_9ABC_DEF0);
        a.constant(8, 0x3FB9_9999_9999_999A);
        a.data(9, 0x1_2348);
        a.constants(V0 + 10, [0x3FB9_9999_9999_999A, 5]);
        a.constants(V0 + 11, [5, 0x3FB9_9999_9999_999A]);
        a.constants(V0 + 12, [0x3FB9_9999_9999_999A, 5]);
        a.words.resize(a.words.len() + far, NOP);
        a.bind(l);
        a.put(RET);
        let segment = 0x1_4000_0000;
        let code = a.finish(origin, 1 << 30, |_| segment).unwrap();
        let word = |at: usize| u32::from_le_bytes(code[at..at + 4].try_into().unwrap());
        // Runs the few instructions there are.
        let mut regs = [0u64; 64];
        let mut upper = [0u64; 32];
        let mut at = 0;
        while word(at) != NOP && word(at) != RET {
            let i = word(at);
            let (d, n) = ((i & 31) as usize, (i >> 5 & 31) as usize);
            let here = origin + at as u64;
            let wide = i64::from(((i >> 5 & 0x7_FFFF) << 13) as i32 >> 13) << 2 | i64::from(i >> 29 & 3);
            let read = |from: u64| u64::from_le_bytes(code[(from - origin) as usize..][..8].try_into().unwrap());
            match i >> 24 {
                0x10 | 0x30 | 0x50 | 0x70 => regs[d] = here.wrapping_add(wide as u64),
                0x90 | 0xB0 | 0xD0 | 0xF0 => regs[d] = (((here >> 12) as i64 + wide) << 12) as u64,
                0x91 => regs[d] = regs[n] + u64::from(i >> 10 & 0xFFF),
                0x58 => regs[d] = read(here.wrapping_add((wide & !3) as u64)),
                0x5C => regs[d + 32] = read(here.wrapping_add((wide & !3) as u64)),
                0xF9 => regs[d] = read(regs[n] + 8 * u64::from(i >> 10 & 0xFFF)),
                0xFD => regs[d + 32] = read(regs[n] + 8 * u64::from(i >> 10 & 0xFFF)),
                0x9C | 0x3D => {
                    let from =
                        if i >> 24 == 0x9C { here.wrapping_add((wide & !3) as u64) } else { regs[n] + 16 * u64::from(i >> 10 & 0xFFF) };
                    assert_eq!(from % 16, 0);
                    (regs[d + 32], upper[d]) = (read(from), read(from + 8));
                }
                other => panic!("{:#x}", other),
            }
            at += 4;
        }
        let end = (0..code.len()).step_by(4).rev().find(|at| word(*at) == RET).unwrap();
        assert_eq!(regs[5], origin + end as u64);
        assert_eq!(regs[V0 as usize + 6], 0x3FB9_9999_9999_999A);
        assert_eq!(regs[7], 0x1234_5678_9ABC_DEF0);
        assert_eq!(regs[8], 0x3FB9_9999_9999_999A);
        assert_eq!(regs[9], segment + 0x1_2348);
        for (r, both) in [(10, [0x3FB9_9999_9999_999A, 5]), (11, [5, 0x3FB9_9999_9999_999A]), (12, [0x3FB9_9999_9999_999A, 5])] {
            assert_eq!([regs[V0 as usize + r], upper[r]], both);
        }
        assert_eq!(at, 4 * if far == 1 << 18 || far == 1 << 19 { 16 } else { 9 });
    }
}

/// `vN` with its lanes, `half` for the lower 8 bytes only.
fn vt(n: u8, l: u8, half: bool) -> String {
    format!("v{}.{}{}", n - V0, (if half { 8 } else { 16 }) >> l, ["b", "h", "s", "d"][l as usize])
}

/// Vector registers three at a time, as [`THREE`].
fn vectors() -> impl Iterator<Item = (u8, u8, u8)> {
    THREE.into_iter().map(|(a, b, c)| (a + V0, b + V0, c + V0))
}

#[test]
fn operations_of_vectors_are_encoded_as_clang_does() {
    use neon::*;
    let mut forms = Vec::new();
    for (a, b, c) in vectors() {
        let ints = [
            (V3::Add, "add", 4),
            (V3::Sub, "sub", 4),
            (V3::Mul, "mul", 3),
            (V3::Eq, "cmeq", 4),
            (V3::Greater, "cmgt", 4),
            (V3::GreaterU, "cmhi", 4),
            (V3::MaxS, "smax", 3),
            (V3::MaxU, "umax", 3),
            (V3::MinS, "smin", 3),
            (V3::MinU, "umin", 3),
            (V3::AddSatS, "sqadd", 4),
            (V3::AddSatU, "uqadd", 4),
            (V3::SubSatS, "sqsub", 4),
            (V3::SubSatU, "uqsub", 4),
            (V3::ShiftS, "sshl", 4),
            (V3::ShiftU, "ushl", 4),
            (V3::Pairs, "addp", 4),
            (V3::MulAdd, "mla", 3),
            (V3::MulSub, "mls", 3),
            (V3::NotLess, "cmge", 4),
            (V3::NotLessU, "cmhs", 4),
        ];
        for (op, name, lanes) in ints {
            for l in 0..lanes {
                forms.push((three(op, l, a, b, c), format!("{} {}, {}, {}", name, vt(a, l, false), vt(b, l, false), vt(c, l, false))));
            }
        }
        let all = [
            (Bits::And, "and"),
            (Bits::Bic, "bic"),
            (Bits::Or, "orr"),
            (Bits::Xor, "eor"),
            (Bits::Bsl, "bsl"),
            (Bits::Bit, "bit"),
            (Bits::Bif, "bif"),
        ];
        for (op, name) in all {
            forms.push((bits(op, a, b, c), format!("{} {}, {}, {}", name, vt(a, 0, false), vt(b, 0, false), vt(c, 0, false))));
        }
        forms.push((neon::mov(a, b), format!("mov {}, {}", vt(a, 0, false), vt(b, 0, false))));
        forms.push((table(a, b, c), format!("tbl {}, {{ {} }}, {}", vt(a, 0, false), vt(b, 0, false), vt(c, 0, false))));
        let floats = [
            (VF3::Add, "fadd"),
            (VF3::Sub, "fsub"),
            (VF3::Mul, "fmul"),
            (VF3::Div, "fdiv"),
            (VF3::Max, "fmax"),
            (VF3::Min, "fmin"),
            (VF3::Eq, "fcmeq"),
            (VF3::Ge, "fcmge"),
            (VF3::Gt, "fcmgt"),
        ];
        let one = [
            (VF2::Abs, "fabs"),
            (VF2::Neg, "fneg"),
            (VF2::Sqrt, "fsqrt"),
            (VF2::Nearest, "frintn"),
            (VF2::Down, "frintm"),
            (VF2::Up, "frintp"),
            (VF2::Zero, "frintz"),
            (VF2::FromInt, "scvtf"),
            (VF2::ToInt, "fcvtzs"),
        ];
        for wide in [false, true] {
            let l = 2 + u8::from(wide);
            for (op, name) in floats {
                forms.push((
                    neon::float3(op, wide, a, b, c),
                    format!("{} {}, {}, {}", name, vt(a, l, false), vt(b, l, false), vt(c, l, false)),
                ));
            }
            for (op, name) in one {
                forms.push((neon::float2(op, wide, a, b), format!("{} {}, {}", name, vt(a, l, false), vt(b, l, false))));
            }
        }
        for high in [false, true] {
            let two = if high { "2" } else { "" };
            forms.push((widen_float(high, a, b), format!("fcvtl{} {}, {}", two, vt(a, 3, false), vt(b, 2, !high))));
            forms.push((narrow_float(high, a, b), format!("fcvtn{} {}, {}", two, vt(a, 2, !high), vt(b, 3, false))));
            for (signed, s) in [(true, "s"), (false, "u")] {
                for l in 0..3 {
                    let half = !high;
                    forms.push((
                        mul_long(signed, high, l, a, b, c),
                        format!("{}mull{} {}, {}, {}", s, two, vt(a, l + 1, false), vt(b, l, half), vt(c, l, half)),
                    ));
                    for (sub, name) in [(false, "mlal"), (true, "mlsl")] {
                        forms.push((
                            neon::mul_add_long(sub, signed, high, l, a, b, c),
                            format!("{}{}{} {}, {}, {}", s, name, two, vt(a, l + 1, false), vt(b, l, half), vt(c, l, half)),
                        ));
                    }
                    for k in [0, 1, (8 << l) - 1] {
                        forms.push((
                            neon::extend(signed, high, l, a, b, k),
                            format!("{}shll{} {}, {}, #{}", s, two, vt(a, l + 1, false), vt(b, l, half), k),
                        ));
                    }
                    for (long, wide, name) in [(VLong::Add, VLong::AddWide, "add"), (VLong::Sub, VLong::SubWide, "sub")] {
                        let (to, n, m) = (vt(a, l + 1, false), vt(b, l, half), vt(c, l, half));
                        forms.push((add_long(long, signed, high, l, a, b, c), format!("{}{}l{} {}, {}, {}", s, name, two, to, n, m)));
                        let n = vt(b, l + 1, false);
                        forms.push((add_long(wide, signed, high, l, a, b, c), format!("{}{}w{} {}, {}, {}", s, name, two, to, n, m)));
                    }
                }
            }
        }
        for l in 0..3 {
            for high in [false, true] {
                for (signed, name) in [(true, "sqxtn"), (false, "sqxtun")] {
                    forms.push((
                        neon::narrow(signed, high, l, a, b),
                        format!("{}{} {}, {}", name, if high { "2" } else { "" }, vt(a, l, !high), vt(b, l + 1, false)),
                    ));
                }
            }
            forms.push((two(V2::Rev64, l, a, b), format!("rev64 {}, {}", vt(a, l, false), vt(b, l, false))));
            for (op, name) in [(V2::PairsS, "saddlp"), (V2::PairsU, "uaddlp"), (V2::AccPairsS, "sadalp"), (V2::AccPairsU, "uadalp")] {
                forms.push((two(op, l, a, b), format!("{} {}, {}", name, vt(a, l + 1, false), vt(b, l, false))));
            }
        }
        for l in 0..4 {
            for (p, name) in [(Pick::Even, "uzp1"), (Pick::Odd, "uzp2")] {
                forms.push((pick(p, l, a, b, c), format!("{} {}, {}, {}", name, vt(a, l, false), vt(b, l, false), vt(c, l, false))));
            }
        }
        forms.push((neon::zip_low(a, b, c), format!("zip1 {}, {}, {}", vt(a, 2, true), vt(b, 2, true), vt(c, 2, true))));
        for k in [0, 1, 5, 10, 15] {
            forms.push((ext(a, b, c, k), format!("ext {}, {}, {}, #{}", vt(a, 0, false), vt(b, 0, false), vt(c, 0, false), k)));
        }
    }
    compare("vectors", forms);
}

#[test]
fn shifts_and_lanes_of_vectors_are_encoded_as_clang_does() {
    use neon::*;
    let mut forms = Vec::new();
    for (a, b, _) in vectors() {
        let g = b - V0;
        for l in 0..4u8 {
            let width = 8 << l;
            for k in 0..width {
                let (to, from) = (vt(a, l, false), vt(b, l, false));
                forms.push((shl(l, a, b, k), format!("shl {}, {}, #{}", to, from, k)));
                forms.push((shr(true, l, a, b, k + 1), format!("sshr {}, {}, #{}", to, from, k + 1)));
                forms.push((shr(false, l, a, b, k + 1), format!("ushr {}, {}, #{}", to, from, k + 1)));
                if l < 3 {
                    let (half, wide) = (vt(a, l, true), vt(b, l + 1, false));
                    for (round, name) in [(false, "shrn"), (true, "rshrn")] {
                        forms.push((shr_narrow(round, false, l, a, b, k + 1), format!("{name} {half}, {wide}, #{}", k + 1)));
                        forms.push((shr_narrow(round, true, l, a, b, k + 1), format!("{name}2 {to}, {wide}, #{}", k + 1)));
                    }
                }
            }
            let name = ["b", "h", "s", "d"][l as usize];
            let general = if l == 3 { r(g) } else { w(g) };
            forms.push((dup(l, a, g), format!("dup {}, {}", vt(a, l, false), general)));
            for k in 0..16 >> l {
                forms.push((ins(l, a, k, g), format!("ins v{}.{}[{}], {}", a - V0, name, k, general)));
                forms.push((dup_lane(l, a, b, k), format!("dup {}, v{}.{}[{}]", vt(a, l, false), g, name, k)));
                forms.push((load_lane(l, a, k, g), format!("ld1 {{ v{}.{} }}[{}], [{}]", a - V0, name, k, rs(g))));
                for j in 0..16 >> l {
                    forms.push((ins_lane(l, a, k, b, j), format!("mov v{}.{}[{}], v{}.{}[{}]", a - V0, name, k, g, name, j)));
                }
            }
            let to = a - V0;
            if l < 3 {
                forms.push((neon::first(true, l, to, b), format!("smov {}, v{}.{}[0]", r(to), g, name)));
                forms.push((neon::first(false, l, to, b), format!("umov {}, v{}.{}[0]", w(to), g, name)));
            } else {
                forms.push((neon::first(true, l, to, b), format!("fmov {}, d{}", r(to), g)));
            }
        }
        forms.push((upper_float(a, b), format!("mov {}, v{}.d[1]", d(a), g)));
        forms.push((upper(a - V0, b), format!("umov {}, v{}.d[1]", r(a - V0), g)));
    }
    for (a, b) in [(0, 1), (31, 0), (0, 31), (21, 10), (10, 21)] {
        let [first, second] = zeros_below(a, b);
        forms.push((first, format!("rbit {}, {}", r(a), r(b))));
        forms.push((second, format!("clz {}, {}", r(a), r(a))));
    }
    compare("lanes", forms);
}

#[test]
fn loads_and_stores_of_vectors_are_encoded_as_clang_does() {
    use neon::*;
    let mut forms = Vec::new();
    for (t, u, n) in [(32, 33, 0), (63, 32, 30), (32, 63, 1), (53, 42, 21), (42, 53, 10)] {
        for (load, op) in [(true, "ldr"), (false, "str")] {
            for s in 0..5u8 {
                let z = 1i64 << s;
                for k in [0, z, 5 * z, 255, 256 * z, 1365 * z, 2730 * z, 4095 * z, -1, -z, -171, -256, 1, 85, 170] {
                    if !offset(s, k) {
                        continue;
                    }
                    let scaled = k >= 0 && k % z == 0;
                    let op = if scaled { op.to_string() } else { op.replace("r", "ur").replace("sturr", "stur").replace("ldurr", "ldur") };
                    forms.push((
                        access(load, s, t, n, k),
                        format!("{} {}{}, [{}, #{}]", op, ["b", "h", "s", "d", "q"][s as usize], t - V0, rs(n), k),
                    ));
                }
            }
            for k in [0, 16, 336, 1008, -16, -688, -1024] {
                assert!(neon::pair_offset(k));
                let op = if load { "ldp" } else { "stp" };
                forms.push((neon::pair(load, t, u, n, k), format!("{} q{}, q{}, [{}, #{}]", op, t - V0, u - V0, rs(n), k)));
            }
        }
    }
    for k in [-1025, -1008 - 1, 1, 8, 1024] {
        assert!(!neon::pair_offset(k));
    }
    for (s, k) in [(4, 65536), (4, 257), (4, -257), (3, 32768), (3, 260), (0, 4096)] {
        assert!(!offset(s, k));
    }
    compare("vector-memory", forms);
}

/// The constants that one instruction makes: what it gives is computed here as the processor does.
#[test]
fn constants_of_vectors_are_encoded_as_clang_does() {
    let mut forms = Vec::new();
    let mut made = 0;
    let mut ask = |k: u64, text: Option<String>| {
        let word = neon::constant(V0 + 21, k);
        assert_eq!(word.is_some(), text.is_some(), "{:#x}", k);
        if let (Some(word), Some(text)) = (word, text) {
            made += 1;
            forms.push((word, text));
        }
    };
    for b in [0u64, 1, 0x55, 0xAA, 0x80, 0xFF] {
        ask(b * 0x0101_0101_0101_0101, Some(format!("movi v21.16b, #{}", b)));
    }
    for b in [1u64, 0x55, 0xAA, 0x80] {
        for up in [0, 8] {
            ask((b << up) * 0x0001_0001_0001_0001, Some(format!("movi v21.8h, #{}, lsl #{}", b, up)));
            ask(!((b << up) * 0x0001_0001_0001_0001), Some(format!("mvni v21.8h, #{}, lsl #{}", b, up)));
        }
        for up in [0, 8, 16, 24] {
            ask((b << up) * 0x0000_0001_0000_0001, Some(format!("movi v21.4s, #{}, lsl #{}", b, up)));
            ask(!((b << up) * 0x0000_0001_0000_0001), Some(format!("mvni v21.4s, #{}, lsl #{}", b, up)));
        }
    }
    for k in [0xFFFF_FFFFu64, 0xFF, 0xFF00_0000_0000_0000, 0x00FF_00FF_FF00_FF00, 0xFFFF_FFFF_0000_0000] {
        ask(k, Some(format!("movi v21.2d, #{:#x}", k)));
    }
    for f in [1.0, -1.0, 0.5, 31.0, -0.125, 1.9375] {
        ask(f64::to_bits(f), Some(format!("fmov v21.2d, #{:?}", f)));
        // Of some only the highest byte is not 0.
        let single = f32::to_bits(f as f32);
        let text = if single << 8 == 0 { format!("movi v21.4s, #{}, lsl #24", single >> 24) } else { format!("fmov v21.4s, #{:?}", f) };
        ask(u64::from(single) * 0x0000_0001_0000_0001, Some(text));
    }
    // What needs an integer register.
    for k in [
        0x0102_0304_0506_0708,
        0x0101_0101_0101_0100,
        0x1234_1234_1234_1234,
        1,
        1 << 63,
        f64::to_bits(0.1),
        0x3DCC_CCCD_3DCC_CCCD,
        0x0001_0101_0001_0101,
    ] {
        ask(k, None);
    }
    assert_eq!(made, 6 + 4 * 12 + 5 + 12);
    compare("vector-constants", forms);
}

#[test]
fn sums_with_any_constant_take_the_steps_they_need() {
    for (k, words) in
        [(0, 0), (1, 1), (-1, 1), (4095, 1), (4096, 1), (4097, 2), (-4097, 2), (0xFF_FFFF, 2), (0x100_0000, 2), (-0x123_4568, 3)]
    {
        let mut a = Asm::new(Reach::FULL);
        a.add_imm(SP, SP, k);
        assert_eq!(a.words.len(), words, "{}", k);
    }
    let mut a = Asm::new(Reach::FULL);
    a.add_imm(1, SP, 0);
    assert_eq!(a.words, [addsub_imm(false, false, 1, SP, 0)]);
}

/// Loops at multiples of 16 bytes, wherever other things grow.
#[test]
fn padding_follows_what_grows_before_it() {
    let mut a = Asm::new(Reach { branch: 8, ..Reach::FULL });
    let (l, far) = (a.label(), a.label());
    a.jump_if(Cc::Eq, far);
    a.align(16);
    a.bind(l);
    a.puts([1, 2, 3]);
    a.jump(l);
    a.bind(far);
    let code = a.finish(0x4000, 1 << 20, |_| 0).unwrap();
    let words: Vec<u32> = code.chunks(4).map(|w| u32::from_le_bytes(w.try_into().unwrap())).collect();
    assert_eq!(words, [b_cond(Cc::Ne, 2), b(false, 7), NOP, NOP, 1, 2, 3, b(false, -3)]);
}
