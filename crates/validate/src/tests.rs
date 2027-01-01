//! Small functions in bytes, right ones and ones with one thing wrong.

use crate::*;

mod exact;
mod steps;
mod tries;

const ORIGIN: u64 = 0x40_0000;
/// Registers of x86-64.
const RAX: u8 = 0;
const RCX: u8 = 1;
const RSI: u8 = 6;
const RDI: u8 = 7;

fn hex(text: &str) -> Vec<u8> {
    text.split_whitespace().map(|b| u8::from_str_radix(b, 16).unwrap()).collect()
}

fn block(insts: Vec<Inst>, end: End) -> Block {
    Block { params: Vec::new(), insts, end }
}

fn inst(does: Does, args: &[Value], results: &[Value]) -> Inst {
    Inst {
        does,
        args: args.iter().map(|v| Arg::Value(*v)).collect(),
        results: results.to_vec().into(),
        compares: false,
        test: None,
        memory: Memory::Nothing,
        is: None,
        loose: 0,
        count: None,
        word: None,
        same: None,
        beside: 0,
        stops: None,
        steps: &[],
        words: &[],
        meaning: meaning::Meaning::Elsewhere,
        touches: Touches { memory: true, size: true },
    }
}

fn reg(rs: &[u8]) -> Vec<Place> {
    rs.iter().map(|r| Place::Reg(*r)).collect()
}

/// Code in parts: `(text, is it an instruction or the end)`. The others are moves.
struct Code {
    bytes: Vec<u8>,
    parts: Vec<(u64, u64)>,
}

fn code(start: u64, parts: &[(&str, bool)]) -> Code {
    let mut c = Code { bytes: Vec::new(), parts: Vec::new() };
    for (text, told) in parts {
        let from = start + c.bytes.len() as u64;
        c.bytes.extend(hex(text));
        if *told {
            c.parts.push((from, start + c.bytes.len() as u64));
        }
    }
    c
}

/// A function of one block. `places`: the operands and results of each instruction and of the end.
fn simple(number: u32, start: u64, c: &Code, source: Function, at: [Vec<Place>; 2], places: Vec<[Vec<Place>; 2]>) -> Compiled {
    let [params, results] = at;
    assert_eq!(places.len(), c.parts.len());
    let points = c.parts.iter().zip(places).zip(0..).map(|(((from, to), [args, results]), first)| Point {
        block: 0,
        first,
        count: 1,
        from: *from,
        to: *to,
        args: List::from(args),
        results: List::from(results),
    });
    Compiled { number, start, params, results: Some(results), blocks: vec![Some(start)], points: points.collect(), source }
}

fn image<'a>(arch: Arch, code: &'a [u8], functions: Vec<Compiled>) -> Image<'a> {
    Image {
        arch,
        origin: ORIGIN,
        code,
        functions,
        ends: vec![],
        exits: vec![],
        routines: vec![],
        leaves: vec![],
        stubs: vec![],
        overflow: None,
        always: if arch == Arch::Arm64 { vec![28, 29] } else { vec![] },
        below: if arch == Arch::Arm64 { 0 } else { 128 },
        secret: (None, 0),
        secret_words: 0,
        memory: (None, 0),
        gs: false,
        runtime: Runtime::default(),
    }
}

/// `g(x) = x + 1`, then `f(x, y) = g(x) + y`, as `g` and `f` are written here.
fn caller(arch: Arch, g: &[(&str, bool)], f: &[(&str, bool)], ret: u8, args: [u8; 2], y_at: u8) -> Result<Report, Fault> {
    let g = code(ORIGIN, g);
    let start = ORIGIN + g.bytes.len() as u64;
    let f = code(start, f);
    let bytes = [&g.bytes[..], &f.bytes].concat();
    let leaf = Function {
        name: "g".into(),
        words: vec![1; 2],
        params: vec![0],
        blocks: vec![block(vec![inst(Does::Compute, &[0], &[1])], End::Ret(vec![Arg::Value(1)]))],
    };
    let calls = vec![inst(Does::Call(0), &[0], &[2]), inst(Does::Compute, &[2, 1], &[3])];
    let whole =
        Function { name: "f".into(), words: vec![1; 4], params: vec![0, 1], blocks: vec![block(calls, End::Ret(vec![Arg::Value(3)]))] };
    let (x, r) = (reg(&args[..1]), reg(&[ret]));
    let none = || [vec![], vec![]];
    let functions = vec![
        simple(0, ORIGIN, &g, leaf, [x.clone(), r.clone()], vec![[r.clone(), r.clone()], none()]),
        simple(1, start, &f, whole, [reg(&args), r.clone()], vec![[x, r.clone()], [reg(&[ret, y_at]), r], none()]),
    ];
    check(&image(arch, &bytes, functions))
}

/// The bytes of `f` for x86-64, whose call goes back to the start of the program.
fn x86(g: &[(&str, bool)], before: &str, y_at: (u8, &str), after: &str) -> Result<Report, Fault> {
    let to = |parts: &[&str]| parts.iter().map(|p| hex(p).len() as i32).sum::<i32>();
    let g_size: i32 = g.iter().map(|(p, _)| hex(p).len() as i32).sum();
    let d = -(g_size + to(&[before]) + 5);
    let call = format!("e8 {}", d.to_le_bytes().map(|b| format!("{b:02x}")).join(" "));
    caller(Arch::X86_64, g, &[(before, false), (&call, true), (y_at.1, true), (after, true)], RAX, [RDI, RSI], y_at.0)
}

const G: [(&str, bool); 3] = [("48 89 f8", false), ("48 83 c0 01", true), ("c3", true)];
/// `add rax, rsi`
const FROM_RSI: (u8, &str) = (RSI, "48 01 f0");
/// `add rax, rbx`
const FROM_RBX: (u8, &str) = (3, "48 01 d8");

fn fails(r: Result<Report, Fault>, with: &str) {
    match r {
        Ok(_) => panic!("nothing found instead of: {with}"),
        Err(e) => assert!(e.to_string().contains(with), "{e}\ninstead of: {with}"),
    }
}

#[test]
fn a_call_leaves_what_the_code_of_the_other_function_does_not_write() {
    let report = x86(&G, "", FROM_RSI, "c3").unwrap();
    assert_eq!((report.functions, report.instructions), (2, 5));
    // `g` clears rsi as well, on its way out: the fault of an allocator that takes too little for destroyed.
    let more = [G[0], G[1], ("31 f6 c3", true)];
    fails(x86(&more, "", FROM_RSI, "c3"), "`f`");
}

#[test]
fn a_register_of_the_caller_is_saved_and_given_back() {
    x86(&G, "53 48 89 f3", FROM_RBX, "5b c3").unwrap();
    // Never saved.
    fails(x86(&G, "48 89 f3", FROM_RBX, "c3"), "rbx belongs to the caller");
    // Saved, and another register gets it.
    fails(x86(&G, "53 48 89 f3", FROM_RBX, "59 c3"), "rbx belongs to the caller");
    // Not taken from the stack.
    fails(x86(&G, "53 48 89 f3", FROM_RBX, "c3"), "stack pointer");
}

#[test]
fn arguments_and_results_are_where_the_other_side_has_them() {
    // `g` takes its argument from rcx.
    fails(x86(&[("48 89 c8", false), G[1], G[2]], "", FROM_RSI, "c3"), "`g`");
    // The argument of `f` is lost before the call: `mov rdi, rsi`.
    fails(x86(&G, "48 89 f7", FROM_RSI, "c3"), "operand 0");
    // The result is: `mov rax, rsi` behind the sum.
    fails(x86(&G, "", FROM_RSI, "48 89 f0 c3"), "result 0");
    // The sum is of something else than the emitter says.
    fails(x86(&G, "", (RSI, "48 01 c8"), "c3"), "it reads rcx");
}

/// `f(x, y) = (y, x)` with the registers of a call, where the two have to change places.
fn swap(moves: &str) -> Result<Report, Fault> {
    swap_in([RAX, RCX], moves)
}

fn swap_in(both: [u8; 2], moves: &str) -> Result<Report, Fault> {
    let c = code(ORIGIN, &[(moves, false), ("c3", true)]);
    let end = End::Ret(vec![Arg::Value(1), Arg::Value(0)]);
    let source = Function { name: "swap".into(), words: vec![1; 2], params: vec![0, 1], blocks: vec![block(vec![], end)] };
    let both = || reg(&both);
    check(&image(Arch::X86_64, &c.bytes, vec![simple(0, ORIGIN, &c, source, [both(), both()], vec![[vec![], vec![]]])]))
}

#[test]
fn moves_at_the_same_time() {
    // By a third register, by the stack, by `xchg`, and floats by three times `xorps`.
    swap("48 89 c2 48 89 c8 48 89 d1").unwrap();
    swap("50 48 89 c8 59").unwrap();
    swap("48 87 c8").unwrap();
    swap_in([16, 17], "0f 57 c1 0f 57 c8 0f 57 c1").unwrap();
    // One after the other, and with one `xor` too few.
    fails(swap("48 89 c8 48 89 c1"), "result 1");
    fails(swap_in([16, 17], "0f 57 c1 0f 57 c8"), "result 0");
    // Only the lower half: `mov edx, eax`.
    fails(swap("89 c2 48 89 c8 48 89 d1"), "result 1");
}

#[test]
fn below_the_stack_a_function_only_touches() {
    // or qword [rsp - 0x1000], 0, as in front of a large frame of a library; and then the exchange.
    swap("48 83 8c 24 00 f0 ff ff 00 48 87 c8").unwrap();
    // With 1, and a store: mov [rsp - 0x1000], rax.
    for writes in ["48 83 8c 24 00 f0 ff ff 01", "48 89 84 24 00 f0 ff ff"] {
        fails(swap(&format!("{writes} 48 87 c8")), "below the end of the stack");
    }
    // Above the function's own part it writes nothing at all: or qword [rsp + 0x10], 0.
    fails(swap("48 83 4c 24 10 00 48 87 c8"), "above its own part of the stack");
}

#[test]
fn the_same_for_arm64() {
    // g: add x0, x0, #1; ret. f: str x30, [sp, #-16]!; bl g; add x0, x0, x1; ldr x30, [sp], #16; ret
    let g = [("", false), ("00 04 00 91", true), ("c0 03 5f d6", true)];
    let f = |before, call, y: (u8, _), after| {
        caller(Arch::Arm64, &g, &[(before, false), (call, true), (y.1, true), (after, true)], 0, [0, 1], y.0)
    };
    let save = "fe 0f 1f f8";
    let call = "fd ff ff 97";
    let (from_x1, back) = ((1, "00 00 01 8b"), "fe 07 41 f8 c0 03 5f d6");
    f(save, call, from_x1, back).unwrap();
    // Without the return address.
    fails(f("1f 20 03 d5", call, from_x1, "c0 03 5f d6"), "return address");
    // y in x19, which nobody saves: mov x19, x1.
    let to_x19 = "fe 0f 1f f8 f3 03 01 aa";
    fails(f(to_x19, "fc ff ff 97", (19, "00 00 13 8b"), back), "x19 belongs to the caller");
    // The caller believes that x9 is kept: mov x9, x1, and g writes it.
    let to_x9 = "fe 0f 1f f8 e9 03 01 aa";
    f(to_x9, "fc ff ff 97", (9, "00 00 09 8b"), back).unwrap();
    let more = [("", false), ("00 04 00 91", true), ("e9 03 1f aa c0 03 5f d6", true)];
    let parts = [(to_x9, false), ("fb ff ff 97", true), ("00 00 09 8b", true), (back, true)];
    fails(caller(Arch::Arm64, &more, &parts, 0, [0, 1], 9), "operand 1");
}

/// `loop(n, x)`: `n` turns of `x = x + x`, with a block for the head and one for the turn.
fn turns(body: &str, places: [u8; 2]) -> Result<Report, Fault> {
    // test rdi, rdi; je out; <body>; jmp head; out: mov rax, rsi; ret
    let body = hex(body);
    let mut bytes = hex("48 85 ff 74");
    bytes.push(body.len() as u8 + 2);
    let head = ORIGIN;
    let turn = ORIGIN + bytes.len() as u64;
    bytes.extend(&body);
    let jump = ORIGIN + bytes.len() as u64;
    bytes.extend([0xEB, (head as i64 - jump as i64 - 2) as u8]);
    let out = ORIGIN + bytes.len() as u64;
    bytes.extend(hex("48 89 f0 c3"));
    let v = Arg::Value;
    let edge = |to, args| Edge { to, args };
    let source = Function {
        name: "turns".into(),
        words: vec![1; 6],
        params: vec![0, 1],
        blocks: vec![
            block(vec![], End::Jump(edge(1, vec![v(0), v(1)]))),
            Block {
                params: vec![2, 3],
                insts: vec![],
                end: End::Branch {
                    args: vec![v(2), Arg::Const(0)],
                    edges: [edge(3, vec![]), edge(2, vec![])],
                    known: None,
                    test: None,
                    real: None,
                },
            },
            block(vec![inst(Does::Compute, &[3], &[4]), inst(Does::Compute, &[2], &[5])], End::Jump(edge(1, vec![v(5), v(4)]))),
            block(vec![], End::Ret(vec![v(3)])),
        ],
    };
    let point = |block, first, from, to, args, results| Point {
        block,
        first,
        count: 1,
        from,
        to,
        args: List::from(args),
        results: List::from(results),
    };
    let points = vec![
        point(0, 0, head, head, vec![], vec![]),
        point(1, 0, head, turn, vec![Place::Reg(RDI), Place::Const([0, 0])], vec![]),
        point(2, 0, turn, turn + 3, reg(&[RSI]), reg(&[places[0]])),
        point(2, 1, turn + 3, turn + 7, reg(&[RDI]), reg(&[places[1]])),
        point(2, 2, jump, out, vec![], vec![]),
        point(3, 0, out + 3, out + 4, vec![], vec![]),
    ];
    let blocks = vec![Some(head), Some(head), Some(turn), Some(out)];
    let f = Compiled { number: 0, start: ORIGIN, params: reg(&[RDI, RSI]), results: Some(reg(&[RAX])), blocks, points, source };
    check(&image(Arch::X86_64, &bytes, vec![f]))
}

#[test]
fn each_turn_of_a_loop_begins_with_the_same_places() {
    // add rsi, rsi; sub rdi, 1
    turns("48 01 f6 48 83 ef 01", [RSI, RDI]).unwrap();
    // The register of `n` is written behind that: xor edi, edi.
    fails(turns("48 01 f6 48 83 ef 01 31 ff", [RSI, RDI]), "operand 0");
    // x is lost at the end of the first turn, by mov rsi, rdi: the second one does not find it.
    fails(turns("48 01 f6 48 83 ef 01 48 89 fe", [RSI, RDI]), "is v3, which is not in rsi");
}

/// `loop(a, b)` that begins with `x` for both: turns of `b = a + b` until `a` is 0, and then `b`, which `last` moves to rax.
fn apart(last: &str) -> Result<Report, Fault> {
    // mov rsi, rdi; head: test rdi, rdi; je out; add rsi, rdi; jmp head; out: <last>; ret
    let bytes = hex(&format!("48 89 fe 48 85 ff 74 05 48 01 fe eb f6 {last} c3"));
    let [head, turn, jump, out] = [3, 8, 11, 13].map(|k| ORIGIN + k);
    let v = Arg::Value;
    let edge = |to, args| Edge { to, args };
    let source = Function {
        name: "apart".into(),
        words: vec![1; 4],
        params: vec![0],
        blocks: vec![
            block(vec![], End::Jump(edge(1, vec![v(0), v(0)]))),
            Block {
                params: vec![1, 2],
                insts: vec![],
                end: End::Branch {
                    args: vec![v(1), Arg::Const(0)],
                    edges: [edge(3, vec![]), edge(2, vec![])],
                    known: None,
                    test: None,
                    real: None,
                },
            },
            block(vec![inst(Does::Compute, &[2, 1], &[3])], End::Jump(edge(1, vec![v(1), v(3)]))),
            block(vec![], End::Ret(vec![v(2)])),
        ],
    };
    let point = |block, first, from, to, args, results| Point {
        block,
        first,
        count: 1,
        from,
        to,
        args: List::from(args),
        results: List::from(results),
    };
    let points = vec![
        point(0, 0, head, head, vec![], vec![]),
        point(1, 0, head, turn, vec![Place::Reg(RDI), Place::Const([0, 0])], vec![]),
        point(2, 0, turn, jump, reg(&[RSI, RDI]), reg(&[RSI])),
        point(2, 1, jump, out, vec![], vec![]),
        point(3, 0, out + 3, out + 4, vec![], vec![]),
    ];
    let blocks = vec![Some(ORIGIN), Some(head), Some(turn), Some(out)];
    let f = Compiled { number: 0, start: ORIGIN, params: reg(&[RDI]), results: Some(reg(&[RAX])), blocks, points, source };
    check(&image(Arch::X86_64, &bytes, vec![f]))
}

#[test]
fn values_that_are_the_same_at_first_only_are_told_apart() {
    // mov rax, rsi
    apart("48 89 f0").unwrap();
    // mov rax, rdi, which is right as long as the loop has not turned.
    fails(apart("48 89 f8"), "is v2, which is not in rax");
}

/// `f(x)`, one instruction of the graph from one register to another.
fn alone(text: &str, from: u8, to: u8) -> Result<Report, Fault> {
    let c = code(ORIGIN, &[(text, true), ("c3", true)]);
    let blocks = vec![block(vec![inst(Does::Compute, &[0], &[1])], End::Ret(vec![Arg::Value(1)]))];
    let source = Function { name: "alone".into(), words: vec![1; 2], params: vec![0], blocks };
    let f = simple(0, ORIGIN, &c, source, [reg(&[from]), reg(&[to])], vec![[reg(&[from]), reg(&[to])], [vec![], vec![]]]);
    check(&image(Arch::X86_64, &c.bytes, vec![f]))
}

#[test]
fn a_scalar_with_one_operand_reads_one_register() {
    // cvtsd2ss xmm15, xmm0, and with VEX, where a third register gives the bits above the result; the same for sqrtsd.
    // The first two are floats of 32 bits, so cvtss2sd xmm15, xmm15 follows, without which the result is not whole.
    for text in ["f2 44 0f 5a f8 f3 45 0f 5a ff", "c5 03 5a f8 f3 45 0f 5a ff", "f2 44 0f 51 f8", "c5 03 51 f8"] {
        alone(text, 16, 31).unwrap();
    }
    fails(alone("f2 44 0f 5a f8", 16, 31), "not a whole word");
    // vaddsd xmm15, xmm15, xmm0
    fails(alone("c5 03 58 f8", 16, 31), "it reads xmm15, where no operand is");
}

/// `f(p, i, x)` with one store of `x` at `p + 8 i + 16`, or a load from there into rax.
fn access(text: &str, bytes: u16, load: bool) -> Result<Report, Fault> {
    access_in(false, text, bytes, load)
}

/// The same, in a library if `gs`.
fn access_in(gs: bool, text: &str, bytes: u16, load: bool) -> Result<Report, Fault> {
    access_at((None, 0x100), gs, text, bytes, load)
}

/// The same, in the memory at `memory`. If that is in a register, `p` is 0 and not there.
fn access_at(memory: (Option<Reg>, i64), gs: bool, text: &str, bytes: u16, load: bool) -> Result<Report, Fault> {
    let c = code(ORIGIN, &[(text, true), ("c3", true)]);
    let (does, results, places) = if load { (Does::Compute, vec![3], reg(&[RAX])) } else { (Does::Effect, vec![], vec![]) };
    let v = Arg::Value;
    let value = (!load && bytes == 8).then_some(v(2));
    let (base, place) = if memory.0.is_some() { (Arg::Const(0), Place::Const([0; 2])) } else { (v(0), Place::Reg(RDI)) };
    let at = Access {
        base,
        index: v(1),
        shift: 3,
        disp: 16,
        bytes,
        extend: if bytes < 8 { Extend::Sign } else { Extend::Whole },
        load,
        store: !load,
        value,
        shared: false,
    };
    let mut args = vec![base, v(1)];
    args.extend((!load).then_some(v(2)));
    let one =
        Inst { args: args.into(), results: results.clone().into(), memory: Memory::Access(Box::new(at)), loose: 1, ..inst(does, &[], &[]) };
    let end = End::Ret(results.iter().map(|r| v(*r)).collect());
    let source = Function { name: "access".into(), words: vec![1; 4], params: vec![0, 1, 2], blocks: vec![block(vec![one], end)] };
    let mut from = reg(if load { &[RDI, RSI] } else { &[RDI, RSI, RCX] });
    from[0] = place;
    let f = simple(0, ORIGIN, &c, source, [reg(&[RDI, RSI, RCX]), places.clone()], vec![[from, places], [vec![], vec![]]]);
    let mut image = image(Arch::X86_64, &c.bytes, vec![f]);
    (image.memory, image.gs) = (memory, gs);
    image.always.extend(memory.0);
    check(&image)
}

#[test]
fn memory_is_touched_where_the_graph_does() {
    // mov [rdi + 8 * rsi + 0x110], rcx, and mov rax from there
    let (store, load) = ("48 89 8c f7 10 01 00 00", "48 8b 84 f7 10 01 00 00");
    access(store, 8, false).unwrap();
    access(load, 8, true).unwrap();
    // Eight bytes further, without the scale, and with the registers in the other order.
    for wrong in ["48 89 8c f7 18 01 00 00", "48 89 8c 37 10 01 00 00", "48 89 8c fe 10 01 00 00"] {
        fails(access(wrong, 8, false), "writes 8 bytes in memory where the graph does not");
    }
    fails(access("48 8b 84 f7 18 01 00 00", 8, true), "reads 8 bytes in memory where the graph does not");
    // One of eight bytes where the graph has one of four, and the other way round.
    fails(access(store, 4, false), "writes 8 bytes in memory where the graph does not");
    fails(access("89 8c f7 10 01 00 00", 8, false), "does not read or write all");
    // The pointer instead of the value, and nothing.
    fails(access("48 89 bc f7 10 01 00 00", 8, false), "does not write v2 to memory");
    fails(access("90", 8, false), "does not read or write all");
}

#[test]
fn a_comparison_outlasts_an_instruction_with_jumps_inside() {
    // cmp x0, #0; then the quotient of both: cbnz x1, .+8; <inside>; sdiv x2, x0, x1; then b.le .+8; ret; ret
    let after = |inside: &str| {
        let parts = [("1f 00 00 f1", false), (&*format!("41 00 00 b5 {inside} 02 0c c1 9a"), true), ("4d 00 00 54", true)];
        let c = code(ORIGIN, &[&parts[..], &[("c0 03 5f d6", true); 2]].concat());
        let edge = |to| Edge { to, args: vec![] };
        let args = vec![Arg::Value(0), Arg::Const(0)];
        let test = Some(Test { and: false, is: Is::LessOrSame, made: false });
        let first =
            block(vec![inst(Does::Compute, &[0, 1], &[2])], End::Branch { args, edges: [edge(2), edge(1)], known: None, test, real: None });
        let back = || block(vec![], End::Ret(vec![Arg::Value(2)]));
        let source = Function { name: "after".into(), words: vec![1; 3], params: vec![0, 1], blocks: vec![first, back(), back()] };
        let places = [
            (0, 0, reg(&[0, 1]), reg(&[2])),
            (0, 1, vec![Place::Reg(0), Place::Const([0, 0])], vec![]),
            (1, 0, vec![], vec![]),
            (2, 0, vec![], vec![]),
        ];
        let points = places.into_iter().zip(&c.parts);
        let points = points.map(|((block, first, args, results), (from, to))| Point {
            block,
            first,
            count: 1,
            from: *from,
            to: *to,
            args: args.into(),
            results: results.into(),
        });
        let blocks = [ORIGIN, c.parts[2].0, c.parts[3].0].map(Some).to_vec();
        let f =
            Compiled { number: 0, start: ORIGIN, params: reg(&[0, 1]), results: Some(reg(&[2])), blocks, points: points.collect(), source };
        check(&image(Arch::Arm64, &c.bytes, vec![f]))
    };
    // nop, and cmp x1, #1
    after("1f 20 03 d5").unwrap();
    fails(after("3f 04 00 f1"), "goes by a comparison, and the last one was not of operand 0");
}

#[test]
fn a_copy_of_one_word_to_all_of_a_register_reads_one() {
    // vpbroadcastq, vpbroadcastd and vbroadcasti128 ymm0, [rdi + 8 * rsi + 0x110]
    let load = |text, bytes| {
        let mut step = crate::machine::Step::default();
        crate::x86::decode(&hex(text), ORIGIN, false, &mut step).unwrap();
        assert_eq!(step.load.map(|x| x.1), Some(bytes), "{text}");
    };
    load("c4 e2 7d 59 84 f7 10 01 00 00", 8);
    load("c4 e2 7d 58 84 f7 10 01 00 00", 4);
    load("c4 e2 7d 5a 84 f7 10 01 00 00", 16);
    // vpmovsxdq: four halves of words.
    load("c4 e2 7d 25 84 f7 10 01 00 00", 16);
}

#[test]
fn memory_is_relative_to_the_register_that_has_its_address() {
    let of = |text: &str, load| access_at((Some(15), 0), false, text, 8, load);
    // mov [r15 + 8 * rsi + 0x10], rcx, and mov rax from there
    of("49 89 4c f7 10", false).unwrap();
    of("49 8b 44 f7 10", true).unwrap();
    // Eight bytes further, without r15, and with r15 scaled and not the operand.
    for wrong in ["49 89 4c f7 18", "48 89 0c f5 10 00 00 00", "4a 89 4c fe 10"] {
        fails(of(wrong, false), "writes 8 bytes in memory where the graph does not");
    }
    fails(of("48 8b 04 f5 10 00 00 00", true), "reads 8 bytes in memory where the graph does not");
    // Relative to rdi.
    fails(of("48 89 4c f7 10", false), "rdi");
}

#[test]
fn memory_of_a_library_is_in_its_segment() {
    for (plain, load) in [("48 89 8c f7 10 01 00 00", false), ("48 8b 84 f7 10 01 00 00", true)] {
        let own = format!("65 {plain}");
        access_in(true, &own, 8, load).unwrap();
        fails(access_in(true, plain, 8, load), "in memory where the graph does not");
        fails(access(&own, 8, load), "in memory where the graph does not");
        // Relative to `fs`.
        fails(access_in(true, &format!("64 {plain}"), 8, load), "in memory where the graph does not");
    }
    // mov gs:[rsp], rcx, which is not the stack.
    fails(access_in(true, "65 48 89 0c 24", 8, false), "looks for the stack in the segment");
}

#[test]
fn what_nobody_knows_is_an_error() {
    // cpuid, which no code of the compiler for a function has.
    fails(swap("0f a2"), "swap");
    // An instruction that ends behind the code.
    let c = code(ORIGIN, &[("48", true)]);
    let source = Function { name: "cut".into(), words: vec![], params: vec![], blocks: vec![block(vec![], End::Ret(vec![]))] };
    let f = simple(0, ORIGIN, &c, source, [vec![], vec![]], vec![[vec![], vec![]]]);
    fails(check(&image(Arch::X86_64, &c.bytes, vec![f])), "cut");
}

/// `f(x, y, z) = (if x < y { z } else { x }) after x < y`, whose choice uses the comparison again. `set` makes the first
/// of the two numbers, in rcx.
fn twice(set: &str, choice: &str) -> Result<Report, Fault> {
    let c = code(ORIGIN, &[(set, true), (choice, true), ("c3", true)]);
    let test = Some(Test { and: false, is: Is::Less, made: false });
    let one = |args: &[Value], result| Inst { compares: true, test, ..inst(Does::Compute, args, &[result]) };
    let insts = vec![one(&[0, 1], 3), one(&[0, 1, 2, 0], 4)];
    let end = End::Ret(vec![Arg::Value(3), Arg::Value(4)]);
    let source = Function { name: "twice".into(), words: vec![1; 5], params: vec![0, 1, 2], blocks: vec![block(insts, end)] };
    const RDX: u8 = 2;
    let places = vec![[reg(&[RDI, RSI]), reg(&[RCX])], [reg(&[RDI, RSI, RDX, RDI]), reg(&[RAX])], [vec![], vec![]]];
    let f = simple(0, ORIGIN, &c, source, [reg(&[RDI, RSI, RDX]), reg(&[RCX, RAX])], places);
    check(&image(Arch::X86_64, &c.bytes, vec![f]))
}

#[test]
fn a_comparison_is_used_again_only_while_the_flags_are_there() {
    // cmp rdi, rsi; setl cl; movzx ecx, cl, and then mov rax, rdi; cmovl rax, rdx
    let (set, choice) = ("48 39 f7 0f 9c c1 0f b6 c9", "48 89 f8 48 0f 4c c2");
    twice(set, choice).unwrap();
    // A register becomes 0 in between by xor r8d, r8d; and by mov r8d, 0, which leaves the flags alone.
    fails(twice(set, &format!("45 31 c0 {choice}")), "the last one was not of operand 0");
    twice(set, &format!("41 b8 00 00 00 00 {choice}")).unwrap();
    // The comparison was of rdi with rdx.
    fails(twice("48 39 d7 0f 9c c1 0f b6 c9", choice), "it reads rdx");
}

#[test]
fn a_condition_is_that_of_the_graph() {
    let (set, choice) = ("48 39 f7 0f 9c c1 0f b6 c9", "48 89 f8 48 0f 4c c2");
    // The same with the operands exchanged: cmp rsi, rdi; setg cl, and cmovg. And with the opposite: mov rax, rdx;
    // cmovge rax, rdi.
    twice("48 39 fe 0f 9f c1 0f b6 c9", "48 89 f8 48 0f 4f c2").unwrap();
    twice(set, "48 89 d0 48 0f 4d c7").unwrap();
    // setge, setb, and setl with the operands exchanged.
    fails(twice("48 39 f7 0f 9d c1 0f b6 c9", choice), "the wrong one of two values");
    fails(twice("48 39 f7 0f 92 c1 0f b6 c9", choice), "not the condition of the graph");
    fails(twice("48 39 fe 0f 9c c1 0f b6 c9", choice), "not the condition of the graph");
    // cmovge, cmovle, and cmovl with the values exchanged.
    fails(twice(set, "48 89 f8 48 0f 4d c2"), "the wrong one of two values");
    fails(twice(set, "48 89 f8 48 0f 4e c2"), "not the condition of the graph");
    fails(twice(set, "48 89 d0 48 0f 4c c7"), "the wrong one of two values");
    // The sign alone: sets, cmovs.
    fails(twice("48 39 f7 0f 98 c1 0f b6 c9", choice), "a condition that nobody knows");
    fails(twice(set, "48 89 f8 48 0f 48 c2"), "a condition that nobody knows");
    // Half of the bits: cmp edi, esi.
    fails(twice("39 f7 0f 9c c1 0f b6 c9", choice), "nobody knows");
}

/// The answer to `a is b`, or with `and` to `(a & b) is 0`.
fn answer((and, a, b, is): (bool, u64, u64, Is)) -> bool {
    let (a, b) = if and { (a & b, 0) } else { (a, b) };
    // As the code itself has it, and once more.
    assert_eq!(is.holds(a, b), other_answer(a, b, is));
    is.holds(a, b)
}

fn other_answer(a: u64, b: u64, is: Is) -> bool {
    let (x, y) = (a as i64, b as i64);
    match is {
        Is::Same => a == b,
        Is::Different => a != b,
        Is::Less => x < y,
        Is::LessOrSame => x <= y,
        Is::More => x > y,
        Is::MoreOrSame => x >= y,
        Is::Below => a < b,
        Is::BelowOrSame => a <= b,
        Is::Above => a > b,
        Is::AboveOrSame => a >= b,
    }
}

#[test]
fn a_question_in_its_plain_form_has_the_same_answer() {
    use crate::machine::{Kind, Tokens};
    const ALL: [Is; 10] = [
        Is::Same,
        Is::Different,
        Is::Less,
        Is::LessOrSame,
        Is::More,
        Is::MoreOrSame,
        Is::Below,
        Is::BelowOrSame,
        Is::Above,
        Is::AboveOrSame,
    ];
    let top = 1 << 63;
    let numbers = [0, 1, 2, 5, top - 1, top, top + 1, u64::MAX - 1, u64::MAX];
    let mut asked = 0;
    for (x, y) in numbers.iter().flat_map(|x| numbers.iter().map(move |y| (*x, *y))) {
        // Which of the two are constants for the validator.
        for known in 0..4 {
            let mut tokens = Tokens::default();
            let mut token = |k, constant: bool| if constant { tokens.of(Kind::Const(k)) } else { tokens.fresh() };
            let (a, b) = (token(x, known & 1 == 1), token(y, known & 2 == 2));
            for (is, and) in ALL.into_iter().flat_map(|is| [(is, false), (is, true)]) {
                for (t, u, k, l) in [(a, b, x, y), (b, a, y, x), (a, a, x, x)] {
                    let (now, c, d, plain) = crate::question::plain(&mut tokens, (and, t, u, is));
                    let value = |t| match tokens.kind(t) {
                        Kind::Const(k) => k,
                        _ if t == a => x,
                        _ => y,
                    };
                    assert_eq!(answer((and, k, l, is)), answer((now, value(c), value(d), plain)), "{is:?} {and} {k:#x} {l:#x}");
                    asked += 1;
                }
                assert_ne!(answer((and, x, y, is)), answer((and, x, y, is.not())));
            }
        }
    }
    assert_eq!(asked, 81 * 4 * 20 * 3);
    // Asked of a constant, too, `test x, x` is `x == 0`.
    let mut tokens = Tokens::default();
    let [x, zero] = [7, 0].map(|k| tokens.of(Kind::Const(k)));
    let forms = [(true, x, x), (false, x, zero)].map(|(and, x, y)| crate::question::plain(&mut tokens, (and, x, y, Is::Same)));
    assert_eq!(forms[0], forms[1]);
}

#[test]
fn what_flags_say_is_lost_where_ways_meet() {
    use crate::machine::How;
    let mut tokens = crate::machine::Tokens::default();
    let mut a = crate::machine::State::default();
    let mut b = a.clone();
    (a.tests, b.tests) = (vec![(How::Whole, 1, 2), (How::Whole, 3, 2)], vec![(How::Whole, 2, 1), (How::Whole, 3, 2)]);
    let same = a.clone();
    a.meet(&same, &mut tokens);
    assert_eq!(a.tests.len(), 2);
    a.meet(&b, &mut tokens);
    assert_eq!(a.tests, [(How::Whole, 3, 2)]);
}

#[test]
fn an_operand_is_not_read_after_something_else_is_there() {
    // The sum of rax, which is what `g` returns, and rsi. The code needs rcx for itself: mov rcx, rax; add rcx, rsi;
    // mov rax, rcx.
    x86(&G, "", (RSI, "48 89 c1 48 01 f1 48 89 c8"), "c3").unwrap();
    // The same with rsi, in which y is: mov rsi, rax; add rsi, rsi; mov rax, rsi.
    fails(x86(&G, "", (RSI, "48 89 c6 48 01 f6 48 89 f0"), "c3"), "it reads rsi as an operand");
    // The divisor is where the upper half of what is divided goes: cqo; idiv rdx,
    // and before the call: mov rdx, rsi.
    fails(x86(&G, "48 89 f2", (2, "48 99 48 f7 fa"), "c3"), "divides by a register");
    // What an instruction makes of an operand may be left there: inc rdi; mov r8, rdi. But not by one that does not read it:
    // xor edi, edi; mov r8, rdi.
    alone("48 ff c7 49 89 f8", RDI, 8).unwrap();
    fails(alone("31 ff 49 89 f8", RDI, 8), "it reads rdi as an operand");
}

/// `f(x) = if x == 0 { x } else { x }` on ARM64, with the branch that reaches far: `cbnz` over a jump by x16 to the
/// second block, `more` in between, and then what fills the room in front of the first block.
fn far(is: Option<Is>, more: &str, target: u8, fill: &str) -> Result<Report, Fault> {
    // cbnz x0, .+20; <more>; adrp x16, .; add x16, x16, #target; br x16; <fill>; first: ret; second: ret
    let bytes = hex(&format!("a0 00 00 b5 {more} 10 00 00 90 10 {:02x} 00 91 00 02 1f d6 {fill} c0 03 5f d6 c0 03 5f d6", 2 | target << 2));
    let [first, second] = [24, 28].map(|k| ORIGIN + k);
    let edge = |to| Edge { to, args: vec![] };
    let end = End::Branch {
        args: vec![Arg::Value(0), Arg::Const(0)],
        edges: [edge(2), edge(1)],
        known: None,
        test: is.map(|is| Test { and: false, is, made: false }),
        real: None,
    };
    let back = || block(vec![], End::Ret(vec![Arg::Value(0)]));
    let source = Function { name: "far".into(), words: vec![1], params: vec![0], blocks: vec![block(vec![], end), back(), back()] };
    let point = |block, from, to, args| Point { block, first: 0, count: 1, from, to, args: List::from(args), results: List::default() };
    let points = vec![
        point(0, ORIGIN, ORIGIN + 20, vec![Place::Reg(0), Place::Const([0, 0])]),
        point(1, first, first + 4, vec![]),
        point(2, second, second + 4, vec![]),
    ];
    let blocks = vec![Some(ORIGIN), Some(first), Some(second)];
    let f = Compiled { number: 0, start: ORIGIN, params: reg(&[0]), results: Some(reg(&[0])), blocks, points, source };
    check(&image(Arch::Arm64, &bytes, vec![f]))
}

#[test]
fn a_branch_over_a_far_jump_ends_in_front_of_what_fills_the_room() {
    const NOP: &str = "1f 20 03 d5";
    far(None, NOP, 28, NOP).unwrap();
    // The far jump goes to the first block too.
    fails(far(None, NOP, 24, NOP), "does not go to every block");
    // mov x0, xzr on the way of the jump, and in front of the first block.
    fails(far(None, "e0 03 1f aa", 28, NOP), "x0");
    fails(far(None, NOP, 28, "e0 03 1f aa"), "goes on behind the end");
    // It is `x == 0` that goes far.
    far(Some(Is::Same), NOP, 28, NOP).unwrap();
    fails(far(Some(Is::Different), NOP, 28, NOP), "where no block begins");
    fails(far(Some(Is::Less), NOP, 28, NOP), "not the condition of the graph");
    // The far jump goes behind both.
    fails(far(None, NOP, 32, NOP), "where no block begins");
}

#[test]
fn a_routine_may_jump_far_to_an_address_that_it_makes() {
    // adrp x16, .; <add>; br x16; mov x9, x1; ret
    let keeps_x9 = |add: &str| {
        let bytes = hex(&format!("10 00 00 90 {add} 00 02 1f d6 e9 03 01 aa c0 03 5f d6"));
        crate::routine::follow(&image(Arch::Arm64, &bytes, vec![]), ORIGIN).map(|kept| kept.has(9 * crate::machine::LANES))
    };
    // add x16, x16, #12, and #16, which is behind the `mov`; and mov x16, x1.
    assert_eq!(keeps_x9("10 32 00 91"), Ok(false));
    assert_eq!(keeps_x9("10 42 00 91"), Ok(true));
    assert!(keeps_x9("f0 03 01 aa").is_err_and(|(at, why)| at == ORIGIN + 8 && why.contains("should call nothing")));
}

/// `f(x) = if x == 0 { x } else { x }` by a table of two distances behind the code. `jump` ends with the jump, and has the
/// four bytes from its start `at` that say how far the table is.
fn by_table(jump: &str, at: usize, distances: [i64; 2]) -> Result<Report, Fault> {
    let mut bytes = hex(jump);
    let blocks = [0, 4].map(|k| bytes.len() as u64 + k);
    // mov rax, rdi; ret
    bytes.extend(hex("48 89 f8 c3 48 89 f8 c3"));
    let table = bytes.len();
    let far = (table - at - 4) as u32;
    bytes[at..at + 4].copy_from_slice(&far.to_le_bytes());
    for (to, more) in blocks.iter().zip(distances) {
        bytes.extend((*to as i64 - table as i64 + more).to_le_bytes());
    }
    let edge = |to| Edge { to, args: vec![] };
    let end = End::Switch { arg: Arg::Value(0), edges: vec![edge(1), edge(2)], exact: true };
    let back = || block(vec![], End::Ret(vec![Arg::Value(0)]));
    let source = Function { name: "by_table".into(), words: vec![1], params: vec![0], blocks: vec![block(vec![], end), back(), back()] };
    let point = |block, from, to, args| Point { block, first: 0, count: 1, from, to, args: List::from(args), results: List::default() };
    let [first, second] = blocks.map(|k| ORIGIN + k);
    let points =
        vec![point(0, ORIGIN, first, reg(&[RDI])), point(1, first + 3, first + 4, vec![]), point(2, second + 3, second + 4, vec![])];
    let blocks = vec![Some(ORIGIN), Some(first), Some(second)];
    let f = Compiled { number: 0, start: ORIGIN, params: reg(&[RDI]), results: Some(reg(&[RAX])), blocks, points, source };
    check(&image(Arch::X86_64, &bytes, vec![f]))
}

#[test]
fn a_table_of_distances() {
    // lea rcx, [rip + table]; add rcx, [rcx + 8 * rdi]; jmp rcx
    let free = ("48 8d 0d 00 00 00 00 48 03 0c f9 ff e1", 3);
    // push rax; lea rax, [rip + table]; add rax, [rax + 8 * rdi]; xchg [rsp], rax; ret
    let kept = ("50 48 8d 05 00 00 00 00 48 03 04 f8 48 87 04 24 c3", 4);
    for (jump, at) in [free, kept] {
        by_table(jump, at, [0, 0]).unwrap();
        fails(by_table(jump, at, [1, 0]), "where no block begins");
        // Both entries go to the second block.
        fails(by_table(jump, at, [4, 0]), "where no block begins");
    }
    // It jumps to rdi, and to the table itself.
    fails(by_table("48 8d 0d 00 00 00 00 48 03 0c f9 ff e7", 3, [0, 0]), "something else than an entry");
    fails(by_table("48 8d 0d 00 00 00 00 48 8b 04 f9 ff e1", 3, [0, 0]), "where no block begins");
    // Without the exchange it returns to what was in rax.
    fails(by_table("50 48 8d 05 00 00 00 00 48 03 04 f8 c3", 4, [0, 0]), "something else than an entry");
}

#[test]
fn a_call_of_c_goes_to_the_code_of_that_function() {
    // `f(x) = c(x)`: call <behind it>; ret; and then that code.
    let calls = |number, param| {
        let c = code(ORIGIN, &[("e8 01 00 00 00", true), ("c3", true)]);
        let bytes = [&c.bytes[..], &hex("c3")].concat();
        let end = End::Ret(vec![Arg::Value(1)]);
        let body = vec![block(vec![inst(Does::Call(5), &[0], &[1])], end)];
        let source = Function { name: "f".into(), words: vec![1; 2], params: vec![0], blocks: body };
        let places = vec![[reg(&[RDI]), reg(&[RAX])], [vec![], vec![]]];
        let f = simple(0, ORIGIN, &c, source, [reg(&[RDI]), reg(&[RAX])], places);
        let mut image = image(Arch::X86_64, &bytes, vec![f]);
        image.stubs = vec![Stub { number, name: "c".into(), start: ORIGIN + 6, params: reg(&[param]), results: reg(&[RAX]) }];
        check(&image)
    };
    calls(5, RDI).unwrap();
    fails(calls(6, RDI), "it calls something else");
    fails(calls(5, RSI), "`c` does not find its arguments");
}

/// A load of `v` from the address in value 0 and `disp` bytes, or a store of it.
fn word(load: bool, v: Value, disp: i64) -> Inst {
    let value = (!load).then_some(Arg::Value(v));
    let at = Access {
        base: Arg::Value(0),
        index: Arg::Const(0),
        shift: 0,
        disp,
        bytes: 8,
        extend: Extend::Whole,
        load,
        store: !load,
        value,
        shared: false,
    };
    let i = if load { inst(Does::Compute, &[0], &[v]) } else { inst(Does::Effect, &[0, v], &[]) };
    Inst { memory: Memory::Access(Box::new(at)), ..i }
}

/// `f(x, y)`, one instruction of the graph from the first two registers to the third one.
fn two(arch: Arch, i: Inst, text: &str, at: [u8; 3], back: &str) -> Result<Report, Fault> {
    let c = code(ORIGIN, &[(text, true), (back, true)]);
    let end = End::Ret(i.results.iter().map(|v| Arg::Value(*v)).collect());
    let result = if i.results.is_empty() { vec![] } else { reg(&at[2..]) };
    let source = Function { name: "two".into(), words: vec![1; 3], params: vec![0, 1], blocks: vec![block(vec![i], end)] };
    let args = || reg(&at[..2]);
    let f = simple(0, ORIGIN, &c, source, [args(), result.clone()], vec![[args(), result], [vec![], vec![]]]);
    check(&image(arch, &c.bytes, vec![f]))
}

/// The same for a sum: on ARM64 `x0 = x0 + x1`, on x86-64 `rax = rax + rsi` or another one that the registers say.
fn sum(arch: Arch, text: &str, at: [u8; 3]) -> Result<Report, Fault> {
    two(arch, inst(Does::Compute, &[0, 1], &[2]), text, at, if arch == Arch::Arm64 { "c0 03 5f d6" } else { "c3" })
}

#[test]
fn a_result_is_written_where_the_next_one_reads_it() {
    // add x0, x0, x1
    sum(Arch::Arm64, "00 00 01 8b", [0, 1, 0]).unwrap();
    // To x9, and no code at all.
    fails(sum(Arch::Arm64, "09 00 01 8b", [0, 1, 0]), "it does not write its result to x0");
    fails(sum(Arch::Arm64, "", [0, 1, 0]), "it does not write its result to x0");
    // lea rcx, [rax + rsi] for rax, and nothing.
    sum(Arch::X86_64, "48 8d 04 30", [RAX, RSI, RAX]).unwrap();
    fails(sum(Arch::X86_64, "48 8d 0c 30", [RAX, RSI, RAX]), "it does not write its result to rax");
    fails(sum(Arch::X86_64, "", [RAX, RSI, RAX]), "it does not write its result to rax");
    // On one of two ways only: test rdi, rdi; je +3; mov rax, rsi.
    let choice = [RDI, RSI, RAX];
    fails(sum(Arch::X86_64, "48 85 ff 74 03 48 89 f0", choice), "it does not write its result to rax on every way");
    // And on both: mov rax, rdi in front of that.
    sum(Arch::X86_64, "48 89 f8 48 85 ff 74 03 48 89 f0", choice).unwrap();
}

#[test]
fn every_operand_is_used() {
    // add rax, rax for rax + rsi, and add x0, x0, x0.
    fails(sum(Arch::X86_64, "48 01 c0", [RAX, RSI, RAX]), "the code does not use operand 1, v1");
    fails(sum(Arch::Arm64, "00 00 00 8b", [0, 1, 0]), "the code does not use operand 1, v1");
    // mov r11, rdi; mov rdi, rsi; lea rax, [rdi + rsi]: the first operand is in r11, and nobody reads that.
    let at = [RDI, RSI, RAX];
    fails(sum(Arch::X86_64, "49 89 fb 48 89 f7 48 8d 04 37", at), "the code does not use operand 0, v0");
    // lea rax, [r11 + rsi] does.
    sum(Arch::X86_64, "49 89 fb 48 89 f7 49 8d 04 33", at).unwrap();
}

#[test]
fn a_store_stores() {
    // mov [rdi], rsi
    let store = |text| two(Arch::X86_64, word(false, 1, 0), text, [RDI, RSI, RAX], "c3");
    store("48 89 37").unwrap();
    fails(store(""), "does not read or write all");
    // mov rax, [rdi], and mov [rdi], rdi
    fails(store("48 8b 07"), "reads 8 bytes in memory where the graph does not");
    fails(store("48 89 3f"), "does not write v1 to memory");
}

#[test]
fn the_flags_are_of_the_comparison() {
    let less = |arch, text, at, back| two(arch, Inst { compares: true, ..inst(Does::Compute, &[0, 1], &[2]) }, text, at, back);
    // cmp rdi, rsi; setl al; movzx eax, al. With xor eax, eax behind the comparison.
    let x86 = |text| less(Arch::X86_64, text, [RDI, RSI, RAX], "c3");
    x86("48 39 f7 0f 9c c0 0f b6 c0").unwrap();
    x86("31 c0 48 39 f7 0f 9c c0").unwrap();
    fails(x86("48 39 f7 31 c0 0f 9c c0"), "the last one was not of operand 0");
    // cmp x0, x1; cset x0, lt. With cmp x0, x0 in between.
    let arm = |text| less(Arch::Arm64, text, [0, 1, 0], "c0 03 5f d6");
    arm("1f 00 01 eb e0 a7 9f 9a").unwrap();
    fails(arm("1f 00 01 eb 1f 00 00 eb e0 a7 9f 9a"), "the last one was not of operand 1");
}

#[test]
fn a_constant_is_in_the_code() {
    // rax = rdi + 5, by lea rax, [rdi + 5]; with 6; and by mov eax, 5; add rax, rdi.
    let add = |text| {
        let c = code(ORIGIN, &[(text, true), ("c3", true)]);
        let i = Inst { args: vec![Arg::Value(0), Arg::Const(5)].into(), ..inst(Does::Compute, &[], &[1]) };
        let source = Function {
            name: "five".into(),
            words: vec![1; 2],
            params: vec![0],
            blocks: vec![block(vec![i], End::Ret(vec![Arg::Value(1)]))],
        };
        let places = vec![[vec![Place::Reg(RDI), Place::Const([5, 0])], reg(&[RAX])], [vec![], vec![]]];
        check(&image(Arch::X86_64, &c.bytes, vec![simple(0, ORIGIN, &c, source, [reg(&[RDI]), reg(&[RAX])], places)]))
    };
    assert_eq!(add("48 8d 47 05").map(|r| (r.constants, r.unseen)), Ok((1, 0)));
    fails(add("48 8d 47 06"), "the code does not use operand 1, the constant 0x5");
    add("b8 05 00 00 00 48 01 f8").unwrap();
    fails(add("b8 04 00 00 00 48 01 f8"), "the code does not use operand 1, the constant 0x5");
}

/// `f(x, y) = x`, with a branch on `y == 0` in front of it whose ways do the same. `parts`: the code of the branch and
/// that of each end.
fn on_both_ways(arch: Arch, branch: &str, back: &str, y: u8) -> Result<Report, Fault> {
    let sizes = [branch, back].map(|t| hex(t).len() as u64);
    let bytes = hex(&format!("{branch} {back} {back}"));
    let [first, second] = [ORIGIN + sizes[0], ORIGIN + sizes[0] + sizes[1]];
    let edge = |to| Edge { to, args: vec![] };
    let end = End::Branch { args: vec![Arg::Value(1), Arg::Const(0)], edges: [edge(1), edge(2)], known: None, test: None, real: None };
    let ret = || block(vec![], End::Ret(vec![Arg::Value(0)]));
    let source = Function { name: "both".into(), words: vec![1; 2], params: vec![0, 1], blocks: vec![block(vec![], end), ret(), ret()] };
    let point = |block, from, to, args| Point { block, first: 0, count: 1, from, to, args: List::from(args), results: List::default() };
    let points = vec![
        point(0, ORIGIN, first, vec![Place::Reg(y), Place::Const([0, 0])]),
        point(1, first, second, vec![]),
        point(2, second, second + sizes[1], vec![]),
    ];
    let blocks = vec![Some(ORIGIN), Some(first), Some(second)];
    let f = Compiled { number: 0, start: ORIGIN, params: reg(&[0, y]), results: Some(reg(&[0])), blocks, points, source };
    check(&image(arch, &bytes, vec![f]))
}

#[test]
fn what_is_different_on_two_ways_is_nothing() {
    // test rsi, rsi; je +3; mov rax, rsi; test rsi, rsi; je +1: on one way rax is y, on the other one still x.
    on_both_ways(Arch::X86_64, "48 85 f6 74 01", "c3", RSI).unwrap();
    fails(on_both_ways(Arch::X86_64, "48 85 f6 74 03 48 89 f0 48 85 f6 74 01", "c3", RSI), "result 0 is v0, which is not in rax");
    // cbz x1, +8; mov x0, x1; cbz x1, +8
    on_both_ways(Arch::Arm64, "41 00 00 b4", "c0 03 5f d6", 1).unwrap();
    fails(on_both_ways(Arch::Arm64, "41 00 00 b4 e0 03 01 aa 41 00 00 b4", "c0 03 5f d6", 1), "result 0 is v0, which is not in x0");
}

/// `f(p) = (p[0], p[1])` on ARM64, or `f(p, x, y)` that stores both there, by one instruction.
fn pair(text: &str, load: bool, first: i64) -> Result<Report, Fault> {
    let c = code(ORIGIN, &[(text, true), ("c0 03 5f d6", true)]);
    let one = |beside, v| Inst { beside, ..word(load, v, beside) };
    let (insts, end, places) = if load {
        (vec![one(first, 1), one(8 - first, 2)], End::Ret(vec![Arg::Value(1), Arg::Value(2)]), [reg(&[2, 2]), reg(&[0, 1])])
    } else {
        (vec![one(first, 1), one(8 - first, 2)], End::Ret(vec![]), [reg(&[2, 0, 2, 1]), vec![]])
    };
    let (params, results) = if load { (vec![0], reg(&[0, 1])) } else { (vec![0, 1, 2], vec![]) };
    let at = if load { reg(&[2]) } else { reg(&[2, 0, 1]) };
    let source = Function { name: "pair".into(), words: vec![1; 3], params, blocks: vec![block(insts, end)] };
    let [from, to] = [c.parts[0].0, c.parts[0].1];
    let [args, out] = places;
    let point = |first, count, from, to, args, results| Point {
        block: 0,
        first,
        count,
        from,
        to,
        args: List::from(args),
        results: List::from(results),
    };
    let points = vec![point(0, 2, from, to, args, out), point(2, 1, to, to + 4, vec![], vec![])];
    let f = Compiled { number: 0, start: ORIGIN, params: at, results: Some(results), blocks: vec![Some(ORIGIN)], points, source };
    check(&image(Arch::Arm64, &c.bytes, vec![f]))
}

#[test]
fn each_half_of_a_pair_has_its_register() {
    // ldp x0, x1, [x2] and stp x0, x1, [x2], and the same with the two exchanged.
    for (right, wrong, load) in [("40 04 40 a9", "41 00 40 a9", true), ("40 04 00 a9", "41 00 00 a9", false)] {
        pair(right, load, 0).unwrap();
        // A store is compared with the value too.
        let why = |v| if load { "one instruction does several of the graph".into() } else { format!("it does not write {v} to memory") };
        fails(pair(wrong, load, 0), &why("v1"));
        // The first one of the graph is the one of the higher address.
        pair(wrong, load, 8).unwrap();
        fails(pair(right, load, 8), &why("v2"));
    }
}

/// `f(x, y) = r(y, x)` for a routine that takes its operands in rdi and rsi: `moves` in front of the call, whose places
/// the emitter says.
fn routine(moves: &str, told: [u8; 2], number: u32) -> Result<Report, Fault> {
    let size = hex(moves).len() as i32;
    let call = format!("e8 {}", (0x100 - size - 5).to_le_bytes().map(|b| format!("{b:02x}")).join(" "));
    let c = code(ORIGIN, &[(moves, false), (&call, true), ("c3", true)]);
    let insts = vec![inst(Does::Routine(number), &[1, 0], &[2])];
    let end = End::Ret(vec![Arg::Value(2)]);
    let source = Function { name: "asks".into(), words: vec![1; 3], params: vec![0, 1], blocks: vec![block(insts, end)] };
    let places = vec![[reg(&told), reg(&[RAX])], [vec![], vec![]]];
    let f = simple(0, ORIGIN, &c, source, [reg(&[RDI, RSI]), reg(&[RAX])], places);
    let one = |number, start| Stub { number, name: format!("routine {number}"), start, params: reg(&[RDI, RSI]), results: reg(&[RAX]) };
    let routines = vec![one(5, ORIGIN + 0x100), one(6, ORIGIN + 0x200)];
    check(&Image { routines, ..image(Arch::X86_64, &c.bytes, vec![f]) })
}

#[test]
fn a_routine_finds_its_operands_where_it_says() {
    // xchg rdi, rsi
    routine("48 87 f7", [RDI, RSI], 5).unwrap();
    // The emitter forgets that, and says so: its places hold the operands, and are not those of the routine.
    fails(routine("", [RSI, RDI], 5), "`routine 5` does not find its arguments where they are");
    fails(routine("", [RDI, RSI], 5), "operand 0 is v1, which is not in rdi");
    // It calls the first one, and the graph says the second one.
    fails(routine("48 87 f7", [RDI, RSI], 6), "it calls something else");
}

/// A loop with `values` values in words of the stack, which are the same at first and move up by one in each turn, so that
/// one more is told apart in each; and `branches` ways out of each turn.
fn many(values: u32, branches: u32, last: u8) -> Result<Report, Fault> {
    let long = |k: i32| k.to_le_bytes().map(|b| format!("{b:02x}")).join(" ");
    let size = 8 * values as i32;
    // sub rsp, size; mov [rsp + 8 * k], rdi for each
    let mut start = format!("48 81 ec {}", long(size));
    (0..values as i32).for_each(|k| start += &format!(" 48 89 bc 24 {}", long(8 * k)));
    // test rdi, rdi; je out
    let one = hex("48 85 ff").len() as i32 + 6;
    // From the last one on: mov rax, [rsp + 8 * k]; mov [rsp + 8 * k + 8], rax. Then add rdi, rdi; mov [rsp], rdi; jmp head
    let up = |k: i32| format!("48 8b 84 24 {} 48 89 84 24 {}", long(8 * k), long(8 * k + 8));
    let shift = (0..values as i32 - 1).rev().map(up).collect::<Vec<_>>().join(" ");
    let turn = hex(&format!("48 01 ff {shift} 48 89 3c 24")).len() as i32 + 5;
    let mut bytes = hex(&start);
    let head = ORIGIN + bytes.len() as u64;
    for k in 0..branches as i32 {
        bytes.extend(hex(&format!("48 85 ff 0f 84 {}", long(one * (branches as i32 - 1 - k) + turn))));
    }
    let body = ORIGIN + bytes.len() as u64;
    bytes.extend(hex(&format!("48 01 ff {shift} 48 89 3c 24 e9 {}", long(-(one * branches as i32 + turn)))));
    let out = ORIGIN + bytes.len() as u64;
    // mov rax, [rsp + 8 * last]; add rsp, size; ret
    bytes.extend(hex(&format!("48 8b 84 24 {} 48 81 c4 {} c3", long(8 * i32::from(last)), long(size))));
    let v = Arg::Value;
    let edge = |to, args| Edge { to, args };
    // The value 0 is the parameter, 1 the number that decides, 2 and those behind it are on the stack, and the last one is the
    // new one of a turn.
    let new = values + 2;
    let on = |k| End::Branch {
        args: vec![v(1), Arg::Const(0)],
        edges: [edge(branches + 2, vec![]), edge(k + 1, vec![])],
        known: None,
        test: None,
        real: None,
    };
    let mut blocks = vec![block(vec![], End::Jump(edge(1, vec![v(0); values as usize + 1])))];
    blocks.push(Block { params: (1..new).collect(), insts: vec![], end: on(1) });
    blocks.extend((2..=branches).map(|k| block(vec![], on(k))));
    let next = [new, new].into_iter().chain(2..new - 1).map(v).collect();
    blocks.push(block(vec![Inst { args: vec![v(1), v(1)].into(), ..inst(Does::Compute, &[], &[new]) }], End::Jump(edge(1, next))));
    blocks.push(block(vec![], End::Ret(vec![v(1 + values)])));
    let source = Function { name: "many".into(), words: vec![1; new as usize + 1], params: vec![0], blocks };
    let point = |block, first, from, to, args, results| Point {
        block,
        first,
        count: 1,
        from,
        to,
        args: List::from(args),
        results: List::from(results),
    };
    let mut points = vec![point(0, 0, head, head, vec![], vec![])];
    let test = |k: u32| head + u64::from(k - 1) * one as u64;
    points.extend((1..=branches).map(|k| point(k, 0, test(k), test(k + 1), vec![Place::Reg(RDI), Place::Const([0, 0])], vec![])));
    points.push(point(branches + 1, 0, body, body + 3, reg(&[RDI, RDI]), reg(&[RDI])));
    points.push(point(branches + 1, 1, out - 5, out, vec![], vec![]));
    let end = ORIGIN + bytes.len() as u64;
    points.push(point(branches + 2, 0, end - 1, end, vec![], vec![]));
    let blocks = [ORIGIN].into_iter().chain((1..=branches).map(test)).chain([body, out]).map(Some).collect();
    let f = Compiled { number: 0, start: ORIGIN, params: reg(&[RDI]), results: Some(reg(&[RAX])), blocks, points, source };
    check(&image(Arch::X86_64, &bytes, vec![f]))
}

#[test]
fn many_turns_take_no_more_memory_than_a_few() {
    let (few, all) = (many(8, 3, 7).unwrap(), many(60, 100, 59).unwrap());
    // It goes through each block once for each value.
    assert!(all.steps > 60 * 100 * 2, "{all:?}");
    assert!(all.tokens < few.tokens + 1000, "{few:?} {all:?}");
    fails(many(8, 3, 6), "result 0 is v9, which is not in rax");
}

/// `f(x, y) = x + y`, or the product, that ends the program with the message at 0x1234 if the result does not fit. The routine
/// for that is 0x100 bytes behind the start and takes the address of the message in rdi or x0. `sum`: the code up to the
/// return, `stub`: what is behind it.
fn stopping(arch: Arch, differs: bool, sum: &str, stub: &str) -> Result<Report, Fault> {
    let (back, at, reg_of_text) = match arch {
        Arch::X86_64 => ("c3", [RDI, RSI, RAX], RDI),
        Arch::Arm64 => ("c0 03 5f d6", [0, 1, 0], 0),
    };
    let i = Inst { stops: Some(Stop { text: 0x1234, differs, steps: &[] }), ..inst(Does::Effect, &[0, 1], &[2]) };
    let c = code(ORIGIN, &[(sum, true), (back, true), (stub, false)]);
    let [args, result] = [reg(&at[..2]), reg(&at[2..])];
    let end = End::Ret(vec![Arg::Value(2)]);
    let source = Function { name: "stops".into(), words: vec![1; 3], params: vec![0, 1], blocks: vec![block(vec![i], end)] };
    let f = simple(0, ORIGIN, &c, source, [args.clone(), result.clone()], vec![[args, result], [vec![], vec![]]]);
    check(&Image { overflow: Some((ORIGIN + 0x100, reg_of_text)), ..image(arch, &c.bytes, vec![f]) })
}

#[test]
fn a_sum_that_does_not_fit_ends_the_program() {
    let x86 = |sum, stub| stopping(Arch::X86_64, false, sum, stub);
    // mov rax, rdi; add rax, rsi; jo +1, and behind the return mov edi, 0x1234; jmp to the routine.
    let (sum, stub) = ("48 89 f8 48 01 f0 70 01", "bf 34 12 00 00 e9 ed 00 00 00");
    x86(sum, stub).unwrap();
    fails(x86("48 89 f8 48 01 f0", stub), "nothing asks whether the result fits");
    // jno and jc.
    fails(x86("48 89 f8 48 01 f0 71 01", stub), "it does not end the program where the result does not fit");
    fails(x86("48 89 f8 48 01 f0 72 01", stub), "it does not ask whether the result fits");
    // Another message, none, and a jump to something else.
    fails(x86(sum, "bf 35 12 00 00 e9 ed 00 00 00"), "with another message");
    fails(x86(sum, "be 34 12 00 00 e9 ed 00 00 00"), "with another message");
    fails(x86(sum, "bf 34 12 00 00 e9 ed ff ff ff"), "it does not end the program where");
    // It asks about another sum: add rax, rax, and then lea rax, [rdi + rsi].
    fails(x86("48 89 f8 48 01 c0 70 05 48 8d 04 37", "bf 34 12 00 00 e9 e9 00 00 00"), "the code does not use operand 1, v1");
    // It asks about the right one, and the result is something else: mov rax, rdi, and mov rax, rsi.
    let stub = "bf 34 12 00 00 e9 ea 00 00 00";
    fails(x86("48 89 f8 48 01 f0 70 04 48 89 f8", stub), "the code does not use operand 1, v1");
    fails(x86("48 89 f8 48 01 f0 70 04 48 89 f0", stub), "the code does not use operand 0, v0");

    let arm = |sum, stub| stopping(Arch::Arm64, false, sum, stub);
    // adds x0, x0, x1; b.vs +8, and mov x0, 0x1234; b to the routine.
    let stub = "80 46 82 d2 3c 00 00 14";
    arm("00 00 01 ab 46 00 00 54", stub).unwrap();
    // b.vc, b.ne, and mov x1.
    fails(arm("00 00 01 ab 47 00 00 54", stub), "it does not end the program where the result does not fit");
    fails(arm("00 00 01 ab 41 00 00 54", stub), "it does not ask whether the result fits");
    fails(arm("00 00 01 ab 46 00 00 54", "81 46 82 d2 3c 00 00 14"), "with another message");
    // b.vc over a jump that goes far: adrp x16; add x16, x16, 0x20; br x16.
    let nops = "1f 20 03 d5 1f 20 03 d5 80 46 82 d2 37 00 00 14";
    arm("00 00 01 ab 87 00 00 54 10 00 00 90 10 82 00 91 00 02 1f d6", nops).unwrap();
    fails(arm("00 00 01 ab 86 00 00 54 10 00 00 90 10 82 00 91 00 02 1f d6", nops), "it does not end the program where");
    // smulh x16, x0, x1; mul x0, x0, x1; cmp x16, x0, asr 63; b.ne +8
    let product = |jump: &str| format!("10 7c 41 9b 00 7c 01 9b 1f fe 80 eb {jump} 00 00 54");
    let stub = "80 46 82 d2 3a 00 00 14";
    stopping(Arch::Arm64, true, &product("41"), stub).unwrap();
    // b.vs after the comparison, which says nothing about the product; and b.eq.
    fails(stopping(Arch::Arm64, true, &product("46"), stub), "it does not ask whether the result fits");
    fails(stopping(Arch::Arm64, true, &product("40"), stub), "it does not end the program where");
}

/// On Windows an interrupt may write below the stack pointer, so code that needs a place there moves it down for a while.
#[test]
fn what_is_below_where_the_stack_pointer_was_belongs_to_the_code() {
    let windows = |text: &str| {
        let at = [RDI, RSI, RAX];
        let c = code(ORIGIN, &[(text, true), ("c3", true)]);
        let blocks = vec![block(vec![inst(Does::Compute, &[0, 1], &[2])], End::Ret(vec![Arg::Value(2)]))];
        let source = Function { name: "low".into(), words: vec![1; 3], params: vec![0, 1], blocks };
        let args = || reg(&at[..2]);
        let f = simple(0, ORIGIN, &c, source, [args(), reg(&[RAX])], vec![[args(), reg(&[RAX])], [vec![], vec![]]]);
        check(&Image { below: 0, always: vec![15], ..image(Arch::X86_64, &c.bytes, vec![f]) })
    };
    // mov [rsp - 16], rdi; mov rax, [rsp - 16]; add rax, rsi
    let red = "48 89 7c 24 f0 48 8b 44 24 f0 48 01 f0";
    sum(Arch::X86_64, red, [RDI, RSI, RAX]).unwrap();
    fails(windows(red), "below the end of the stack");
    // lea rsp, [rsp - 128]; mov [rsp + 0x70], rdi; test rdi, rdi; je +5; mov [rsp + 0x70], rsi; mov rax, [rsp + 0x70];
    // add rax, rsi; lea rsp, [rsp + 128]
    let low = "48 8d 64 24 80 48 89 7c 24 70 48 85 ff 74 05 48 89 74 24 70 48 8b 44 24 70 48 01 f0";
    let up = "48 8d a4 24 80 00 00 00";
    windows(&format!("{low} {up}")).unwrap();
    // It does not move back up, or down once more on one of two ways.
    fails(windows(low), "it returns with the stack pointer moved by -128");
    let twice = "48 8d 64 24 80 48 85 ff 74 05 48 8d 64 24 80 48 89 f8 48 01 f0";
    fails(windows(&format!("{twice} {up}")), "it moves the stack pointer on one way");
    // From a word next to the one it wrote.
    let other = "48 8d 64 24 80 48 89 7c 24 70 48 8b 44 24 78 48 01 f0";
    fails(windows(&format!("{other} {up}")), "it reads the stack 8 bytes below the operands, where it has put nothing");
    // It may read r15, which holds the address of the memory, and may not change it: lea rax, [r15 + rdi]; add rax, rsi, and
    // with mov r15, rdi behind it.
    let reads = "49 8d 04 3f 48 01 f0";
    windows(reads).unwrap();
    fails(sum(Arch::X86_64, reads, [RDI, RSI, RAX]), "it reads r15, where no operand is");
    fails(windows(&format!("{reads} 49 89 ff")), "r15 belongs to the caller and is not given back");
}

/// A function without parameters whose only block has these instructions and gives back `gives` at `at`. The code in front
/// of the last instruction is moves. `words`: how many each value has.
fn made_of(
    insts: Vec<Inst>,
    words: [u8; 3],
    gives: Arg,
    at: Place,
    parts: &[(&str, bool)],
    places: Vec<[Vec<Place>; 2]>,
) -> Result<Report, Fault> {
    let c = code(ORIGIN, parts);
    let count = insts.len() as u32 + 1;
    let source = Function { name: "made".into(), words: words.to_vec(), params: vec![], blocks: vec![block(insts, End::Ret(vec![gives]))] };
    let mut f = simple(0, ORIGIN, &c, source, [vec![], vec![at]], places);
    // Constants have no code, so the parts are of the last ones.
    let without = count - f.points.len() as u32;
    f.points.iter_mut().for_each(|p| p.first += without);
    check(&image(Arch::X86_64, &c.bytes, vec![f]))
}

#[test]
fn both_words_of_a_constant_are_in_the_code() {
    // The sum of [1, 5] and [1, 6], which are 24 and 40 bytes behind the start.
    let sum = |text: &str, more: [u64; 2]| {
        let first = "f3 0f 6f 05 10 00 00 00"; // movdqu xmm0, [rip + 16]
        let mut data = vec![0u8; 24 - hex(first).len() - hex(text).len() - 1];
        [1, 5, more[0], more[1]].iter().for_each(|k: &u64| data.extend(k.to_le_bytes()));
        let data = data.iter().map(|b| format!("{b:02x}")).collect::<Vec<_>>().join(" ");
        let insts = vec![inst(Does::Const([1, 5]), &[], &[0]), inst(Does::Const([1, 6]), &[], &[1]), inst(Does::Compute, &[0, 1], &[2])];
        let at = vec![Place::Const([1, 5]), Place::Const([1, 6])];
        let places = vec![[at, reg(&[16])], [vec![], vec![]]];
        made_of(insts, [2; 3], Arg::Value(2), Place::Reg(16), &[(&format!("{first} {text}"), true), ("c3", true), (&data, false)], places)
    };
    // paddq xmm0, [rip + 24]
    let second = "66 0f d4 05 18 00 00 00";
    sum(second, [1, 6]).unwrap();
    // The first one twice: paddq xmm0, xmm0. Another second word. And only the first word: movq xmm1, [rip + 24], and
    // paddq xmm0, xmm1.
    fails(sum("66 0f d4 c0", [1, 6]), "does not use operand 1");
    fails(sum(second, [1, 7]), "does not use operand 1");
    fails(sum("f3 0f 7e 0d 18 00 00 00 66 0f d4 c1", [1, 6]), "does not use operand 1");
}

#[test]
fn a_word_taken_out_of_a_constant_is_that_word() {
    // Word `word` of [5, 7].
    let taken = |text: &str, word: u8| {
        let i = Inst { word: Some(word), ..inst(Does::Compute, &[0], &[1]) };
        let places = vec![[vec![Place::Const([5, 7])], reg(&[RAX])], [vec![], vec![]]];
        let insts = vec![inst(Does::Const([5, 7]), &[], &[0]), i];
        made_of(insts, [2, 1, 1], Arg::Value(1), Place::Reg(RAX), &[(text, true), ("c3", true)], places)
    };
    // mov eax, 5 and mov eax, 7
    let (first, second) = ("b8 05 00 00 00", "b8 07 00 00 00");
    taken(first, 0).unwrap();
    taken(second, 1).unwrap();
    fails(taken(second, 0), "does not use operand 0");
    fails(taken(first, 1), "does not use operand 0");
}

#[test]
fn a_result_on_the_stack_is_written_on_every_way() {
    // rdi is no operand. The parameter and the result are 8 bytes above the stack pointer.
    let turned = |text: &str, same| {
        let c = code(ORIGIN, &[(text, true), ("c3", true)]);
        let i = Inst { same, ..inst(Does::Compute, &[0], &[1]) };
        let source = Function {
            name: "turned".into(),
            words: vec![1; 2],
            params: vec![0],
            blocks: vec![block(vec![i], End::Ret(vec![Arg::Value(1)]))],
        };
        let at = || vec![Place::Stack(8)];
        let f = simple(0, ORIGIN, &c, source, [at(), at()], vec![[at(), at()], [vec![], vec![]]]);
        check(&image(Arch::X86_64, &c.bytes, vec![f]))
    };
    // neg qword [rsp + 8]
    turned("48 f7 5c 24 08", None).unwrap();
    // Nothing, which is right only if the result is the operand; half of it; and only if it is not 0.
    fails(turned("", None), "it does not write its result to the word 8 bytes above the stack pointer on every way");
    turned("", Some(0)).unwrap();
    fails(turned("f7 5c 24 08", None), "it does not write its result");
    fails(turned("48 83 7c 24 08 00 74 05 48 f7 5c 24 08", None), "it does not write its result");
}

#[test]
fn half_a_word_is_at_one_of_its_halves() {
    let word = |parts: &str| {
        // mov rax, [rsp - 8]
        let text = format!("{parts} 48 8b 44 24 f8");
        let places = vec![[vec![], vec![]]];
        made_of(vec![], [1; 3], Arg::Const(0x2_0000_0001), Place::Reg(RAX), &[(&text, false), ("c3", true)], places)
    };
    // mov dword [rsp - 8], 1; mov dword [rsp - 4], 2, and the other way round.
    word("c7 44 24 f8 01 00 00 00 c7 44 24 fc 02 00 00 00").unwrap();
    word("c7 44 24 fc 02 00 00 00 c7 44 24 f8 01 00 00 00").unwrap();
    // The first one two bytes further, and the second one two bytes before, over a part of the first.
    fails(word("c7 44 24 fa 01 00 00 00 c7 44 24 fc 02 00 00 00"), "is not in rax");
    fails(word("c7 44 24 f8 01 00 00 00 c7 44 24 fa 02 00 00 00"), "is not in rax");
}

#[test]
fn a_routine_for_arm64_returns_to_its_caller() {
    let follow = |text: &str| crate::routine::follow(&image(Arch::Arm64, &hex(text), vec![]), ORIGIN).map(|_| ());
    // mov x30, x0; ret, and the same with str x30, [sp, #-16]! in front and ldr x30, [sp], #16 behind the move.
    let (moves, ret) = ("fe 03 00 aa", "c0 03 5f d6");
    let error = follow(&format!("{moves} {ret}")).unwrap_err();
    assert_eq!(error, (ORIGIN + 4, "it returns to something else than its caller".into()));
    follow(&format!("fe 0f 1f f8 {moves} fe 07 41 f8 {ret}")).unwrap();
}

#[test]
fn a_vector_instruction_reads_as_many_bytes_as_it_has() {
    let load = |text: &str| {
        let mut s = crate::machine::Step::default();
        crate::x86::decode(&hex(text), ORIGIN, false, &mut s).unwrap();
        s.load.map(|l| l.1)
    };
    // cvttps2dq xmm0, [rdi], and with ymm0; vmovddup xmm0, [rdi], and with ymm0
    assert_eq!(load("f3 0f 5b 07"), Some(16));
    assert_eq!(load("c5 fe 5b 07"), Some(32));
    assert_eq!(load("c5 fb 12 07"), Some(8));
    assert_eq!(load("c5 ff 12 07"), Some(32));
    // sqrtss and addsd of one number, sqrtps of four
    assert_eq!(load("f3 0f 51 07"), Some(4));
    assert_eq!(load("f2 0f 58 07"), Some(8));
    assert_eq!(load("0f 51 07"), Some(16));
}

#[test]
fn what_stands_behind_0f_ae_is_known() {
    let decode = |text: &str| {
        let mut s = crate::machine::Step::default();
        crate::x86::decode(&hex(text), ORIGIN, false, &mut s).map(|()| (s.load.map(|l| l.1), s.writes.first().map(|w| w.bytes), s.len))
    };
    // ldmxcsr and stmxcsr at [rsp + 8]; lfence, mfence, sfence
    assert_eq!(decode("0f ae 54 24 08"), Ok((Some(4), None, 5)));
    assert_eq!(decode("0f ae 5c 24 08"), Ok((None, Some(4), 5)));
    for fence in ["0f ae e8", "0f ae f0", "0f ae f8"] {
        assert_eq!(decode(fence), Ok((None, None, 3)));
    }
    // fxsave, xsave and clflush, which write more or are not made; rdfsbase and wrgsbase; clflushopt
    for other in ["0f ae 44 24 08", "0f ae 64 24 08", "0f ae 7c 24 08", "f3 48 0f ae c0", "f3 48 0f ae de", "66 0f ae 7c 24 08"] {
        assert!(decode(other).is_err(), "{other}");
    }
}
