//! Follows the code of a function along its graph.
//!
//! At the start of each block the validator knows in which registers and words of the stack each value is that is
//! needed from there on: in those in which it is on every way to the block. It begins with what the first way says and
//! goes through a block again when another way knows less, until nothing changes. An error on the way is one in the
//! end, as there is never more to know than the first time.

use crate::list::Grouped;
use crate::machine::{
    Address, Around, Flags, Flow, How, Item, Kept, Kind, Shape, Slot, SpChange, State, Step, Token, Tokens, Where, Write, LANES, NOTHING,
    REGS, SP,
};
use crate::meaning::Meaning;
use crate::origin::{Known, Origins, Set, Wants, BEFORE, ELSE};
use crate::question::{same, Numbers, Question};
use crate::trial::{Given, Touches, Trial, Tried, Which, World};
use crate::{
    arm64, work, x86, Access, Arch, Arg, Compiled, Does, Edge, End, Extend, Fault, From, Hop, Image, Inst, Is, Memory, Place, Point, Reg,
    Report, Stop, Test, Value,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering};
use vow_core::workers::{self, Results, Workers};

/// The instructions of a program for which another thread is worth starting.
const ENOUGH: usize = 5_000;

/// The compiler says of a condition on two constants that it holds, and it does not, or the other way round.
const OTHER_SIDE: &str = "a condition on two constants has the other answer";

/// The edges that may follow at a place in the code of an end.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Left {
    edges: Range<usize>,
    /// Of a [`End::Switch`]: the numbers that its operand may be there.
    numbers: Numbers,
}

/// What is known on a way through the code of an end, and what may follow there.
type Way = (State, Left);

/// Two ways meet within the code of an end that has `all` edges.
fn meet(mut a: Way, b: &Way, all: usize, tokens: &mut Tokens) -> Result<Way, String> {
    if !a.0.meet(&b.0, tokens) {
        return Err("two ways meet with different stacks".into());
    }
    let edges = if a.1.edges == b.1.edges { a.1.edges } else { 0..all };
    a.1.numbers.or(b.1.numbers.clone());
    Ok((a.0, Left { edges, numbers: a.1.numbers }))
}

/// What the code of a [`End::Switch`] has got out of a table of distances.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fetched {
    /// The entry that belongs to the operand, in a word with this token, of the table there.
    Distance(Token, u64),
    /// The same with the address of the table added: where the jump has to go.
    Target(Token, u64),
}

/// A word of a register, from [`FIRST`] on by its number, or of the stack, by its address.
type Cell = i64;
const FIRST: Cell = i64::MIN;
/// Those from here on are on the stack.
const STACK: Cell = FIRST + (REGS * LANES) as i64;

/// Bytes that a call puts on the stack.
fn pushed(arch: Arch) -> i64 {
    if arch == Arch::X86_64 {
        8
    } else {
        0
    }
}

/// The bytes above the stack pointer at its start that a function may write: its arguments and results.
fn own_above(params: &[Place], results: &[Place], arch: Arch) -> (i64, i64) {
    let end = params.iter().chain(results).map(|p| if let Place::Stack(at) = p { at + 8 } else { 0 }).max();
    (pushed(arch), end.unwrap_or(0).max(pushed(arch)))
}

/// The bits of operands in a [`Set`], and from where on those are for the second words of constants.
const SECOND: usize = 31;
const OPERANDS: Set = (1 << SECOND) - 1;

/// The bit of operand `k`, of which there are at most [`SECOND`].
fn operand(k: usize) -> Set {
    1 << k
}

/// The one for the second word of operand `k`, if that is a constant.
fn second(k: usize) -> Set {
    operand(k) << SECOND
}

/// What [`Follower::begin`] has to know of an instruction beside its operands: the fields of [`Inst`] with these names.
#[derive(Default)]
struct About {
    loose: u32,
    count: Option<u64>,
    word: Option<u8>,
    compares: bool,
    steps: Wants,
}

struct Program<'a> {
    image: &'a Image<'a>,
    at: HashMap<u64, usize>,
    /// The places in the list for each number.
    places: HashMap<u32, Vec<usize>>,
    /// The first one. Of a function that is there twice that is the one for all processors: calls go to it, and it asks which
    /// one this is.
    first: HashMap<u32, usize>,
    /// Where the results of each function are, for a function that ends in tail calls only those of the called one.
    /// One that is not here never returns.
    results: HashMap<u32, Vec<Place>>,
    leaves: HashMap<u64, Kept>,
    ends: HashSet<u64>,
    convention: Kept,
}

/// What was found out about a function: the registers that it leaves as they are, and the counts for the report.
type Followed = Result<(Kept, Report), Fault>;

pub(crate) fn program(image: &Image, leaves: HashMap<u64, Kept>, workers: Workers) -> Result<Report, Fault> {
    let mut places: HashMap<u32, Vec<usize>> = HashMap::new();
    image.functions.iter().enumerate().for_each(|(k, f)| places.entry(f.number).or_default().push(k));
    let size = |f: &Compiled| f.source.blocks.iter().map(|b| b.insts.len() + 1).sum::<usize>();
    let threads = workers.for_work(image.functions.iter().map(size).sum(), ENOUGH);
    let p = Program {
        image,
        at: image.functions.iter().enumerate().map(|(k, f)| (f.start, k)).collect(),
        first: places.iter().map(|(n, all)| (*n, all[0])).collect(),
        places,
        results: results(image)?,
        leaves,
        ends: image.ends.iter().copied().collect(),
        convention: Kept::convention(image.arch),
    };
    // The first place where something is wrong, as far as that is known. Nobody has to look at what comes after it.
    let wrong = AtomicUsize::new(usize::MAX);
    let part = |room: &mut Room, k: usize, before: &Results<Followed>| {
        let f = &image.functions[k];
        let fault = |at, address, message| Fault { function: f.source.name.clone(), at, address, message };
        if wrong.load(Ordering::Relaxed) < k {
            return Some(Err(fault(None, f.start, "it was not followed".into())));
        }
        let mut g = Follower::new(&p, k, before, std::mem::take(room));
        let kept = match g.all() {
            Ok(kept) => kept,
            Err(message) => {
                wrong.fetch_min(k, Ordering::Relaxed);
                return Some(Err(fault(g.now, g.address, message)));
            }
        };
        let (constants, unseen) = g.seen;
        let (steps, tokens, conditions) = (g.steps, g.most, g.conditions);
        *room = g.room();
        Some(Ok((kept, Report { functions: 1, instructions: size(f), steps, constants, unseen, tokens, conditions, ..Report::NOTHING })))
    };
    let called = |k: usize| {
        let blocks = image.functions[k].source.blocks.iter();
        let calls = |b: &'_ crate::Block| {
            let calls = b.insts.iter().filter_map(|i| if let Does::Call(n) = i.does { Some(n) } else { None });
            calls.chain(if let End::Tail(n, _) = b.end { Some(n) } else { None }).collect::<Vec<_>>()
        };
        blocks.flat_map(calls).filter_map(|n| p.places.get(&n)).flatten().copied().collect::<Vec<_>>()
    };
    let followed = workers::run(threads, Results::new(image.functions.len(), 0, called), Room::default, part);
    let mut report = Report::default();
    for (k, f) in image.functions.iter().enumerate() {
        let (_, one) = match followed.get(k) {
            Some(Ok(it)) => it,
            Some(Err(fault)) => return Err(fault.clone()),
            // A thread that panicked had it.
            None => {
                let message = "it was not followed to its end".into();
                return Err(Fault { function: f.source.name.clone(), at: None, address: f.start, message });
            }
        };
        report.functions += one.functions;
        report.instructions += one.instructions;
        report.steps += one.steps;
        report.conditions += one.conditions;
        report.tokens = report.tokens.max(one.tokens);
        report.constants += one.constants;
        report.unseen += one.unseen;
    }
    Ok(report)
}

fn results(image: &Image) -> Result<HashMap<u32, Vec<Place>>, Fault> {
    let mut all: HashMap<u32, Vec<Place>> = image.stubs.iter().map(|s| (s.number, s.results.clone())).collect();
    let mut open = Vec::new();
    let wrong = |f: &Compiled| Fault {
        function: f.source.name.clone(),
        at: None,
        address: f.start,
        message: "its results are in different places on different ways".into(),
    };
    for f in &image.functions {
        match &f.results {
            Some(r) if all.entry(f.number).or_insert_with(|| r.clone()) != r => return Err(wrong(f)),
            Some(_) => {}
            None => open.extend(f.source.blocks.iter().filter_map(|b| if let End::Tail(n, _) = b.end { Some((f, n)) } else { None })),
        }
    }
    // Along chains of tail calls, to their end.
    loop {
        let known = all.len();
        for (f, n) in &open {
            if let Some(r) = all.get(n).cloned() {
                if *all.entry(f.number).or_insert_with(|| r.clone()) != r {
                    return Err(wrong(f));
                }
            }
        }
        if all.len() == known {
            return Ok(all);
        }
    }
}

impl Program<'_> {
    fn results(&self, number: u32) -> &[Place] {
        self.results.get(&number).map_or(&[], |r| r)
    }

    /// The name of what begins at `to` and where it finds its arguments, if it is number `n`.
    fn callee(&self, n: u32, to: u64) -> Option<(&str, &[Place])> {
        let function = self.at.get(&to).filter(|k| self.first.get(&n) == Some(*k)).map(|k| &self.image.functions[*k]);
        let stub = || self.image.stubs.iter().find(|s| (s.number, s.start) == (n, to));
        function.map(|f| (&f.source.name[..], &f.params[..])).or_else(|| stub().map(|s| (&s.name[..], &s.params[..])))
    }
}

/// An operand of an instruction, or its upper half.
struct Held {
    reg: Reg,
    lane: u8,
    token: Token,
    moved: bool,
}

/// A load or store of the graph that the instruction is for, and which of its bytes the code has read and written.
struct Wanted<'a> {
    access: &'a Access,
    read: u32,
    written: u32,
}

/// An address in memory as a sum: registers by what they hold, each shifted, and a constant.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Sum {
    parts: [Option<(Token, u8)>; 2],
    more: i64,
}

impl Sum {
    /// The sum without `t`, if that is one of its parts.
    fn without(mut self, t: Token) -> Option<Sum> {
        *self.parts.iter_mut().find(|p| **p == Some((t, 0)))? = None;
        self.parts.sort_unstable();
        Some(self)
    }
}

/// A register that has at these addresses only values from `first` to `last`.
struct Counter {
    reg: Reg,
    first: i64,
    last: i64,
    body: Range<u64>,
}

/// What is known at the start of a block: which words of values, registers and words of the stack hold the same. Those
/// that do are a class.
struct Entry {
    sp: i64,
    /// The class of each word of the values in [`Follower::live`].
    words: Vec<u32>,
    /// The class of what is in a register or on the stack, in order. One that is not here holds something else.
    cells: Vec<(Cell, u32)>,
    /// For each class what it holds, if that means the same everywhere.
    fixed: Vec<Option<Kind>>,
    /// The classes that the flags are about.
    flags: Vec<u32>,
    /// What they say, as in [`State::tests`].
    tests: Vec<(How, u32, u32)>,
}

/// What one function leaves to the next, which would ask for the same memory again.
#[derive(Default)]
struct Room {
    tokens: Tokens,
    state: State,
    classes: Vec<(u32, u32)>,
    made: u32,
    all: Vec<(Arg, Place, Token)>,
    trial: Option<Trial>,
    given: Given,
}

struct Follower<'a> {
    p: &'a Program<'a>,
    /// What was found out about the functions before this one.
    before: &'a Results<Followed>,
    /// The place of the function in the list.
    me: usize,
    f: &'a Compiled,
    around: Around<'a>,
    tokens: Tokens,
    /// The registers' words that this machine has.
    cells: Vec<u16>,
    /// The number of the first word of each value.
    first: Vec<u32>,
    /// What the values are that are constants.
    constant: Vec<Option<[Kind; 2]>>,
    /// The values that are needed at the start of each block or behind it, its parameters among them.
    live: Grouped<Value>,
    /// What each word of a value is now.
    env: Vec<Token>,
    state: State,
    entries: Vec<Option<Entry>>,
    /// For each token its class in the entry that is made at the moment, and the number of that entry.
    classes: Vec<(u32, u32)>,
    made: u32,
    work: BTreeSet<u32>,
    /// The points of each block.
    points: Grouped<&'a Point>,
    /// The addresses at which a block starts, in order.
    starts: Vec<u64>,
    kept: Kept,
    /// Where the stack pointer was when the code of the instruction began: what it puts below that is its own.
    bottom: i64,
    /// The bytes of the stack, from there, that hold the operands of the instruction.
    ranges: Vec<(i64, i64)>,
    /// Those in registers.
    operands: Vec<Held>,
    /// The registers of operands that the instruction has overwritten and may not read again.
    gone: u64,
    wanted: Vec<Wanted<'a>>,
    /// The loads by which the code gets to the word of the runtime that the instruction is about, how many of them it has
    /// done, and what the last one gave.
    hops: &'a [Hop],
    hop: usize,
    hopped: Token,
    /// The address that it computes, and what the code has where it is that, or [`NOTHING`].
    address_of: Option<&'a Access>,
    computed: Token,
    /// It may read jump tables.
    tables: bool,
    /// The operands that it compares: the flags have to be of them.
    compared: Set,
    /// The operands of the instruction, while it begins.
    all: Vec<(Arg, Place, Token)>,
    /// The operands that are constants, and those that the code has to read.
    known: Vec<Known>,
    needs: Set,
    /// The steps that it has to have.
    wants: Wants,
    /// How many constants are in the code, and how many are not.
    seen: (usize, usize),
    step: Step,
    steps: usize,
    /// The most tokens that a visit of a block took.
    most: usize,
    /// As in [`Report`].
    conditions: usize,
    /// Runs the code of an instruction, and what it has to know for that.
    trial: Trial,
    given: Given,
    /// For each word of a number that the graph loads what holds it.
    loaded: [Token; LANES],
    /// The first of those words that the instruction which was read last loads, if it loads any.
    loads: Option<usize>,
    /// For the message.
    now: Option<(u32, u32)>,
    address: u64,
}

impl<'a> Follower<'a> {
    fn new(p: &'a Program<'a>, me: usize, before: &'a Results<Followed>, mut room: Room) -> Follower<'a> {
        room.tokens.clear();
        room.state.clear();
        let (image, f) = (p.image, &p.image.functions[me]);
        let mut first = Vec::with_capacity(f.source.words.len());
        let mut n = 0;
        for w in &f.source.words {
            first.push(n);
            n += u32::from(*w);
        }
        let mut starts: Vec<u64> = f.blocks.iter().flatten().copied().collect();
        starts.sort_unstable();
        let wide = f.source.words.contains(&4);
        let (ints, floats, lanes) = match image.arch {
            Arch::X86_64 => (0..16, 16..32, if wide { 4 } else { 2 }),
            Arch::Arm64 => (0..32, 32..64, 2),
        };
        let mut cells: Vec<u16> = ints.map(|r| r * LANES as u16).collect();
        cells.extend(floats.flat_map(|r: u16| (0..lanes).map(move |lane| r * LANES as u16 + lane)));
        Follower {
            p,
            before,
            me,
            f,
            around: Around {
                origin: image.origin,
                code: image.code,
                secret: image.secret,
                secret_words: image.secret_words,
                red_zone: image.below,
                above: own_above(&f.params, p.results(f.number), image.arch),
            },
            tokens: room.tokens,
            cells,
            first,
            constant: Vec::new(),
            live: Grouped::new(0, &[]),
            env: vec![NOTHING; n as usize],
            state: room.state,
            entries: f.source.blocks.iter().map(|_| None).collect(),
            classes: room.classes,
            made: room.made,
            work: BTreeSet::new(),
            points: Grouped::new(0, &[]),
            starts,
            kept: Kept::ALL,
            bottom: 0,
            ranges: Vec::new(),
            operands: Vec::new(),
            gone: 0,
            wanted: Vec::new(),
            hops: &[],
            hop: 0,
            hopped: NOTHING,
            address_of: None,
            computed: NOTHING,
            tables: false,
            compared: 0,
            all: room.all,
            known: Vec::new(),
            needs: 0,
            wants: Wants::default(),
            seen: (0, 0),
            step: Step::default(),
            steps: 0,
            most: 0,
            conditions: 0,
            trial: room.trial.unwrap_or_else(|| Trial::new(image)),
            given: room.given,
            loaded: [NOTHING; LANES],
            loads: None,
            now: None,
            address: f.start,
        }
    }

    /// The registers that a call of function `number` leaves as they are. If some code of it comes after this function, that is
    /// what the convention says, which is checked of every function.
    fn left(&self, number: u32) -> Kept {
        let places = self.p.places.get(&number).filter(|all| all.iter().all(|k| *k < self.me));
        // With one that is wrong or missing the program is refused, whatever is found out here.
        let one = |k: &usize| self.before.get(*k)?.as_ref().ok().map(|(kept, _)| *kept);
        places.and_then(|all| all.iter().map(one).reduce(|a, b| Some(a?.and(b?)))?).unwrap_or(self.p.convention)
    }

    fn room(self) -> Room {
        Room {
            tokens: self.tokens,
            state: self.state,
            classes: self.classes,
            made: self.made,
            all: self.all,
            trial: Some(self.trial),
            given: self.given,
        }
    }

    fn all(&mut self) -> Result<Kept, String> {
        let f = self.f;
        let blocks = f.source.blocks.len();
        if f.blocks.len() != blocks || f.params.len() != f.source.params.len() {
            return Err("the description of its code does not fit".into());
        }
        if f.points.iter().any(|p| p.block as usize >= blocks) {
            return Err("there is no such block".into());
        }
        self.points = Grouped::new(blocks, &f.points.iter().map(|p| (p.block, p)).collect::<Vec<_>>());
        self.constants();
        self.liveness();
        self.start()?;
        while let Some(b) = self.work.pop_first() {
            self.block(b)?;
        }
        Ok(self.kept)
    }

    fn constants(&mut self) {
        let mut copies: HashMap<Value, Value> = HashMap::new();
        let mut constant = vec![None; self.f.source.words.len()];
        let one = |k: u64| Some([Kind::Const(k), Kind::Const(0)]);
        for i in self.f.source.blocks.iter().flat_map(|b| &b.insts) {
            let Some(v) = i.results.first() else { continue };
            match (i.does, i.args.first()) {
                (Does::Const([x, y]), _) => constant[*v as usize] = Some([Kind::Const(x), Kind::Const(y)]),
                (Does::Secret(k), _) => constant[*v as usize] = Some([Kind::Secret(k), Kind::Const(0)]),
                (Does::Held(r), _) => constant[*v as usize] = Some([Kind::Entry(u16::from(r) * LANES as u16), Kind::Const(0)]),
                (Does::Copy, Some(Arg::Const(k))) => constant[*v as usize] = one(*k),
                (Does::Copy, Some(Arg::Value(from))) => {
                    copies.insert(*v, *from);
                }
                _ => {}
            }
        }
        for v in copies.keys() {
            let mut from = *v;
            // Each value has one definition, before which that of the one it copies runs.
            for _ in 0..copies.len() {
                match copies.get(&from) {
                    Some(x) => from = *x,
                    None => break,
                }
            }
            constant[*v as usize] = constant[from as usize];
        }
        self.constant = constant;
    }

    /// From each use of a value back to its definition.
    fn liveness(&mut self) {
        let source = &self.f.source;
        let n = source.blocks.len();
        const NONE: u32 = u32::MAX;
        let mut home = vec![NONE; source.words.len()];
        let mut preds: Vec<(u32, u32)> = Vec::with_capacity(2 * n);
        let mut uses: Vec<(Value, u32)> = Vec::with_capacity(2 * source.words.len());
        for (b, block) in (0..).zip(&source.blocks) {
            block.params.iter().chain(block.insts.iter().flat_map(|i| &i.results)).for_each(|v| home[*v as usize] = b);
            let mut add = |a: &Arg| {
                if let Arg::Value(v) = a {
                    uses.push((*v, b));
                }
            };
            block.insts.iter().flat_map(|i| &i.args).for_each(&mut add);
            block.end.args().iter().for_each(&mut add);
            for e in block.end.edges() {
                e.args.iter().for_each(&mut add);
                preds.push((e.to, b));
            }
        }
        let (uses, preds) = (Grouped::new(source.words.len(), &uses), Grouped::new(n, &preds));
        let mut live: Vec<(u32, Value)> = Vec::with_capacity(2 * source.words.len());
        let mut seen = vec![NONE; n];
        let mut work: Vec<u32> = Vec::new();
        for v in 0..source.words.len() as Value {
            if uses.of(v).is_empty() || self.constant[v as usize].is_some() {
                continue;
            }
            let home = home[v as usize];
            if source.blocks.get(home as usize).is_some_and(|b| b.params.contains(&v)) {
                live.push((home, v));
            }
            work.extend(uses.of(v));
            while let Some(b) = work.pop() {
                if b != home && std::mem::replace(&mut seen[b as usize], v) != v {
                    live.push((b, v));
                    work.extend(preds.of(b));
                }
            }
        }
        self.live = Grouped::new(n, &live);
    }

    fn arg(&mut self, a: Arg, lane: u8) -> Token {
        match a {
            Arg::Const(k) => self.tokens.of(Kind::Const(if lane == 0 { k } else { 0 })),
            Arg::Value(v) => match self.constant[v as usize] {
                Some(k) => self.tokens.of(*k.get(lane as usize).unwrap_or(&Kind::Const(0))),
                None => self.env[self.first[v as usize] as usize + lane as usize],
            },
        }
    }

    fn words(&self, a: Arg) -> u8 {
        match a {
            Arg::Const(_) => 1,
            Arg::Value(v) => self.f.source.words[v as usize],
        }
    }

    /// What is at a place, whose address on the stack is relative to `sp`.
    fn found(&mut self, p: Place, lane: u8, sp: i64) -> Option<Token> {
        let kind = match p {
            Place::Reg(r) => return Some(self.state.reg(r, lane)),
            Place::Stack(at) => return self.state.stack.get(sp + at + 8 * i64::from(lane)),
            Place::Const(k) => Kind::Const(*k.get(lane as usize)?),
            Place::Secret(k) if lane == 0 => Kind::Secret(k),
            Place::Secret(_) | Place::Nowhere => return None,
        };
        Some(self.tokens.of(kind))
    }

    /// Whether what is at the place is `a`.
    fn expect(&mut self, a: Arg, p: Place, sp: i64, what: std::fmt::Arguments) -> Result<(), String> {
        for lane in 0..self.words(a) {
            let want = self.arg(a, lane);
            let have = self.found(p, lane, sp);
            if have != Some(want) || want == NOTHING {
                let part = if lane > 0 { format!("word {lane} of ") } else { String::new() };
                return Err(format!("{what} is {part}{}, which is not in {} here", name(a), self.place(p)));
            }
        }
        Ok(())
    }

    fn place(&self, p: Place) -> String {
        match p {
            Place::Reg(r) => register(self.p.image.arch, r),
            Place::Stack(at) => format!("the word {at} bytes above the stack pointer"),
            Place::Const([x, _]) => format!("the constant {x:#x}"),
            Place::Secret(k) => format!("word {k} of the secret"),
            Place::Nowhere => "any place".into(),
        }
    }

    /// `v` is from now on what is at the place, which is something new.
    fn define(&mut self, v: Value, p: Place) -> Result<(), String> {
        for lane in 0..self.f.source.words[v as usize] {
            let t = self.tokens.fresh();
            self.env[self.first[v as usize] as usize + lane as usize] = t;
            // It is what the code has just computed, which the flags may be about.
            if let Some(old) = self.found(p, lane, self.state.sp).filter(|old| self.state.flags.contains(old)) {
                self.state.flags.push(t);
                self.renamed(old, t);
            }
            match p {
                Place::Reg(r) if (r as usize) < REGS => self.state.set(r, lane, t),
                Place::Stack(at) => {
                    self.state.stack.insert(self.state.sp + at + 8 * i64::from(lane), t);
                }
                Place::Nowhere => {}
                _ => return Err(format!("the result {} goes to {}", name(Arg::Value(v)), self.place(p))),
            }
        }
        Ok(())
    }

    /// What the flags say of `old` they say of `new` too, which is the same word. It stays true of the old one: that may be a
    /// constant, on this way, that has nothing to do with the new one but its value.
    fn renamed(&mut self, old: Token, new: Token) {
        /// So many names no word has that a program compares: only a constant that many results are.
        const MOST: usize = 64;
        let tests = &mut self.state.tests;
        for k in 0..tests.len().min(MOST) {
            let (how, x, y) = tests[k];
            if x == old && tests.len() < MOST {
                tests.push((how, new, y));
            }
        }
    }

    fn decode(&mut self, at: u64) -> Result<u64, String> {
        self.address = at;
        self.steps += 1;
        let bytes = self.around.bytes(at);
        match self.p.image.arch {
            Arch::X86_64 => x86::decode(bytes, at, self.p.image.gs, &mut self.step)?,
            Arch::Arm64 => arm64::decode(bytes, at, &mut self.step)?,
        }
        Ok(at + self.step.len)
    }

    /// Does the instruction that was read at `at`.
    fn run(&mut self, at: u64) -> Result<(), String> {
        self.memory()?;
        self.state.run(&self.step, &mut self.tokens, &self.around)?;
        self.state.word = None;
        if self.p.image.arch == Arch::X86_64 && x86::clears_upper(self.around.bytes(at)) {
            let zero = self.tokens.of(Kind::Const(0));
            (16..32).for_each(|r| (2..4).for_each(|lane| self.state.set(r, lane, zero)));
        }
        Ok(())
    }

    fn sum(&self, parts: [Option<(Token, u8)>; 2], mut more: i64) -> Sum {
        let mut parts = parts.map(|p| {
            p.filter(|(t, shift)| match self.tokens.kind(*t) {
                Kind::Const(k) => {
                    more = more.wrapping_add((k as i64) << shift);
                    false
                }
                _ => true,
            })
        });
        parts.sort_unstable();
        Sum { parts, more }
    }

    /// Whether the instruction that was read touches memory outside of the stack only where the graph does. What it
    /// touches is noted in `wanted`.
    fn memory(&mut self) -> Result<(), String> {
        let load = self.step.load.map(|(a, bytes)| (a, bytes, None));
        let stores = self.step.writes.iter().filter_map(|w| if let Slot::At(a) = w.to { Some((a, w.bytes, Some(w.from))) } else { None });
        // One that writes a pair has two.
        let mut all = [None; 5];
        all.iter_mut().zip(load.into_iter().chain(stores)).for_each(|(to, x)| *to = Some(x));
        for (a, bytes, stored) in all.into_iter().flatten() {
            let place = self.state.locate(a, &self.tokens);
            if matches!(place, Where::Stack(_) | Where::Below(_)) {
                if self.step.gs {
                    return Err("it looks for the stack in the segment of the memory".into());
                }
                continue;
            }
            if stored.is_none() && self.hops(a, bytes) {
                continue;
            }
            let index = if a.index { self.step.scaled } else { None };
            let part = |r: Reg, shift| (self.state.reg(r, 0), shift);
            let at = self.sum([a.base.map(|r| part(r, 0)), index.map(|(r, shift)| part(r, shift))], a.disp);
            // Without the register that has the address of the memory, or the segment of a library, it would be
            // somewhere else.
            let within = match self.p.image.memory.0 {
                Some(r) => at.without(self.tokens.of(Kind::Entry(u16::from(r) * LANES as u16))),
                None => Some(at),
            };
            let at = within.unwrap_or(at);
            let clear = within.is_some() && (!a.index || index.is_some()) && self.step.gs == self.p.image.gs;
            // In words, as one instruction may do two loads of the graph.
            let mut found = clear;
            for k in (0..bytes).step_by(8).take_while(|_| clear) {
                let value = stored.filter(|_| bytes <= 8);
                found &= self.touches(at, i64::from(k), bytes.min(8), stored.is_some(), value)?;
            }
            if found {
                continue;
            }
            let ours = match place {
                _ if !a.index && self.around.secret(a.base, a.disp).is_some() => self.step.gs == self.p.image.gs,
                // The code is not in that segment.
                _ if self.step.gs => false,
                Where::Fixed(at) => self.around.bytes(at).len() >= bytes.into(),
                // An entry of a jump table: [`Follower::table`] looks at all of them.
                _ => self.tables && a.index && a.base.is_some_and(|r| r != SP && self.in_code(self.state.reg(r, 0))),
            };
            if stored.is_some() || !ours {
                let does = if stored.is_some() { "writes" } else { "reads" };
                return Err(format!("it {does} {bytes} bytes in memory where the graph does not"));
            }
        }
        Ok(())
    }

    /// Whether a load of so many bytes is the next one on the way to the word of the runtime.
    fn hops(&mut self, a: Address, bytes: u16) -> bool {
        let Some(h) = self.hops.get(self.hop) else { return false };
        let base = match (h.from, a.base) {
            (From::Nothing, None) => true,
            (From::Reg(r), Some(b)) => r == b && self.tokens.kind(self.state.reg(r, 0)) == Kind::Entry(u16::from(r) * LANES as u16),
            (From::Last, Some(b)) => (b as usize) < REGS && self.state.reg(b, 0) == self.hopped,
            _ => false,
        };
        // The decoder says that something is added if the address is in a segment.
        let segment = self.step.segment == h.segment && a.index == h.segment.is_some();
        if !base || !segment || a.disp != h.disp || bytes != h.bytes || self.step.gs != (self.p.image.gs && h.segment.is_none()) {
            return false;
        }
        self.hop += 1;
        self.hopped = self.tokens.fresh();
        self.state.word = Some((a, self.hopped));
        true
    }

    /// Whether the code has done all loads up to the word of the runtime.
    fn hopped(&self) -> Result<(), String> {
        if self.hop == self.hops.len() {
            Ok(())
        } else {
            Err("it does not read the word of the runtime that the graph does".into())
        }
    }

    /// Whether the instruction that was read computes the address `want` of the graph, before it is done.
    fn computes(&mut self, want: &Access) -> bool {
        let part = |(r, shift): (Reg, u8)| (if r == SP { NOTHING } else { self.state.reg(r, 0) }, shift);
        let Some(a) = self.step.sum.filter(|a| a.base != Some(SP)) else { return false };
        let have = self.sum([a.base.map(|r| part((r, 0))), self.step.added.map(part)], a.disp);
        let (base, index) = (self.arg(want.base, 0), self.arg(want.index, 0));
        have == self.sum([Some((base, 0)), Some((index, want.shift))], want.disp)
    }

    /// Whether `t` is an address in the code.
    fn in_code(&self, t: Token) -> bool {
        matches!(self.tokens.kind(t), Kind::Const(at) if !self.around.bytes(at).is_empty())
    }

    /// Whether these bytes, `k` behind the address `at`, are of a load or store that the graph has here.
    fn touches(&mut self, at: Sum, k: i64, bytes: u16, store: bool, value: Option<Item>) -> Result<bool, String> {
        for n in 0..self.wanted.len() {
            let access = self.wanted[n].access;
            if store && !access.store || !store && !access.load {
                continue;
            }
            let (base, index) = (self.arg(access.base, 0), self.arg(access.index, 0));
            let there = self.sum([Some((base, 0)), Some((index, access.shift))], access.disp.wrapping_add(self.p.image.memory.1));
            let from = at.more.wrapping_add(k).wrapping_sub(there.more);
            if there.parts != at.parts || from < 0 || from + i64::from(bytes) > access.bytes.into() {
                continue;
            }
            if access.bytes < 8 {
                self.narrow(access.extend, store)?;
            }
            if let (Some(item), Some(v)) = (value, access.value) {
                let want = self.arg(v, (from / 8) as u8);
                let have = self.state.item(item, &mut self.tokens, &self.around);
                // Of a constant only the bytes that are written count.
                let low = |t: Token| match self.tokens.kind(t) {
                    Kind::Const(x) => Some(x << (64 - 8 * u32::from(bytes))),
                    _ => None,
                };
                let same = have == Some(want) || have.and_then(low).is_some_and(|x| low(want) == Some(x));
                if !same {
                    return Err(format!("it does not write {} to memory", name(v)));
                }
            }
            if !store && k == 0 {
                self.loads = Some((from / 8) as usize);
            }
            let mask = (((1u64 << bytes) - 1) << from) as u32;
            let done = if store { &mut self.wanted[n].written } else { &mut self.wanted[n].read };
            *done |= mask;
            return Ok(true);
        }
        Ok(false)
    }

    /// Whether the instruction that was read makes of a number of fewer than 64 bits in memory what the graph does, or stores
    /// a float after it has become one of 32 bits.
    fn narrow(&self, extend: Extend, store: bool) -> Result<(), String> {
        if !store {
            return match self.step.extend == Some(extend) {
                true => Ok(()),
                false => Err(format!("it loads a number that is not extended as in the graph: {extend:?}")),
            };
        }
        let floats = self.step.reads & !self.ints().fold(0, |m, r| m | 1 << r);
        if extend == Extend::Single && floats != 0 && self.state.made.shape(floats.trailing_zeros() as Reg) != Shape::Single {
            return Err("it stores half of a float of 64 bits, and not that number with 32".into());
        }
        Ok(())
    }

    /// Whether the code has done all that the graph has in memory for the instruction. `needed`: something reads its
    /// result.
    fn done(&mut self, needed: bool) -> Result<(), String> {
        for w in self.wanted.drain(..) {
            let all = ((1u64 << w.access.bytes) - 1) as u32;
            if w.access.store && w.written != all || w.access.load && needed && w.read != all {
                return Err("it does not read or write all that the graph does".into());
            }
        }
        Ok(())
    }

    /// Where a jump to an address in a register goes, if that is known.
    fn known(&self, flow: Flow) -> Flow {
        let address = |r: Reg| match self.tokens.kind(self.state.reg(r, 0)) {
            Kind::Const(to) => Some(to),
            _ => None,
        };
        match flow {
            Flow::JumpTo(r) => address(r).map_or(flow, Flow::Jump),
            Flow::CallTo(Some(r)) => address(r).map_or(flow, Flow::Call),
            _ => flow,
        }
    }

    /// Moves only, from one address to another.
    fn moves(&mut self, mut at: u64, to: u64) -> Result<(), String> {
        while at < to {
            let next = self.decode(at)?;
            if self.step.flow != Flow::Next {
                return Err("there is a jump among moves".into());
            }
            self.run(at)?;
            at = next;
        }
        if at != to {
            return Err("an instruction begins within another one".into());
        }
        Ok(())
    }

    /// The arguments arrive, and the prologue runs.
    fn start(&mut self) -> Result<(), String> {
        for c in &self.cells {
            self.state.regs[*c as usize] = self.tokens.of(Kind::Entry(*c));
        }
        if self.p.image.arch == Arch::X86_64 {
            let back = self.tokens.of(Kind::Return);
            self.state.stack.insert(0, back);
        }
        let f = self.f;
        for (v, p) in f.source.params.iter().zip(&f.params) {
            for lane in 0..f.source.words[*v as usize] {
                let t = match p {
                    Place::Reg(r) => self.state.reg(*r, lane),
                    Place::Stack(at) => {
                        let t = self.tokens.fresh();
                        self.state.stack.insert(at + 8 * i64::from(lane), t);
                        t
                    }
                    _ => return Err("an argument has no place".into()),
                };
                self.env[self.first[*v as usize] as usize + lane as usize] = t;
            }
        }
        let first = f.blocks.first().copied().flatten().ok_or("its first block has no code")?;
        // A word of the runtime says which processor this is.
        (self.hops, self.hop) = (&self.p.image.runtime.processor, 0);
        // There is code for another processor, too, if this is not that.
        let last = self
            .p
            .places
            .get(&f.number)
            .and_then(|all| all.last())
            .copied()
            .filter(|k| *k != self.me && self.p.first.get(&f.number) == Some(&self.me));
        let (mut asked, mut jumps) = (false, false);
        let mut at = f.start;
        while at < first {
            let next = self.decode(at)?;
            match self.step.flow {
                Flow::Next => {
                    let before = self.hop;
                    self.run(at)?;
                    // `cmp` of the word with 0.
                    let zero = self.step.immediate == Some(0) && work::is(self.step.work, work::SUB) && self.step.writes.is_empty();
                    asked = zero && self.hop > before && self.hop == self.hops.len() || asked && self.step.flags == Flags::Keep;
                }
                Flow::Branch(to) => {
                    let other = last.map(|k| &self.p.image.functions[k]);
                    let same = other.is_some_and(|o| o.start == to && o.params == f.params);
                    let untouched = self.cells.iter().all(|c| self.tokens.kind(self.state.regs[*c as usize]) == Kind::Entry(*c));
                    if !same || !untouched || self.state.sp != 0 {
                        return Err("it jumps to something else before it has begun".into());
                    }
                    if !asked || !self.step.not_zero || jumps {
                        return Err("it goes to its code for some processors only, and not because this is one of them".into());
                    }
                    jumps = true;
                }
                _ => return Err("it ends before it has begun".into()),
            }
            at = next;
        }
        if at != first {
            return Err("an instruction begins within another one".into());
        }
        if last.is_some() && !jumps {
            return Err("nothing asks whether this is a processor for its other code".into());
        }
        self.hops = &[];
        self.arrive(0)
    }

    /// What the words of the values are now that are needed from block `b` on.
    fn needed(&self, b: u32) -> impl Iterator<Item = Token> + '_ {
        self.live.of(b).iter().flat_map(|v| {
            let first = self.first[*v as usize] as usize;
            self.env[first..first + self.f.source.words[*v as usize] as usize].iter().copied()
        })
    }

    /// Block `b` may begin with what is known now.
    fn arrive(&mut self, b: u32) -> Result<(), String> {
        let less = match self.entries[b as usize].take() {
            None => {
                self.entries[b as usize] = Some(self.first_way(b));
                true
            }
            Some(e) if e.sp != self.state.sp => {
                return Err(format!("block {b} begins with the stack pointer at {} or at {}", e.sp, self.state.sp));
            }
            Some(mut e) => {
                let less = self.another_way(b, &mut e);
                self.entries[b as usize] = Some(e);
                less
            }
        };
        if less {
            self.work.insert(b);
        }
        Ok(())
    }

    fn first_way(&mut self, b: u32) -> Entry {
        self.made += 1;
        let (made, tokens) = (self.made, &self.tokens);
        let mut classes = std::mem::take(&mut self.classes);
        classes.resize(tokens.count(), (0, 0));
        let mut fixed = Vec::with_capacity(self.cells.len());
        // The class of a token, a new one if it has none and `any`, or if the token means the same elsewhere.
        let mut class = |t: Token, any: bool| {
            let c = &mut classes[t as usize];
            if c.1 != made {
                let stable = tokens.stable(t);
                if !any && stable.is_none() {
                    return None;
                }
                *c = (fixed.len() as u32, made);
                fixed.push(stable);
            }
            Some(c.0)
        };
        let mut words = Vec::with_capacity(2 * self.live.of(b).len());
        words.extend(self.needed(b).filter_map(|t| class(t, true)));
        // What no value is in and what means nothing elsewhere is left out.
        let registers = self.cells.iter().map(|c| (FIRST + i64::from(*c), self.state.regs[*c as usize]));
        let all = registers.chain(self.state.stack.iter().copied());
        let mut cells = Vec::with_capacity(self.cells.len() + self.state.stack.iter().len());
        cells.extend(all.filter_map(|(cell, t)| Some((cell, class(t, false)?))));
        let tests = self.state.tests.iter().filter_map(|(how, x, y)| Some((*how, class(*x, false)?, class(*y, false)?))).collect();
        let mut flags: Vec<u32> = self.state.flags.iter().map(|t| classes[*t as usize]).filter(|c| c.1 == made).map(|c| c.0).collect();
        flags.sort_unstable();
        flags.dedup();
        self.classes = classes;
        Entry { sp: self.state.sp, words, cells, fixed, flags, tests }
    }

    /// Leaves in `e` only what holds on this way, too. Whether that is less than before.
    fn another_way(&mut self, b: u32, e: &mut Entry) -> bool {
        const NONE: Token = Token::MAX;
        let mut less = false;
        // What each class holds on this way. Words that were the same and are not any longer make new classes: of the
        // old one what they hold now, and its number.
        let mut holds: Vec<Token> = e.fixed.iter().map(|k| k.map_or(NONE, |k| self.tokens.of(k))).collect();
        let mut new: Vec<(u32, Token, u32)> = Vec::new();
        let other = |new: &[(u32, Token, u32)], c: u32, t: Token| new.iter().find(|n| (n.0, n.1) == (c, t)).map(|n| n.2);
        for (c, t) in e.words.iter_mut().zip(self.needed(b)) {
            let held = &mut holds[*c as usize];
            if *held == NONE {
                *held = t;
            } else if *held != t {
                *c = other(&new, *c, t).unwrap_or_else(|| {
                    let n = e.fixed.len() as u32;
                    e.fixed.push(None);
                    new.push((*c, t, n));
                    n
                });
            }
        }
        less |= !new.is_empty();
        e.cells.retain_mut(|(cell, c)| {
            let t = match *cell < STACK {
                true => Some(self.state.regs[(*cell - FIRST) as usize]),
                false => self.state.stack.get(*cell),
            };
            if t == Some(holds[*c as usize]) {
                return true;
            }
            let to = t.and_then(|t| other(&new, *c, t));
            less |= to.is_none();
            *c = to.unwrap_or(*c);
            to.is_some()
        });
        let about = |t: Token| self.state.flags.contains(&t);
        let more: Vec<u32> = new.iter().filter(|n| e.flags.contains(&n.0) && about(n.1)).map(|n| n.2).collect();
        let n = e.flags.len();
        e.flags.retain(|c| about(holds[*c as usize]));
        less |= e.flags.len() != n;
        e.flags.extend(more);
        let same = |c: u32, t: Token| if holds[c as usize] == t { Some(c) } else { other(&new, c, t) };
        let mut tests = Vec::with_capacity(e.tests.len());
        for (how, x, y) in &e.tests {
            for (_, a, b) in self.state.tests.iter().filter(|t| t.0 == *how) {
                let test = same(*x, *a).zip(same(*y, *b)).map(|(x, y)| (*how, x, y));
                tests.extend(test.filter(|t| !tests.contains(t)));
            }
        }
        less |= e.tests != tests;
        e.tests = tests;
        less
    }

    /// What is known at the start of block `b`, as tokens.
    fn enter(&mut self, b: u32) {
        let e = self.entries[b as usize].take().expect("a block that something goes to");
        // Nothing but the entries goes from one block to another, so the tokens of one visit are enough.
        self.most = self.most.max(self.tokens.count());
        self.tokens.clear();
        for v in self.f.source.blocks[b as usize].insts.iter().flat_map(|i| &i.results) {
            let first = self.first[*v as usize] as usize;
            self.env[first..first + self.f.source.words[*v as usize] as usize].fill(NOTHING);
        }
        let first = self.tokens.some(self.cells.len());
        for (c, t) in self.cells.iter().zip(first..) {
            self.state.regs[*c as usize] = t;
        }
        let holds: Vec<Token> = e.fixed.iter().map(|k| if let Some(k) = k { self.tokens.of(*k) } else { self.tokens.fresh() }).collect();
        let of = |c: &u32| holds[*c as usize];
        let registers = e.cells.partition_point(|(c, _)| *c < STACK);
        for (cell, c) in &e.cells[..registers] {
            self.state.regs[(cell - FIRST) as usize] = of(c);
        }
        self.state.stack.set(e.cells[registers..].iter().map(|(at, c)| (*at, of(c))));
        self.state.sp = e.sp;
        self.state.flags.clear();
        self.state.tests.clear();
        self.state.tests.extend(e.tests.iter().map(|(how, x, y)| (*how, of(x), of(y))));
        self.state.flags.extend(e.flags.iter().map(of));
        let mut words = e.words.iter();
        for v in self.live.of(b) {
            let first = self.first[*v as usize] as usize;
            for (to, c) in self.env[first..first + self.f.source.words[*v as usize] as usize].iter_mut().zip(&mut words) {
                *to = of(c);
            }
        }
        self.entries[b as usize] = Some(e);
    }

    fn block(&mut self, b: u32) -> Result<(), String> {
        self.enter(b);
        let (f, me) = (self.f, b as usize);
        let block = &f.source.blocks[me];
        self.now = Some((b, 0));
        let mut at = f.blocks[me].ok_or("a jump goes to a block without code")?;
        self.address = at;
        let mut done = 0;
        for k in 0..self.points.of(b).len() {
            let p = self.points.of(b)[k];
            self.point(b, p, &mut done, at)?;
            at = p.to;
        }
        if done != block.insts.len() + 1 {
            return Err("the end of the block has no code".into());
        }
        Ok(())
    }

    fn point(&mut self, b: u32, p: &Point, done: &mut usize, at: u64) -> Result<(), String> {
        let block = &self.f.source.blocks[b as usize];
        let (first, count) = (p.first as usize, p.count as usize);
        let end = first == block.insts.len();
        if first < *done || count == 0 || !end && first + count > block.insts.len() || first > block.insts.len() {
            return Err("the description of its code is not in order".into());
        }
        // Those in between are moves, or constants.
        for (k, i) in block.insts[*done..first].iter().enumerate() {
            self.now = Some((b, (*done + k) as u32));
            match (i.does, &i.results[..], &i.args[..]) {
                (Does::Const(_) | Does::Secret(_) | Does::Held(_), ..) => {}
                (Does::Copy, [to], [from]) => {
                    for lane in 0..self.f.source.words[*to as usize] {
                        let t = self.arg(*from, lane);
                        self.env[self.first[*to as usize] as usize + lane as usize] = t;
                    }
                }
                _ => return Err("nothing says where its code is".into()),
            }
        }
        self.now = Some((b, first as u32));
        *done = first + count;
        self.moves(at, p.from)?;
        self.address = p.from;
        if end {
            return self.end(&block.end, p);
        }
        self.tables = false;
        let insts = &block.insts[first..first + count];
        let (args, results) = (insts.iter().flat_map(|i| &i.args), insts.iter().flat_map(|i| &i.results));
        if args.clone().count() != p.args.len() || results.clone().count() != p.results.len() {
            return Err("the description of its operands does not fit".into());
        }
        let needed = insts.iter().any(|i| i.does != Does::Compute) || p.results.iter().any(|r| *r != Place::Nowhere);
        // A division whose result nothing reads still ends the program if it is by zero. On x86-64 it does so by itself, and is
        // left out then.
        let ends = |i: &Inst| matches!(i.meaning, Meaning::Divide { zero: true, .. }) && self.p.image.arch == Arch::Arm64;
        let runs = needed || matches!(insts, [i] if ends(i));
        if runs {
            for (k, (a, place)) in args.zip(&p.args).enumerate() {
                self.expect(*a, *place, self.state.sp, format_args!("operand {k}"))?;
            }
        }
        // The bytes of the stack that the code may read.
        self.bottom = self.state.sp;
        self.ranges.clear();
        for (a, place) in insts.iter().flat_map(|i| &i.args).zip(&p.args) {
            if let Place::Stack(at) = place {
                self.ranges.push((*at, at + 8 * i64::from(self.words(*a))));
            }
        }
        let call = insts.iter().map(|i| i.does).find(|d| matches!(d, Does::Call(_) | Does::Routine(_)));
        let mut from = args_of(insts);
        let about = match insts {
            [i] => {
                let steps = Wants::new(i.steps.iter().chain(i.stops.iter().flat_map(|s| s.steps)).copied())?;
                About { loose: i.loose, count: i.count, word: i.word, compares: i.compares, steps }
            }
            _ => About::default(),
        };
        // What a call does is not of its operands: it has them where they belong, and the result is new.
        if call.is_some() {
            from.by_ref().for_each(drop);
        } else if p.args.len() > SECOND {
            return Err("it has more operands than this check knows".into());
        }
        self.begin(&mut from, &p.args, about);
        let tried = match insts {
            [i] if runs && i.meaning != Meaning::Elsewhere => self.give(&mut i.args.iter().copied(), &p.args, i.compares),
            _ => false,
        };
        self.loaded = [NOTHING; LANES];
        (self.hops, self.hop, self.hopped) = (&[], 0, NOTHING);
        (self.address_of, self.computed) = (None, NOTHING);
        for i in insts {
            match &i.memory {
                Memory::Nothing => {}
                Memory::Runtime(word) | Memory::Below(word) => self.hops = self.p.image.runtime.of(*word),
                Memory::Access(access) => self.wanted.push(Wanted { access, read: 0, written: 0 }),
                Memory::Address(access) => self.address_of = Some(access),
            }
        }
        self.region(call, insts, p)?;
        self.done(p.results.iter().any(|r| *r != Place::Nowhere) || p.results.is_empty())?;
        if let ([one], true) = (insts, needed) {
            self.exactly(one, p)?;
        }
        self.hops = &[];
        match insts {
            _ if call.is_some() || !runs => {}
            [one] => {
                if needed {
                    self.made(one, p)?;
                }
                if tried {
                    self.address = p.from;
                    self.tries(one, p)?;
                }
            }
            several => self.beside(several, p)?,
        }
        for (v, place) in results.zip(&p.results) {
            self.define(*v, *place)?;
        }
        Ok(())
    }

    /// After the code of an instruction whose result is known exactly: it is there.
    fn exactly(&mut self, i: &Inst, p: &Point) -> Result<(), String> {
        let place = p.results.first().copied().unwrap_or_default();
        if let (Some(a), Some(holds)) = (i.is, i.test.and_then(|t| t.settled(&i.args))) {
            let (yes, no) = match i.args[2..] {
                [t, f] => (t, f),
                _ => (Arg::Const(1), Arg::Const(0)),
            };
            if a != if holds { yes } else { no } {
                return Err(OTHER_SIDE.into());
            }
        }
        for ((k, from), lane) in i.words.iter().zip(0..).filter(|_| place != Place::Nowhere) {
            let want = i.args.get(usize::from(*k)).map(|a| self.arg(*a, *from));
            if want.is_none() || self.found(place, lane, self.state.sp) != want {
                return Err(format!("word {lane} of the result is not word {from} of operand {k}"));
            }
        }
        if let Some(a) = i.is.filter(|_| place != Place::Nowhere) {
            self.expect(a, place, self.state.sp, format_args!("the result, whose condition is known,"))?;
        }
        let want = match i.memory {
            Memory::Below(_) => return self.hopped(),
            Memory::Runtime(_) => {
                self.hopped()?;
                self.hopped
            }
            Memory::Address(_) => self.computed,
            Memory::Access(_) if i.meaning == Meaning::Elsewhere && !i.results.is_empty() && place != Place::Nowhere => {
                for lane in 0..self.words(Arg::Value(i.results[0])) {
                    let want = self.loaded[usize::from(lane)];
                    if want == NOTHING || self.found(place, lane, self.state.sp) != Some(want) {
                        return Err("its result is not what it loads".into());
                    }
                }
                return Ok(());
            }
            _ => return Ok(()),
        };
        if want != NOTHING && self.found(place, 0, self.state.sp) == Some(want) {
            return Ok(());
        }
        Err(match i.memory {
            Memory::Address(_) => "it computes another address than the graph".into(),
            _ => format!("the word of the runtime is not in {}", self.place(place)),
        })
    }

    /// Notes where the instruction that was read has put what it loads, if it has done nothing else with it.
    fn holds_loaded(&mut self) {
        let Some(first) = self.loads else { return };
        for w in &self.step.writes {
            let as_it_is = matches!(w.from, Item::Of(Slot::At(_))) || w.from == Item::Unknown && self.step.extend.is_some();
            if let (Slot::Reg(r, lane), true) = (w.to, as_it_is) {
                if let Some(to) = self.loaded.get_mut(first + usize::from(lane)) {
                    *to = self.state.reg(r, lane);
                }
            }
        }
    }

    /// Which operand of the instruction `t` is, or which constant.
    fn which(&self, t: Token) -> Option<Which> {
        let operand = self.all.iter().take(2).position(|(_, _, u)| *u == t).map(|k| Which::Operand(k as u8));
        operand.or(match self.tokens.kind(t) {
            Kind::Const(k) => Some(Which::Const(k)),
            _ => None,
        })
    }

    /// Before the code of an instruction or of an end whose operands are `args`: what the trial has to know of them. `compares`:
    /// it may go by a comparison that was there before. `false`: that is of two numbers that are only known on this way.
    fn give(&mut self, args: &mut dyn Iterator<Item = Arg>, places: &[Place], compares: bool) -> bool {
        self.given.operands.clear();
        self.given.flags = None;
        for (k, (a, place)) in args.zip(places).enumerate() {
            let t = self.all[k].2;
            let same = (0..k).find(|j| self.all[*j].2 == t && self.alike(self.all[*j].0, a)).unwrap_or(k);
            let words = self.words(a);
            self.given.operands.push((*place, words, same as u8));
        }
        if compares {
            let constant = |t: Token| matches!(self.tokens.kind(t), Kind::Const(_));
            if self.state.tests.iter().any(|(_, x, y)| constant(*x) && constant(*y)) {
                return false;
            }
            self.given.flags = self.state.tests.iter().find_map(|(how, x, y)| Some((*how, self.which(*x)?, self.which(*y)?)));
        }
        true
    }

    /// Runs the code of `i` for some operands.
    fn tries(&mut self, i: &Inst, p: &Point) -> Result<(), String> {
        let which = |a: Arg| match i.args.iter().position(|b| *b == a) {
            Some(k) => Which::Operand(k as u8),
            None => Which::Const(if let Arg::Const(k) = a { k } else { 0 }),
        };
        let touches = match &i.memory {
            Memory::Access(a) => {
                let Access { shift, disp, bytes, load, store, .. } = **a;
                Some(Touches { base: which(a.base), index: which(a.index), shift, disp, bytes, load, store })
            }
            _ => None,
        };
        let result = i.results.first().zip(p.results.first()).map(|(v, place)| (*place, self.words(Arg::Value(*v))));
        let tried = Tried { meaning: i.meaning, stops: i.stops.is_some(), given: &self.given, touches, from: p.from, to: p.to, result };
        self.trial.instruction(World { image: self.p.image, ends: &self.p.ends, around: &self.around }, &tried)
    }

    /// Before the code of an instruction with these operands: where they are.
    /// The others are those of the instruction.
    fn begin(&mut self, args: &mut dyn Iterator<Item = Arg>, places: &[Place], about: About) {
        let About { loose, count, word, compares, steps } = about;
        self.wants = steps;
        let mut made = std::mem::take(&mut self.state.made);
        made.clear();
        self.known.clear();
        self.needs = 0;
        let mut all = std::mem::take(&mut self.all);
        all.clear();
        all.extend(args.zip(places).map(|(a, p)| (a, *p, self.arg(a, 0))));
        if let (Some(k), Some((_, Place::Const(words), _))) = (word, all.first_mut()) {
            *words = [words[usize::from(k)], 0];
        }
        // Only a constant of two words has a second one that the code has to have, too.
        let bit =
            |k: usize, p: &Place| if matches!(p, Place::Const([_, more]) if *more != 0) { operand(k) | second(k) } else { operand(k) };
        for (k, (a, place, t)) in all.iter().enumerate() {
            let one = operand(k);
            // The same value may be read where another operand has it.
            let mut bits = one;
            for (j, (b, p, u)) in all.iter().enumerate() {
                if j != k && t == u && self.alike(*a, *b) {
                    bits |= bit(j, p);
                }
            }
            match *place {
                Place::Reg(r) => (0..self.words(*a)).for_each(|lane| made.operand(r, lane, bits)),
                Place::Stack(at) => (0..self.words(*a)).for_each(|lane| made.on_stack(self.state.sp + at + 8 * i64::from(lane), bits)),
                // Nothing says that nothing is there.
                Place::Const([0, 0]) if loose >> k & 1 == 1 => continue,
                Place::Const([is, more]) => {
                    self.known.push(Known { is, bit: one, about: compares && k < 2 });
                    if more != 0 {
                        self.known.push(Known { is: more, bit: second(k), about: false });
                    }
                    if let Some(bits) = count.filter(|_| k == 1) {
                        self.known.push(Known { is: is & bits, bit: one, about: false });
                    }
                }
                Place::Secret(_) | Place::Nowhere => continue,
            }
            if !matches!(place, Place::Const(_)) {
                self.needs |= one;
            }
            if self.state.flags.contains(t) {
                made.compared(bits | BEFORE);
            }
        }
        for r in (0..REGS as Reg).filter(|r| self.always() >> r & 1 == 1) {
            made.operand(r, 0, 0);
        }
        self.compared = if compares { 0b11 & self.needs } else { 0 };
        self.state.made = made;
        self.all = all;
    }

    /// What the words are made of after the instruction that was read last.
    fn trace(&mut self) -> Result<(), String> {
        let mut made = std::mem::take(&mut self.state.made);
        self.trace_in(&mut made)?;
        self.state.made = made;
        Ok(())
    }

    fn trace_in(&self, made: &mut Origins) -> Result<(), String> {
        let other = self.compared & !made.flags;
        if self.step.tests && other != 0 {
            return Err(format!("it goes by a comparison, and the last one was not of operand {}", other.trailing_zeros()));
        }
        if self.step.divides && !made.wide {
            return Err("it divides, and has not made the upper half of what is divided".into());
        }
        // Below where the stack pointer was is what the code of the same instruction has put there, if anything.
        if let Some((Address { base: Some(SP), index: false, disp }, bytes)) = self.step.load {
            let at = self.state.sp + disp;
            if at < self.bottom && !made.has_put(at, bytes) {
                return Err(format!("it reads the stack {} bytes below the operands, where it has put nothing", self.bottom - at));
            }
        }
        let word = |a: Address| match self.state.locate(a, &self.tokens) {
            crate::machine::Where::Fixed(at) => self.around.word(at),
            _ => None,
        };
        made.step(&self.step, self.state.sp, &self.known, &self.wants, word);
        Ok(())
    }

    /// Refuses code whose outcome is made of `from`, as [`Follower::uses`] does, and counts the constants.
    fn whole(&mut self, from: Set, loose: u32, args: &[Arg]) -> Result<(), String> {
        let constants = self.known.iter().fold(0, |m, c| m | c.bit) & OPERANDS;
        self.seen.0 += (constants & from).count_ones() as usize;
        self.seen.1 += (constants & !from).count_ones() as usize;
        self.uses(from, loose, args)
    }

    /// Refuses code whose outcome is made of `from`, unless that is all operands `args` of the instruction but for some of
    /// `loose`, and nothing else.
    fn uses(&self, from: Set, loose: u32, args: &[Arg]) -> Result<(), String> {
        if from & ELSE != 0 {
            return Err("its outcome comes from something that is no operand".into());
        }
        let constants = self.known.iter().fold(0, |m, c| m | c.bit);
        let unseen = constants & !from;
        // Of a comparison in front of the code nobody knows here with which constant it was.
        let loose = Set::from(loose);
        let loose = loose | loose << SECOND | if from & BEFORE != 0 { 0b11 & constants } else { 0 };
        let left = (self.needs & !from | unseen) & !loose;
        if left != 0 {
            let k = left.trailing_zeros() as usize % SECOND;
            return Err(format!("the code does not use operand {k}, {}", args.get(k).map_or(String::new(), |a| name(*a))));
        }
        Ok(())
    }

    /// After the code of an instruction: its result, or what it has stored, is made of its operands.
    fn made(&mut self, i: &Inst, p: &Point) -> Result<(), String> {
        let made = std::mem::take(&mut self.state.made);
        let mut from = 0;
        let steps = i.steps.len();
        if i.stops.is_some() && !made.jumps {
            return Err("nothing asks whether the result fits".into());
        }
        if i.does == Does::Effect {
            if !made.stores && !made.jumps {
                return Err("there is no code for it".into());
            }
            from = made.stored | made.went;
            if made.stores {
                self.did(made.stored_by, 0, steps)?;
            }
        }
        if i.stops.is_some() {
            if made.went & BEFORE != 0 {
                return Err("it asks a comparison from before whether the result fits".into());
            }
            self.did(made.went_by, steps, usize::MAX)?;
            if !made.stores && p.results.iter().all(|r| *r == Place::Nowhere) {
                return self.whole(made.went, i.loose, &i.args);
            }
            // The result has to come from all of them, too, and not only the jump.
            self.uses(made.went, i.loose, &i.args)?;
            from = made.stored;
        }
        for (v, place) in i.results.iter().zip(&p.results) {
            let words = 0..self.words(Arg::Value(*v));
            match *place {
                Place::Reg(r)
                    if words.end == 1
                        && made.every >> r & 1 == 1
                        && made.shape(r) != Shape::Whole
                        && !(made.shape(r) == Shape::Single && i.meaning.short()) =>
                {
                    return Err(format!("what it leaves in {} is not a whole word yet", register(self.p.image.arch, r)));
                }
                Place::Reg(r) if made.every >> r & 1 == 1 => {
                    for lane in words {
                        from |= made.of(r, lane);
                        self.did(made.by(&self.wants, r, lane), 0, steps)?;
                    }
                }
                Place::Reg(_) if i.same.and_then(|k| p.args.get(k as usize)) == Some(place) => return Ok(()),
                Place::Reg(r) => {
                    let on = if made.some >> r & 1 == 1 { " on every way" } else { "" };
                    return Err(format!("it does not write its result to {}{on}", register(self.p.image.arch, r)));
                }
                Place::Stack(at) => {
                    let at = self.state.sp + at;
                    if made.wrote(at, 8 * i64::from(words.end)) {
                        for at in words.map(|lane| at + 8 * i64::from(lane)) {
                            from |= made.stack(at, 8);
                            self.did(made.stack_by(&self.wants, at), 0, steps)?;
                        }
                    } else if i.same.and_then(|k| p.args.get(k as usize)) == Some(place) {
                        return Ok(());
                    } else {
                        return Err(format!("it does not write its result to {} on every way", self.place(*place)));
                    }
                }
                _ => {}
            }
        }
        if made.jumps && i.stops.is_none() {
            // What it jumps by decides which result it is.
            from |= made.went;
        }
        self.state.made = made;
        self.whole(from, i.loose, &i.args)
    }

    /// Refuses code without one of the steps that the instruction has to have, from number `first` on, if `have` says which
    /// there are.
    fn did(&self, have: u8, first: usize, end: usize) -> Result<(), String> {
        match self.wants.missing(have, first, end) {
            Some(step) => Err(format!("the step that the instruction is for is not among those of its code: {}", work::name(step))),
            None => Ok(()),
        }
    }

    /// Several instructions that one of the machine does: each has the word that is so far behind the first one's.
    fn beside(&mut self, all: &[Inst], p: &Point) -> Result<(), String> {
        const NOT: &str = "one instruction does several of the graph, and not as they say";
        let next = self.decode(p.from)?;
        let load = !all[0].results.is_empty();
        // A float leaves 0 in the upper half of its register.
        self.step.writes.retain(|w| !matches!((w.to, w.from), (Slot::Reg(_, 1), Item::Const(0))));
        if next != p.to || self.step.writes.len() != all.len() {
            return Err(NOT.into());
        }
        // Where each says that its word is, and the place of what it loads or stores, in the order of the addresses.
        let mut args = 0;
        let mut words: Vec<(i64, Place)> = Vec::with_capacity(all.len());
        for (k, i) in all.iter().enumerate() {
            args += i.args.len();
            words.push((i.beside, if load { p.results[k] } else { p.args[args - 1] }));
        }
        words.sort_by_key(|w| w.0);
        let mut first = None;
        for ((at, place), w) in words.iter().zip(&self.step.writes) {
            let (there, have) = match (w.to, w.from) {
                (Slot::Reg(r, 0), Item::Of(Slot::At(a))) if load => (a, Place::Reg(r)),
                (Slot::At(a), Item::Of(Slot::Reg(r, 0))) if !load => (a, Place::Reg(r)),
                (Slot::At(a), Item::Const(k)) if !load => (a, Place::Const([k, 0])),
                _ => return Err(NOT.into()),
            };
            let (from, a) = *first.get_or_insert((*at, there));
            if have != *place || there != a.plus(at - from) {
                return Err(NOT.into());
            }
        }
        Ok(())
    }

    /// [`Image::always`], one bit each.
    fn always(&self) -> u64 {
        self.p.image.always.iter().fold(0, |m, r| m | 1 << r)
    }

    /// The code of an instruction of the graph.
    fn region(&mut self, call: Option<Does>, insts: &[Inst], p: &Point) -> Result<(), String> {
        let test = insts.iter().find(|i| i.test.is_some());
        let stop = insts.iter().find_map(|i| i.stops);
        let mut below = insts.iter().find(|i| matches!(i.memory, Memory::Below(_))).and_then(|i| i.args.first());
        let bound = below.is_some();
        // The code only goes forward here, or it would never end.
        let forward = |from: u64, to: u64| if from < to { Ok(to) } else { Err("its code goes back".to_string()) };
        let allowed = p.args.iter().fold(self.always(), |m, a| if let Place::Reg(r) = a { m | 1 << r } else { m });
        let mut written = 0;
        let mut called = false;
        let mut at = p.from;
        self.hold(p);
        self.gone = 0;
        let mut read = 0;
        while at < p.to {
            let next = self.decode(at)?;
            let flow = self.known(self.step.flow);
            if let (Flow::Branch(to), Some(stop)) = (flow, stop) {
                self.reads(allowed | written)?;
                self.trace()?;
                at = forward(at, self.stops(stop, to, next)?)?;
                continue;
            }
            if let (Flow::Branch(to), Some(a)) = (flow, below.take_if(|_| matches!(flow, Flow::Branch(_)))) {
                self.reads(allowed | written)?;
                self.trace()?;
                at = forward(at, self.bound(*a, to, next)?)?;
                continue;
            }
            if let Flow::Branch(_) | Flow::Jump(_) | Flow::Stop = flow {
                if call.is_some() {
                    return Err("there is a jump in a call".into());
                }
                let on = forward(at, self.straight(at, p.to)?)?;
                written |= self.ways(at, p, on, allowed, written)?;
                at = on;
                continue;
            }
            self.reads(allowed | written)?;
            written |= self.written();
            read |= self.step.reads;
            self.trace()?;
            if let Some(i) = test {
                self.chooses(i)?;
            }
            let computes = self.address_of.is_some_and(|a| self.computes(a));
            self.loads = None;
            self.run(at)?;
            self.holds_loaded();
            if let ([Write { to: Slot::Reg(r, 0), .. }], true) = (&self.step.writes[..], computes) {
                self.computed = self.state.reg(*r, 0);
            }
            self.overwritten(read, p);
            match (flow, call) {
                (Flow::Next, _) => {}
                (Flow::Call(to), Some(does)) if !called => {
                    called = true;
                    self.call(does, to, p)?;
                    for o in self.operands.iter().filter(|o| self.state.reg(o.reg, o.lane) != o.token) {
                        if !p.results.contains(&Place::Reg(o.reg)) {
                            self.gone |= 1 << o.reg;
                        }
                    }
                }
                _ => return Err("an instruction goes somewhere else".into()),
            }
            at = next;
        }
        if at != p.to {
            return Err("an instruction begins within another one".into());
        }
        if call.is_some() && !called {
            return Err("there is no call".into());
        }
        if bound && below.is_some() {
            return Err("nothing asks whether it is below the end of the memory".into());
        }
        Ok(())
    }

    /// Whether the condition by which the last instruction goes is that of the graph, or (`false`) its opposite. `None`:
    /// it goes by none.
    fn outcome(&mut self, test: Test, args: &[Arg]) -> Result<Option<bool>, String> {
        let want = (test.and, self.arg(args[0], 0), self.arg(args[1], 0), test.is);
        let (a, b) = (name(args[0]), name(args[1]));
        self.asks(want, format_args!("{a} and {b}"))
    }

    /// The same for the question `want`, about `what`.
    fn asks(&mut self, want: Question, what: std::fmt::Arguments) -> Result<Option<bool>, String> {
        let Some(when) = self.step.when else {
            // Such as the sign or the overflow alone, which no comparison of the graph is.
            return if self.step.tests || matches!(self.step.flow, Flow::Branch(_)) {
                Err("it goes by a condition that nobody knows".into())
            } else {
                Ok(None)
            };
        };
        let have = self.compared();
        if have.is_empty() {
            return Err("it goes by a condition, and nobody knows what was compared".into());
        }
        // Such a comparison leaves another carry on ARM64 than one with 0.
        let carry = matches!(when, Is::Below | Is::BelowOrSame | Is::Above | Is::AboveOrSame);
        if have.iter().all(|t| t.0) && self.p.image.arch == Arch::Arm64 && carry {
            return Err("it goes by flags that no comparison of bits leaves".into());
        }
        self.conditions += 1;
        match have.iter().find_map(|(and, x, y)| same(&mut self.tokens, (*and, *x, *y, when), want)) {
            Some(same) => Ok(Some(same)),
            None => {
                let and = if want.0 { "both have" } else { "compare" };
                Err(format!("it goes by {when:?}, and that is not the condition of the graph: {:?} for what {what} {and}", want.3))
            }
        }
    }

    /// What the instruction that was read goes by, if it is a comparison of integers: all that is known to be true of it.
    fn compared(&mut self) -> Vec<(bool, Token, Token)> {
        let whole = |(how, x, y): (How, Token, Token)| (how != How::Real).then_some((how == How::Bits, x, y));
        match self.step.flags {
            Flags::Keep if self.step.compared.is_some() => {
                self.state.compares(&self.step, &mut self.tokens, &self.around).and_then(whole).into_iter().collect()
            }
            _ => self.state.tests.iter().copied().filter_map(whole).collect(),
        }
    }

    /// The numbers for which the jump that was read last is taken in the code for a [`End::Switch`] of `a`, and the others.
    fn sorts(&mut self, a: Arg, numbers: &Numbers) -> Result<[Numbers; 2], String> {
        let when = self.step.when.ok_or("it goes by a condition that nobody knows")?;
        let number = self.arg(a, 0);
        let have = self.compared();
        let constant = |t: Token| if let Kind::Const(k) = self.tokens.kind(t) { Some(k) } else { None };
        let found = have.iter().filter(|t| !t.0).find_map(|(_, x, y)| match (constant(*x), constant(*y)) {
            (_, Some(k)) if *x == number => Some((when, k)),
            (Some(k), _) if *y == number => Some((when.turned(), k)),
            _ => None,
        });
        let (is, k) = found.ok_or_else(|| format!("it goes by something else than how {} compares with a constant", name(a)))?;
        self.conditions += 1;
        Ok([is, is.not()].map(|is| numbers.and(&Numbers::that(is, k))))
    }

    /// Checks an instruction that writes 1 or 0, or one of two words, by a condition.
    fn chooses(&mut self, i: &Inst) -> Result<(), String> {
        let Some(test) = i.test else { return Ok(()) };
        let Some(same) = self.outcome(test, &i.args)? else { return Ok(()) };
        let Some((yes, no)) = self.step.picks else { return Err("it does not choose".into()) };
        let (t, f) = match i.args[2..] {
            [t, f] => (self.arg(t, 0), self.arg(f, 0)),
            _ => (self.tokens.of(Kind::Const(1)), self.tokens.of(Kind::Const(0))),
        };
        // What is made of the second one is not compared.
        let (t, f) = (Some(t), (!test.made).then_some(f));
        let wants = if same { [t, f] } else { [f, t] };
        for (x, want) in [yes, no].into_iter().zip(wants) {
            let has = self.state.item(x, &mut self.tokens, &self.around);
            if want.is_some() && has != want {
                return Err("it takes the wrong one of two values".into());
            }
        }
        Ok(())
    }

    /// A sum that does not fit ends the program: the jump that was read last goes to `to`, or on to `next`, and one of the
    /// two leads to the end with the message. The other one is where the code goes on.
    fn stops(&mut self, stop: Stop, to: u64, next: u64) -> Result<u64, String> {
        let fits = match (self.step.when, self.step.over) {
            (Some(is @ (Is::Same | Is::Different)), _) if stop.differs => is == Is::Same,
            (_, Some(over)) if !stop.differs => !over,
            _ => return Err("it does not ask whether the result fits".into()),
        };
        let (ends, on) = if fits { (next, to) } else { (to, next) };
        self.complains(stop.text, ends)?;
        Ok(on)
    }

    /// The program ends if the operand `a` is not below a word of the runtime: the same for the jump that asks for that.
    fn bound(&mut self, a: Arg, to: u64, next: u64) -> Result<u64, String> {
        self.hopped()?;
        let want = (false, self.arg(a, 0), self.hopped, Is::AboveOrSame);
        let ends = self.asks(want, format_args!("{} and the size of the memory", name(a)))?;
        let (end, on) = if ends == Some(true) { (to, next) } else { (next, to) };
        self.leads(end, None).ok_or("it does not end the program where the address is outside of the memory")?;
        Ok(on)
    }

    /// Whether the code at `at` does nothing but end the program with this message.
    fn complains(&mut self, text: u64, at: u64) -> Result<(), String> {
        const NOT: &str = "it does not end the program where the result does not fit";
        let (routine, reg) = self.p.image.overflow.ok_or(NOT)?;
        let made = self.leads(at, Some(routine)).ok_or(NOT)?;
        match made.iter().find(|m| m.0 == reg) {
            Some((_, k)) if *k == text => Ok(()),
            _ => Err("it ends the program with another message where the result does not fit".into()),
        }
    }

    /// The constants that the code at `at` makes before it gets to the routine `end`, or to any that ends the program, if it
    /// does nothing else.
    fn leads(&mut self, mut at: u64, end: Option<u64>) -> Option<Vec<(Reg, u64)>> {
        /// Room for two constants and jumps that go far.
        const MOST: usize = 12;
        let mut made: Vec<(Reg, u64)> = Vec::new();
        let has = |made: &[(Reg, u64)], r: Reg| made.iter().find(|m| m.0 == r).map(|m| m.1);
        for _ in 0..MOST {
            if end.map_or_else(|| self.p.ends.contains(&at), |end| at == end) {
                return Some(made);
            }
            let next = self.decode(at).ok()?;
            at = match self.step.flow {
                Flow::Next => next,
                Flow::Jump(to) => to,
                Flow::JumpTo(r) => has(&made, r)?,
                _ => return None,
            };
            for w in &self.step.writes {
                let k = match w.from {
                    Item::Const(k) => k,
                    Item::Sum(r, more) => has(&made, r)?.wrapping_add_signed(more),
                    Item::Insert(r, k, place) => has(&made, r)? & !(0xFFFF << place) | u64::from(k) << place,
                    _ => return None,
                };
                let Slot::Reg(r, 0) = w.to else { return None };
                made.retain(|m| m.0 != r);
                made.push((r, k));
            }
        }
        None
    }

    /// Whether two operands of which the first words are the same are so in all words.
    fn alike(&mut self, a: Arg, b: Arg) -> bool {
        self.words(a) == self.words(b) && (1..self.words(a)).all(|lane| self.arg(a, lane) == self.arg(b, lane))
    }

    /// The operands that are in registers, with what is in them.
    fn hold(&mut self, p: &Point) {
        self.operands.clear();
        for a in &p.args {
            if let Place::Reg(reg) = *a {
                let lanes = if self.ints().contains(&reg) { 1 } else { 2 };
                self.operands.extend((0..lanes).map(|lane| Held { reg, lane, token: self.state.reg(reg, lane), moved: false }));
            }
        }
    }

    fn ints(&self) -> Range<Reg> {
        match self.p.image.arch {
            Arch::X86_64 => 0..16,
            Arch::Arm64 => 0..32,
        }
    }

    /// Code that needs a register for itself may have written over an operand. Then the register is not read again, as
    /// the code would take something else for the operand. But an instruction may leave in the register what it made of
    /// the operand, as a division does, and where the result goes to the register of an operand that has been read, it
    /// may be made there in steps.
    fn overwritten(&mut self, read: u64, p: &Point) {
        let written = self.written();
        for o in &mut self.operands {
            // It moved to a register, from which the code takes it now.
            o.moved |= self.step.writes.iter().any(|w| match w.to {
                Slot::Reg(r, lane) => r != o.reg && self.state.reg(r, lane) == o.token,
                Slot::At(_) => false,
            });
            if written & !self.gone & !self.step.reads & 1 << o.reg == 0 || o.moved || self.state.reg(o.reg, o.lane) == o.token {
                continue;
            }
            // Nothing has read it, and the flags are not about it either: the code does not need it, or it is lost.
            let unread = read >> o.reg & 1 == 0 && !self.state.flags.contains(&o.token);
            if unread || !p.results.contains(&Place::Reg(o.reg)) {
                self.gone |= 1 << o.reg;
            }
        }
    }

    fn written(&self) -> u64 {
        self.step.writes.iter().fold(0, |m, w| if let Slot::Reg(r, _) = w.to { m | 1 << r } else { m })
    }

    /// Whether the last instruction reads only what it may: these registers and the words of the stack in `ranges`.
    fn reads(&self, may: u64) -> Result<(), String> {
        let other = self.step.reads & !may;
        if other != 0 {
            let r = register(self.p.image.arch, other.trailing_zeros() as Reg);
            return Err(format!("it reads {r}, where no operand is"));
        }
        let over = self.step.reads & self.gone;
        if over != 0 {
            let r = register(self.p.image.arch, over.trailing_zeros() as Reg);
            return Err(format!("it reads {r} as an operand, and has written something else there"));
        }
        if let Some((a, bytes)) = self.step.load {
            if let (Some(SP), false) = (a.base, a.index) {
                let at = self.state.sp + a.disp - self.bottom;
                let end = at + i64::from(bytes);
                if at >= 0 && !self.ranges.iter().any(|(from, to)| *from <= at && end <= *to) {
                    return Err(format!("it reads the stack {at} bytes above the stack pointer, where no operand is"));
                }
            }
        }
        Ok(())
    }

    /// Where the last piece of the code begins that has no jumps: from `from`, where the first jump is, up to `to`. All
    /// ways to the end go through all of it.
    fn straight(&mut self, from: u64, to: u64) -> Result<u64, String> {
        let mut seen: BTreeSet<u64> = BTreeSet::new();
        let mut work = vec![(from, None)];
        let mut last = from;
        while let Some((at, known)) = work.pop() {
            if at == to || self.p.ends.contains(&at) || !seen.insert(at) {
                continue;
            }
            let next = self.decode(at)?;
            let now = self.step.constant(known);
            let ways = match self.step.flow {
                Flow::Next => {
                    work.push((next, now));
                    continue;
                }
                Flow::Jump(to) => [Some(to), None],
                Flow::JumpTo(r) => [known.filter(|(x, _)| *x == r).map(|(_, to)| to), None],
                Flow::Branch(to) => [Some(to), Some(next)],
                _ => [None, None],
            };
            for on in ways.into_iter().flatten().chain([next]).filter(|on| (from..=to).contains(on)) {
                last = last.max(on);
            }
            work.extend(ways.into_iter().flatten().map(|on| (on, None)));
        }
        Ok(last)
    }

    /// The same for code with jumps, from the first of them up to `on`: afterwards nobody knows what is in the registers that
    /// any of it writes, which this gives.
    fn ways(&mut self, from: u64, p: &Point, on: u64, allowed: u64, written: u64) -> Result<u64, String> {
        self.paths(from, on)?;
        let mut seen: BTreeSet<u64> = BTreeSet::new();
        // Each with the last constant that a register got, for jumps that go far on ARM64.
        let mut work: Vec<(u64, Option<(Reg, u64)>)> = vec![(from, None)];
        let (mut all, mut reaches) = (written, false);
        while let Some((at, last)) = work.pop() {
            if at == on {
                reaches = true;
                continue;
            }
            if self.p.ends.contains(&at) || !seen.insert(at) {
                continue;
            }
            let next = self.decode(at)?;
            all |= self.written();
            let now = self.step.constant(last);
            match self.step.flow {
                Flow::Next => work.push((next, now)),
                Flow::Jump(to) => work.push((to, None)),
                Flow::JumpTo(r) if last.is_some_and(|(x, _)| x == r) => work.extend(last.map(|(_, to)| (to, None))),
                Flow::Branch(to) => work.extend([(to, None), (next, None)]),
                Flow::Stop => {}
                _ => return Err("an instruction goes somewhere else".into()),
            }
            if self.starts.binary_search(&at).is_ok() && !(p.from..p.to).contains(&at) {
                return Err("an instruction goes to another block".into());
            }
        }
        if !reaches {
            return Err("it never ends".into());
        }
        let mut stack = Vec::new();
        let (mut flags, mut tests) = (std::mem::take(&mut self.state.flags), std::mem::take(&mut self.state.tests));
        let counter = self.counter(from, &seen)?;
        let lost: Vec<(usize, Token)> =
            (0..REGS * LANES).filter(|c| all >> (c / LANES) & 1 == 1).map(|c| (c, self.tokens.fresh())).collect();
        for at in seen {
            // The instructions run in some other order than here, so what one of them writes to a register is nothing
            // that the next one may count on.
            lost.iter().for_each(|(c, t)| self.state.regs[*c] = *t);
            self.decode(at)?;
            self.reads(allowed | all)?;
            if self.step.flags != Flags::Keep {
                flags.clear();
                tests.clear();
            }
            if self.step.sp != SpChange::Add(0) {
                return Err("it moves the stack pointer on one way".into());
            }
            if let Some(c) = counter.as_ref().filter(|c| self.step.added() == Some(c.reg) && c.body.contains(&at)) {
                for w in &self.step.writes {
                    if let Slot::At(Address { base: Some(SP), disp, .. }) = w.to {
                        let (low, high) = (self.state.sp + disp + c.first, self.state.sp + disp + c.last + i64::from(w.bytes));
                        self.state.may_write(low, high, &self.around)?;
                        stack.push((low, high));
                    }
                }
                self.step.writes.retain(|w| !matches!(w.to, Slot::At(Address { base: Some(SP), .. })));
            }
            self.run(at)?;
            for w in &self.step.writes {
                if let Slot::At(a) = w.to {
                    if let Where::Stack(at) = self.state.locate(a, &self.tokens) {
                        stack.push((at, at + i64::from(w.bytes)));
                    }
                }
            }
        }
        (self.state.flags, self.state.tests) = (flags, tests);
        stack.into_iter().for_each(|(from, to)| self.state.forget(from, to));
        for r in (0..REGS).filter(|r| all >> r & 1 == 1) {
            for lane in 0..LANES {
                let t = self.tokens.fresh();
                self.state.set(r as Reg, lane as u8, t);
            }
        }
        Ok(all)
    }

    /// What the words are made of behind code with jumps, on all ways from one address to the other.
    fn paths(&mut self, from: u64, to: u64) -> Result<(), String> {
        let mut known: BTreeMap<u64, (Origins, Option<(Reg, u64)>)> = BTreeMap::new();
        known.insert(from, (std::mem::take(&mut self.state.made), None));
        let mut work = BTreeSet::from([from]);
        while let Some(at) = work.pop_first() {
            if at == to || self.p.ends.contains(&at) {
                continue;
            }
            let (mut made, last) = known[&at].clone();
            let next = self.decode(at)?;
            self.trace_in(&mut made)?;
            let now = self.step.constant(last);
            let ways = match self.step.flow {
                Flow::Next => [Some((next, now)), None],
                Flow::Jump(to) => [Some((to, None)), None],
                Flow::JumpTo(r) => [last.filter(|(x, _)| *x == r).map(|(_, to)| (to, None)), None],
                Flow::Branch(to) => [Some((to, None)), Some((next, None))],
                _ => [None, None],
            };
            for (to, now) in ways.into_iter().flatten() {
                let more = match known.get_mut(&to) {
                    None => {
                        known.insert(to, (made.clone(), now));
                        true
                    }
                    Some((old, _)) => {
                        let before = old.clone();
                        old.meet(&made, &self.wants);
                        *old != before
                    }
                };
                if more {
                    work.insert(to);
                }
            }
        }
        self.state.made = known.remove(&to).ok_or("it never ends")?.0;
        Ok(())
    }

    /// The register that counts the turns of a loop which ends when it is 0, if the code from the first jump at `from`
    /// on is that: it goes back, nothing else in `code` writes the register but one addition, and that is right in
    /// front of the jump.
    fn counter(&mut self, from: u64, code: &BTreeSet<u64>) -> Result<Option<Counter>, String> {
        self.decode(from)?;
        let (Flow::Branch(start), true) = (self.step.flow, self.step.not_zero) else { return Ok(None) };
        let Some(add) = code.range(..from).next_back().copied().filter(|add| start < *add) else { return Ok(None) };
        let end = self.decode(add)?;
        let [Write { to: Slot::Reg(reg, 0), from: Item::Sum(x, by), .. }] = self.step.writes[..] else { return Ok(None) };
        // It has been added once when the jump is reached for the first time.
        let Kind::Const(first) = self.tokens.kind(self.state.reg(reg, 0)) else { return Ok(None) };
        let first = first as i64;
        if end != from || reg != x || by <= 0 || !(-4096..=0).contains(&first) || first % by != 0 {
            return Ok(None);
        }
        for at in code.iter().filter(|at| **at != add) {
            self.decode(*at)?;
            if self.written() >> reg & 1 == 1 {
                return Ok(None);
            }
            // Nothing else goes into the loop.
            if let (Flow::Jump(to) | Flow::Branch(to), true) = (self.step.flow, *at != from) {
                if (start..=from).contains(&to) {
                    return Ok(None);
                }
            }
        }
        Ok(Some(Counter { reg, first, last: -by, body: start..add }))
    }

    /// What a call of the address does.
    fn call(&mut self, does: Does, to: u64, p: &Point) -> Result<(), String> {
        let (image, more) = (self.p.image, pushed(self.p.image.arch));
        let mut above = p.args.iter().chain(&p.results).map(|x| if let Place::Stack(at) = x { at + 8 } else { 0 }).max().unwrap_or(0);
        let kept = match does {
            Does::Call(n) => {
                let (name, params) = self.p.callee(n, to).ok_or("it calls something else")?;
                let there = |mine: &Place, its: &Place| match (mine, its) {
                    (Place::Stack(x), Place::Stack(y)) => x + more == *y,
                    _ => mine == its,
                };
                if p.args.len() != params.len() || !p.args.iter().zip(params).all(|(x, y)| there(x, y)) {
                    return Err(format!("`{name}` does not find its arguments where they are"));
                }
                let results = self.p.results(n);
                let fit =
                    p.results.len() == results.len() && p.results.iter().zip(results).all(|(x, y)| *x == Place::Nowhere || there(x, y));
                if !fit && self.p.results.contains_key(&n) {
                    return Err(format!("the results of `{name}` are not where they are read"));
                }
                above = above.max(own_above(params, self.p.results(n), image.arch).1 - more);
                self.left(n)
            }
            Does::Routine(n) => {
                let routine = image.routines.iter().find(|r| (r.number, r.start) == (n, to)).ok_or("it calls something else")?;
                if p.args[..] != routine.params[..] {
                    return Err(format!("`{}` does not find its arguments where they are", routine.name));
                }
                if p.results.iter().zip(&routine.results).any(|(x, y)| *x != Place::Nowhere && x != y)
                    || p.results.len() > routine.results.len()
                {
                    return Err(format!("the results of `{}` are not where they are read", routine.name));
                }
                self.p.leaves.get(&to).copied().unwrap_or(self.p.convention)
            }
            _ => return Err("it calls something else".into()),
        };
        for r in (0..REGS as Reg).filter(|r| self.always() >> r & 1 == 1) {
            if self.tokens.kind(self.state.reg(r, 0)) != Kind::Entry(u16::from(r) * LANES as u16) {
                return Err(format!("{} does not hold what it always does", self.place(Place::Reg(r))));
            }
        }
        for c in 0..self.cells.len() {
            let c = self.cells[c] as usize;
            // ARM64: the call itself writes the return address.
            if !kept.has(c) || image.arch == Arch::Arm64 && c == usize::from(arm64::LR) * LANES {
                self.state.regs[c] = self.tokens.fresh();
            }
        }
        let sp = self.state.sp;
        self.state.flags.clear();
        self.state.tests.clear();
        self.state.forget(i64::MIN + 8, sp + above);
        Ok(())
    }

    /// The block in which an edge ends, with the values that change on the way: blocks without code only jump on.
    /// `Follower::env` has the new ones until [`Follower::back`] gets the list.
    fn along(&mut self, e: &Edge) -> Result<(u32, Vec<(usize, Token)>), String> {
        let f = self.f;
        let mut before = Vec::new();
        let mut e = e;
        for _ in 0..=f.source.blocks.len() {
            let to = &f.source.blocks[e.to as usize];
            if to.params.len() != e.args.len() {
                return Err("an edge has another number of values than its block".into());
            }
            // All are read before the first one changes.
            let new = before.len();
            for (p, a) in to.params.iter().zip(&e.args) {
                for lane in 0..f.source.words[*p as usize] {
                    before.push((self.first[*p as usize] as usize + lane as usize, self.arg(*a, lane)));
                }
            }
            before[new..].iter_mut().for_each(|(w, t)| std::mem::swap(&mut self.env[*w], t));
            if f.blocks[e.to as usize].is_some() {
                return Ok((e.to, before));
            }
            match &to.end {
                End::Jump(next) if to.insts.is_empty() => e = next,
                _ => return Err(format!("block {} has no code", e.to)),
            }
        }
        Err("it jumps for ever, and there is no code".into())
    }

    fn back(&mut self, before: Vec<(usize, Token)>) {
        before.into_iter().rev().for_each(|(w, t)| self.env[w] = t);
    }

    /// The code goes on at `to`, which is right if that is where one of the edges ends. `taken`: those that have
    /// been.
    fn goes(&mut self, to: u64, edges: &[&Edge], taken: &mut [bool]) -> Result<(), String> {
        let mut any = false;
        for (e, taken) in edges.iter().zip(taken) {
            let (b, before) = self.along(e)?;
            if self.f.blocks[b as usize] == Some(to) {
                (any, *taken) = (true, true);
                self.arrive(b)?;
            }
            self.back(before);
        }
        if any {
            Ok(())
        } else {
            Err(format!("it goes to {to:#x}, where no block begins that follows this one"))
        }
    }

    fn end(&mut self, end: &End, p: &Point) -> Result<(), String> {
        let args = end.args();
        if let End::Branch { .. } | End::Switch { .. } | End::Exit(_) = end {
            if args.len() != p.args.len() {
                return Err("the description of its operands does not fit".into());
            }
            for (k, (a, place)) in args.iter().zip(&p.args).enumerate() {
                self.expect(*a, *place, self.state.sp, format_args!("operand {k}"))?;
            }
        }
        let edges: Vec<&Edge> = end.edges().collect();
        let mut taken = vec![false; edges.len()];
        // The code of the end only goes forward. What has jumped ahead has not seen the instructions in between: this is
        // what it knew when it jumped, and the edges that were left.
        let mut ahead: BTreeMap<u64, Way> = BTreeMap::new();
        // What the code of a jump by a table of distances has got so far.
        let mut fetched = None;
        let mut at = p.from;
        let mut falls = true;
        let mut finished = false;
        // What is left after a jump by the condition of the graph, or by the number.
        let mut left = Left { edges: 0..edges.len(), numbers: Numbers::default() };
        match end {
            End::Branch { known: Some(first), test, args, .. } => {
                if test.and_then(|t| t.settled(args)).is_some_and(|holds| holds != *first) {
                    return Err(OTHER_SIDE.into());
                }
                left.edges = if *first { 0..1 } else { 1..2 };
            }
            End::Switch { arg, exact, .. } => {
                left.numbers = match (arg, *exact) {
                    (Arg::Const(k), _) => Numbers::between(*k, *k),
                    (_, true) => Numbers::between(0, edges.len() as u64 - 1),
                    _ => Numbers::between(0, u64::MAX),
                }
            }
            _ => {}
        }
        // A comparison reads its operands, and nothing else.
        let tests = matches!(end, End::Branch { .. } | End::Switch { .. });
        self.tables = matches!(end, End::Switch { .. });
        if tests {
            self.begin(&mut args.iter().copied(), &p.args, About { compares: matches!(end, End::Branch { .. }), ..About::default() });
        }
        let real = match end {
            End::Branch { real: Some(asks), known, .. } => {
                if let ([Arg::Const(a), Arg::Const(b)], Some(first)) = (args, *known) {
                    if asks.holds(*a, *b) != first {
                        return Err(OTHER_SIDE.into());
                    }
                }
                (known.is_none() && self.give(&mut args.iter().copied(), &p.args, true)).then_some(*asks)
            }
            _ => None,
        };
        let mut by = 0;
        let mut may = p.args.iter().fold(self.always(), |m, a| if let Place::Reg(r) = a { m | 1 << r } else { m });
        self.gone = 0;
        self.bottom = self.state.sp;
        self.ranges = p.args.iter().filter_map(|a| if let Place::Stack(at) = a { Some((*at, at + 8)) } else { None }).collect();
        while at < p.to {
            self.land(ahead.remove(&at), &mut falls, &mut left, edges.len())?;
            let next = self.decode(at)?;
            // Without a free register for the jump by a table, one is put on the stack and taken back.
            let own = matches!(end, End::Switch { .. })
                && (self.step.sp == SpChange::Add(-8) || self.step.load == Some((Address::based(SP, 0), 8)) && fetched.is_some());
            if own {
                may |= self.step.reads;
            }
            if tests && !own {
                self.reads(may)?;
                may |= self.written();
            }
            if falls {
                if tests {
                    self.trace()?;
                    by |= self.state.made.went;
                }
                let flow = self.known(self.step.flow);
                match flow {
                    Flow::Next => {
                        let now = if let End::Switch { arg, .. } = end { self.fetches(*arg, fetched)? } else { None };
                        self.run(at)?;
                        if let ([Write { to: Slot::Reg(r, 0), .. }], Some(made)) = (&self.step.writes[..], now) {
                            fetched = Some(made(self.state.reg(*r, 0)));
                        }
                    }
                    Flow::Branch(to) => {
                        let only = |edges| Left { edges, numbers: Numbers::default() };
                        let (there, here) = match end {
                            End::Branch { test: Some(test), args, .. } => match self.outcome(*test, args)? {
                                Some(true) => (only(0..1), only(1..2)),
                                Some(false) => (only(1..2), only(0..1)),
                                None => (left.clone(), left.clone()),
                            },
                            End::Switch { arg, .. } => {
                                let [there, here] = self.sorts(*arg, &left.numbers)?;
                                (Left { numbers: there, ..left.clone() }, Left { numbers: here, ..left.clone() })
                            }
                            _ => (left.clone(), left.clone()),
                        };
                        // Up to the end of the code, behind which there may be something that fills the room in front of a loop.
                        if at < to && to <= p.to {
                            let known = (self.state.clone(), there);
                            let all = match ahead.remove(&to) {
                                Some(other) => meet(other, &known, edges.len(), &mut self.tokens)?,
                                None => known,
                            };
                            ahead.insert(to, all);
                        } else {
                            self.goes_on(end, to, &edges, &there, &mut taken)?;
                        }
                        left = here;
                    }
                    Flow::Jump(to) => {
                        falls = false;
                        finished = true;
                        match end {
                            End::Tail(n, _) => self.tail(*n, args, to)?,
                            End::Exit(a) if self.p.ends.contains(&to) => {
                                let exit = self.p.image.exits.iter().find(|x| x.0 == to).ok_or("it ends the program in another way")?;
                                if exit.1.is_some_and(|k| *a != Arg::Const(k)) {
                                    return Err("it ends the program with another status".into());
                                }
                                if exit.1.is_none() {
                                    self.status(*a)?;
                                }
                            }
                            _ => self.goes_on(end, to, &edges, &left, &mut taken)?,
                        }
                    }
                    Flow::Table(at, r) if matches!(end, End::Switch { .. }) => {
                        if self.step.scaled != Some((r, 3)) || self.state.reg(r, 0) != self.arg(args[0], 0) {
                            return Err("it jumps by another entry of the table than that of the number".into());
                        }
                        (falls, finished) = (false, true);
                        self.table(at, true, &edges, &left.numbers, &mut taken)?;
                    }
                    // The address is on the stack if no register is free.
                    Flow::JumpTo(_) | Flow::Ret if matches!(end, End::Switch { .. }) => {
                        let to = match flow {
                            Flow::JumpTo(r) => Some(self.state.reg(r, 0)),
                            _ => self.state.stack.get(self.state.sp),
                        };
                        let table = match (fetched, to) {
                            (Some(Fetched::Target(t, table)), Some(to)) if t == to => table,
                            _ => return Err("it goes to something else than an entry of a table says".into()),
                        };
                        if flow == Flow::Ret {
                            by |= self.state.made.stack(self.state.sp, 8);
                            self.state.sp += 8;
                        }
                        (falls, finished) = (false, true);
                        self.table(table, false, &edges, &left.numbers, &mut taken)?;
                    }
                    Flow::Ret => {
                        let End::Ret(args) = end else { return Err("it returns".into()) };
                        (falls, finished) = (false, true);
                        self.ret(args)?;
                    }
                    Flow::Stop if matches!(end, End::Exit(_)) => {
                        // On ARM64 the system has written over it.
                        if let (End::Exit(a), Arch::X86_64) = (end, self.p.image.arch) {
                            self.status(*a)?;
                        }
                        (falls, finished) = (false, true);
                    }
                    _ => return Err("it goes somewhere else".into()),
                }
            }
            at = next;
        }
        self.land(ahead.remove(&at), &mut falls, &mut left, edges.len())?;
        if at != p.to || !ahead.is_empty() {
            return Err("an instruction begins within another one".into());
        }
        if falls {
            // What fills the room in front of a loop.
            let mut next = Vec::with_capacity(edges.len());
            for e in &edges {
                let (b, before) = self.along(e)?;
                self.back(before);
                next.push(self.f.blocks[b as usize]);
            }
            while !next.contains(&Some(at)) {
                let next = self.decode(at)?;
                if self.step.flow != Flow::Next || !self.step.writes.is_empty() || self.step.sp != SpChange::Add(0) {
                    return Err("the code goes on behind the end of the block".into());
                }
                at = next;
            }
            self.goes_on(end, at, &edges, &left, &mut taken)?;
            finished = true;
        }
        let known = match end {
            End::Branch { known, .. } => known.is_some(),
            End::Switch { .. } => matches!(p.args[..], [Place::Const(_)]),
            _ => false,
        };
        // Where each number of a [`End::Switch`] goes has been looked at.
        let all = matches!(end, End::Switch { .. }) || known;
        if !finished || !all && taken.contains(&false) {
            return Err("the code does not go to every block that follows".into());
        }
        if tests && !known && !self.one_way(&edges)? {
            self.whole(by, 0, args)?;
            if let Some(asks) = real {
                let mut to = [0; 2];
                for (to, e) in to.iter_mut().zip(&edges) {
                    let (b, before) = self.along(e)?;
                    self.back(before);
                    *to = self.f.blocks[b as usize].ok_or("an edge goes nowhere")?;
                }
                self.address = p.from;
                self.trial.branch(
                    World { image: self.p.image, ends: &self.p.ends, around: &self.around },
                    asks,
                    &self.given,
                    p.from,
                    to,
                )?;
            }
        }
        Ok(())
    }

    /// Whether all edges end in the same block, so that nothing has to decide between them.
    fn one_way(&mut self, edges: &[&Edge]) -> Result<bool, String> {
        let mut to = None;
        let mut one = true;
        for e in edges {
            let (b, before) = self.along(e)?;
            self.back(before);
            one &= *to.get_or_insert(b) == b;
        }
        Ok(one)
    }

    /// The status with which the program ends is where the system takes it.
    fn status(&mut self, a: Arg) -> Result<(), String> {
        let place = Place::Reg(if self.p.image.arch == Arch::X86_64 { 7 } else { 0 });
        self.expect(a, place, self.state.sp, format_args!("the status"))
    }

    /// At a place in the code of an end to which `ahead` has jumped, if anything has. `falls`: the instruction before it
    /// goes on here too, with the edges of `left`, of `all`.
    fn land(&mut self, ahead: Option<Way>, falls: &mut bool, left: &mut Left, all: usize) -> Result<(), String> {
        let Some(mut way) = ahead else { return Ok(()) };
        if *falls {
            way = meet(way, &(std::mem::take(&mut self.state), left.clone()), all, &mut self.tokens)?;
        }
        (self.state, *left) = way;
        *falls = true;
        Ok(())
    }

    /// The code goes on at `to` with what is `left`.
    fn goes_on(&mut self, end: &End, to: u64, edges: &[&Edge], left: &Left, taken: &mut [bool]) -> Result<(), String> {
        if !matches!(end, End::Switch { .. }) {
            return self.goes(to, &edges[left.edges.clone()], &mut taken[left.edges.clone()]);
        }
        // Each of the numbers has its edge, and the last one is also for those that have none.
        let last = edges.len() - 1;
        for k in 0..=last {
            let to_last = if k == last { u64::MAX } else { k as u64 };
            if left.numbers.any(k as u64, to_last) {
                self.goes(to, &edges[k..k + 1], &mut taken[k..k + 1])?;
            }
        }
        Ok(())
    }

    /// What the instruction that was read gets out of a table of distances for the number `a`, once it is done and the token
    /// of its result is there. `before`: what the code has got so far.
    fn fetches(&mut self, a: Arg, before: Option<Fetched>) -> Result<Option<impl Fn(Token) -> Fetched>, String> {
        let number = self.arg(a, 0);
        let constant = |r: Reg| match self.tokens.kind(self.state.reg(r, 0)) {
            Kind::Const(k) => Some(k),
            _ => None,
        };
        let done = |target: bool, table: u64| move |t: Token| if target { Fetched::Target(t, table) } else { Fetched::Distance(t, table) };
        if let Some((from, bytes)) = self.step.load.filter(|(a, _)| a.index) {
            const OTHER: &str = "it reads another entry of a table than that of the number";
            let table = from.base.filter(|r| (*r as usize) < REGS).and_then(constant).ok_or(OTHER)?;
            // 8 bytes on x86-64, and 4 with a sign on ARM64.
            let (shift, extend) = if self.p.image.arch == Arch::X86_64 { (3, None) } else { (2, Some(Extend::Sign)) };
            let entry = self.step.scaled.is_some_and(|(r, by)| by == shift && self.state.reg(r, 0) == number);
            if !entry || from.disp != 0 || bytes != 1 << shift || extend.is_some() && self.step.extend != extend {
                return Err(OTHER.into());
            }
            return match self.step.onto {
                Some(r) if constant(r) == Some(table) => Ok(Some(done(true, table))),
                Some(_) => Err("it adds an entry of a table to something else than the address of the table".into()),
                None => Ok(Some(done(false, table))),
            };
        }
        // The sum of the two, in any order.
        let (Some(Fetched::Distance(t, table)), Some(Address { base: Some(x), disp: 0, .. }), Some((y, 0))) =
            (before, self.step.sum, self.step.added)
        else {
            return Ok(None);
        };
        let sum = [(x, y), (y, x)].into_iter().any(|(x, y)| x != SP && self.state.reg(x, 0) == t && constant(y) == Some(table));
        Ok(sum.then(|| done(true, table)))
    }

    /// A jump by the table at `at`, for `numbers`. `absolute`: its entries are addresses, and not distances from there.
    fn table(&mut self, at: u64, absolute: bool, edges: &[&Edge], numbers: &Numbers, taken: &mut [bool]) -> Result<(), String> {
        let last = edges.len() as u64 - 1;
        if numbers.any(last + 1, u64::MAX) {
            return Err("it jumps by a table, also for numbers that are not in it".into());
        }
        for k in (0..=last).filter(|k| numbers.any(*k, *k)) {
            let to = if self.p.image.arch == Arch::X86_64 {
                self.around.word(at + 8 * k).map(|to| if absolute { to } else { at.wrapping_add(to) })
            } else {
                let four = self.around.bytes(at + 4 * k).get(..4).and_then(|b| b.try_into().ok());
                four.map(|b| at.wrapping_add_signed(i32::from_le_bytes(b).into()))
            };
            let k = k as usize;
            self.goes(to.ok_or("there is no table of jumps")?, &edges[k..k + 1], &mut taken[k..k + 1])?;
        }
        Ok(())
    }

    /// The function gives back what belongs to its caller.
    fn leave(&mut self, also: Kept) -> Result<(), String> {
        if self.state.sp != 0 {
            return Err(format!("it returns with the stack pointer moved by {}", self.state.sp));
        }
        let back = match self.p.image.arch {
            Arch::X86_64 => self.state.stack.get(0).is_some_and(|t| self.tokens.kind(t) == Kind::Return),
            Arch::Arm64 => self.tokens.kind(self.state.reg(arm64::LR, 0)) == Kind::Entry(u16::from(arm64::LR) * LANES as u16),
        };
        if !back {
            return Err("the return address is lost".into());
        }
        let mut kept = also;
        for c in &self.cells {
            let c = *c as usize;
            if self.tokens.kind(self.state.regs[c]) != Kind::Entry(c as u16) {
                if self.p.convention.has(c) {
                    return Err(format!("{} belongs to the caller and is not given back", register(self.p.image.arch, (c / LANES) as Reg)));
                }
                kept.remove(c);
            }
        }
        // Words that nobody follows here.
        if self.p.image.arch == Arch::X86_64 && !self.f.source.words.contains(&4) {
            (16..REGS).for_each(|r| (2..LANES).for_each(|lane| kept.remove(r * LANES + lane)));
        }
        self.kept = self.kept.and(kept);
        Ok(())
    }

    fn ret(&mut self, args: &[Arg]) -> Result<(), String> {
        self.leave(Kept::ALL)?;
        let results = self.p.results(self.f.number);
        if args.len() != results.len() {
            return Err("it returns another number of values".into());
        }
        for (k, (a, p)) in args.iter().zip(results).enumerate() {
            self.expect(*a, *p, 0, format_args!("result {k}"))?;
        }
        Ok(())
    }

    fn tail(&mut self, n: u32, args: &[Arg], to: u64) -> Result<(), String> {
        let arch = self.p.image.arch;
        let p = self.p;
        let (name, params) = p.callee(n, to).ok_or("it goes on in another function")?;
        self.leave(self.left(n))?;
        if self.p.results(n) != self.p.results(self.f.number)
            || own_above(params, self.p.results(n), arch).1 > self.around.above.1
            || args.len() != params.len()
        {
            return Err(format!("`{name}` returns or takes other values"));
        }
        for (k, (a, p)) in args.iter().zip(params).enumerate() {
            self.expect(*a, *p, 0, format_args!("argument {k}"))?;
        }
        Ok(())
    }
}

impl End {
    fn args(&self) -> &[Arg] {
        match self {
            End::Jump(_) => &[],
            End::Branch { args, .. } | End::Ret(args) | End::Tail(_, args) => args,
            End::Switch { arg, .. } | End::Exit(arg) => std::slice::from_ref(arg),
        }
    }

    fn edges(&self) -> impl Iterator<Item = &Edge> {
        match self {
            End::Jump(e) => std::slice::from_ref(e),
            End::Branch { edges, .. } => &edges[..],
            End::Switch { edges, .. } => edges,
            End::Ret(_) | End::Tail(..) | End::Exit(_) => &[],
        }
        .iter()
    }
}

fn args_of(insts: &[Inst]) -> impl Iterator<Item = Arg> + '_ {
    insts.iter().flat_map(|i| i.args.iter().copied())
}

fn name(a: Arg) -> String {
    match a {
        Arg::Value(v) => format!("v{v}"),
        Arg::Const(k) => format!("the constant {k:#x}"),
    }
}

fn register(arch: Arch, r: Reg) -> String {
    const INTS: [&str; 8] = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"];
    match (arch, r) {
        (Arch::X86_64, 0..=7) => INTS[r as usize].into(),
        (Arch::X86_64, 8..=15) => format!("r{r}"),
        (Arch::X86_64, _) => format!("xmm{}", r - 16),
        (Arch::Arm64, 0..=31) => format!("x{r}"),
        (Arch::Arm64, _) => format!("v{}", r - 32),
    }
}
