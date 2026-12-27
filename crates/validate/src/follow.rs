//! Follows the code of a function along its graph.
//!
//! At the start of each block the validator knows in which registers and words of the stack each value is that is
//! needed from there on: in those in which it is on every way to the block. It begins with what the first way says and
//! goes through a block again when another way knows less, until nothing changes. An error on the way is one in the
//! end, as there is never more to know than the first time.

use crate::list::Grouped;
use crate::machine::{
    Address, Around, Asks, Flags, Flow, Item, Kept, Kind, Slot, SpChange, State, Step, Token, Tokens, Write, LANES, NOTHING, REGS, SP,
};
use crate::origin::{Known, Origins, Set, BEFORE, ELSE};
use crate::{arm64, x86, Arch, Arg, Compiled, Does, Edge, End, Fault, Image, Inst, Place, Point, Reg, Report, Stop, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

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

struct Program<'a> {
    image: &'a Image<'a>,
    at: HashMap<u64, usize>,
    /// The last place in the list for each number.
    last: HashMap<u32, usize>,
    kept: HashMap<u32, Kept>,
    /// Where the results of each function are, for a function that ends in tail calls only those of the called one.
    /// One that is not here never returns.
    results: HashMap<u32, Vec<Place>>,
    leaves: HashMap<u64, Kept>,
    ends: HashSet<u64>,
    convention: Kept,
}

pub(crate) fn program(image: &Image, leaves: HashMap<u64, Kept>) -> Result<Report, Fault> {
    let mut p = Program {
        image,
        at: image.functions.iter().enumerate().map(|(k, f)| (f.start, k)).collect(),
        last: image.functions.iter().enumerate().map(|(k, f)| (f.number, k)).collect(),
        kept: HashMap::new(),
        results: results(image)?,
        leaves,
        ends: image.ends.iter().copied().collect(),
        convention: Kept::convention(image.arch),
    };
    let mut report = Report::default();
    let mut room = Room::default();
    for (k, f) in image.functions.iter().enumerate() {
        let mut g = Follower::new(&p, k, room);
        let kept = g.all().map_err(|message| Fault { function: f.source.name.clone(), at: g.now, address: g.address, message })?;
        report.functions += 1;
        report.instructions += f.source.blocks.iter().map(|b| b.insts.len() + 1).sum::<usize>();
        report.steps += g.steps;
        report.tokens = report.tokens.max(g.most);
        report.constants += g.seen.0;
        report.unseen += g.seen.1;
        room = g.room();
        p.kept.entry(f.number).and_modify(|all| *all = all.and(kept)).or_insert(kept);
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
        let function = self.at.get(&to).map(|k| &self.image.functions[*k]).filter(|f| f.number == n);
        let stub = || self.image.stubs.iter().find(|s| (s.number, s.start) == (n, to));
        function.map(|f| (&f.source.name[..], &f.params[..])).or_else(|| stub().map(|s| (&s.name[..], &s.params[..])))
    }

    /// The registers that a call of function `number` leaves as they are, asked by the one at place `from`. Before
    /// all code of it has been followed that is what the convention says, which is checked of every function.
    fn kept(&self, number: u32, from: usize) -> Kept {
        match self.last.get(&number) {
            Some(last) if *last < from => self.kept[&number],
            _ => self.convention,
        }
    }
}

/// An operand of an instruction, or its upper half.
struct Held {
    reg: Reg,
    lane: u8,
    token: Token,
    moved: bool,
}

/// A register that has at these addresses only values from `first` to `last`.
struct Counter {
    reg: Reg,
    first: i64,
    last: i64,
    body: std::ops::Range<u64>,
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
}

/// What one function leaves to the next, which would ask for the same memory again.
#[derive(Default)]
struct Room {
    tokens: Tokens,
    state: State,
    classes: Vec<(u32, u32)>,
    made: u32,
    all: Vec<(Arg, Place, Token)>,
}

struct Follower<'a> {
    p: &'a Program<'a>,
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
    /// The operands that it compares: the flags have to be of them.
    compared: Set,
    /// The operands of the instruction, while it begins.
    all: Vec<(Arg, Place, Token)>,
    /// The operands that are constants, and those that the code has to read.
    known: Vec<Known>,
    needs: Set,
    /// How many constants are in the code, and how many are not.
    seen: (usize, usize),
    step: Step,
    steps: usize,
    /// The most tokens that a visit of a block took.
    most: usize,
    /// For the message.
    now: Option<(u32, u32)>,
    address: u64,
}

impl<'a> Follower<'a> {
    fn new(p: &'a Program<'a>, me: usize, mut room: Room) -> Follower<'a> {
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
            compared: 0,
            all: room.all,
            known: Vec::new(),
            needs: 0,
            seen: (0, 0),
            step: Step::default(),
            steps: 0,
            most: 0,
            now: None,
            address: f.start,
        }
    }

    fn room(self) -> Room {
        Room { tokens: self.tokens, state: self.state, classes: self.classes, made: self.made, all: self.all }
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
            if self.found(p, lane, self.state.sp).is_some_and(|old| self.state.flags.contains(&old)) {
                self.state.flags.push(t);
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

    fn decode(&mut self, at: u64) -> Result<u64, String> {
        self.address = at;
        self.steps += 1;
        let bytes = self.around.bytes(at);
        match self.p.image.arch {
            Arch::X86_64 => x86::decode(bytes, at, &mut self.step)?,
            Arch::Arm64 => arm64::decode(bytes, at, &mut self.step)?,
        }
        Ok(at + self.step.len)
    }

    /// Does the instruction that was read at `at`.
    fn run(&mut self, at: u64) -> Result<(), String> {
        self.state.run(&self.step, &mut self.tokens, &self.around)?;
        if self.p.image.arch == Arch::X86_64 && x86::clears_upper(self.around.bytes(at)) {
            let zero = self.tokens.of(Kind::Const(0));
            (16..32).for_each(|r| (2..4).for_each(|lane| self.state.set(r, lane, zero)));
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
        let mut at = f.start;
        while at < first {
            let next = self.decode(at)?;
            match self.step.flow {
                Flow::Next => self.run(at)?,
                // There is code for another processor, too.
                Flow::Branch(to) => {
                    let other = self.p.at.get(&to).map(|k| &self.p.image.functions[*k]);
                    let same = other.is_some_and(|o| o.number == f.number && o.params == f.params);
                    let untouched = self.cells.iter().all(|c| self.tokens.kind(self.state.regs[*c as usize]) == Kind::Entry(*c));
                    if !same || !untouched || self.state.sp != 0 {
                        return Err("it jumps to something else before it has begun".into());
                    }
                }
                _ => return Err("it ends before it has begun".into()),
            }
            at = next;
        }
        if at != first {
            return Err("an instruction begins within another one".into());
        }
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
        let mut flags: Vec<u32> = self.state.flags.iter().map(|t| classes[*t as usize]).filter(|c| c.1 == made).map(|c| c.0).collect();
        flags.sort_unstable();
        flags.dedup();
        self.classes = classes;
        Entry { sp: self.state.sp, words, cells, fixed, flags }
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
        let insts = &block.insts[first..first + count];
        let (args, results) = (insts.iter().flat_map(|i| &i.args), insts.iter().flat_map(|i| &i.results));
        if args.clone().count() != p.args.len() || results.clone().count() != p.results.len() {
            return Err("the description of its operands does not fit".into());
        }
        let needed = insts.iter().any(|i| i.does != Does::Compute) || p.results.iter().any(|r| *r != Place::Nowhere);
        if needed {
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
        let about = if let [one] = insts { (one.loose, one.count, one.compares) } else { (0, None, false) };
        // What a call does is not of its operands: it has them where they belong, and the result is new.
        if call.is_some() {
            from.by_ref().for_each(drop);
        } else if p.args.len() > SECOND {
            return Err("it has more operands than this check knows".into());
        }
        self.begin(&mut from, &p.args, about);
        self.region(call, insts.iter().find_map(|i| i.stops), p)?;
        match insts {
            _ if call.is_some() || !needed => {}
            [one] => self.made(one, p)?,
            several => self.beside(several, p)?,
        }
        for (v, place) in results.zip(&p.results) {
            self.define(*v, *place)?;
        }
        Ok(())
    }

    /// Before the code of an instruction with these operands: where they are.
    /// The others are those of the instruction.
    fn begin(&mut self, args: &mut dyn Iterator<Item = Arg>, places: &[Place], (loose, count, compares): (u32, Option<u64>, bool)) {
        let mut made = std::mem::take(&mut self.state.made);
        made.clear();
        self.known.clear();
        self.needs = 0;
        let mut all = std::mem::take(&mut self.all);
        all.clear();
        all.extend(args.zip(places).map(|(a, p)| (a, *p, self.arg(a, 0))));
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
        made.step(&self.step, self.state.sp, &self.known, word);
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
        if i.stops.is_some() && !made.jumps {
            return Err("nothing asks whether the result fits".into());
        }
        if i.does == Does::Effect {
            if !made.stores && !made.jumps {
                return Err("there is no code for it".into());
            }
            from = made.stored | made.went;
        }
        if i.stops.is_some() {
            if made.went & BEFORE != 0 {
                return Err("it asks a comparison from before whether the result fits".into());
            }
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
                Place::Reg(r) if made.every >> r & 1 == 1 => from |= words.fold(0, |m, lane| m | made.of(r, lane)),
                Place::Reg(_) if i.same.and_then(|k| p.args.get(k as usize)) == Some(place) => return Ok(()),
                Place::Reg(r) => {
                    let on = if made.some >> r & 1 == 1 { " on every way" } else { "" };
                    return Err(format!("it does not write its result to {}{on}", register(self.p.image.arch, r)));
                }
                Place::Stack(at) => {
                    let at = self.state.sp + at;
                    if made.wrote(at, 8 * i64::from(words.end)) {
                        from |= words.fold(0, |m, lane| m | made.stack(at + 8 * i64::from(lane), 8));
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
    fn region(&mut self, call: Option<Does>, stop: Option<Stop>, p: &Point) -> Result<(), String> {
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
                at = self.stops(stop, to, next)?;
                continue;
            }
            if let Flow::Branch(_) | Flow::Jump(_) | Flow::Stop = flow {
                if call.is_some() {
                    return Err("there is a jump in a call".into());
                }
                let on = self.straight(at, p.to)?;
                written |= self.ways(at, p, on, allowed, written)?;
                at = on;
                continue;
            }
            self.reads(allowed | written)?;
            written |= self.written();
            read |= self.step.reads;
            self.trace()?;
            self.run(at)?;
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
        Ok(())
    }

    /// A sum that does not fit ends the program: the jump that was read last goes to `to`, or on to `next`, and one of the
    /// two leads to the end with the message. The other one is where the code goes on.
    fn stops(&mut self, stop: Stop, to: u64, next: u64) -> Result<u64, String> {
        let fits = match self.step.asks {
            Some(Asks::Same(same)) if stop.differs => same,
            Some(Asks::Overflow(over)) if !stop.differs => !over,
            _ => return Err("it does not ask whether the result fits".into()),
        };
        let (ends, on) = if fits { (next, to) } else { (to, next) };
        self.complains(stop.text, ends)?;
        Ok(on)
    }

    /// Whether the code at `at` does nothing but end the program with this message.
    fn complains(&mut self, text: u64, mut at: u64) -> Result<(), String> {
        const NOT: &str = "it does not end the program where the result does not fit";
        /// Room for two constants and jumps that go far.
        const MOST: usize = 12;
        let (routine, reg) = self.p.image.overflow.ok_or(NOT)?;
        let mut made: Vec<(Reg, u64)> = Vec::new();
        let has = |made: &[(Reg, u64)], r: Reg| made.iter().find(|m| m.0 == r).map(|m| m.1);
        for _ in 0..MOST {
            if at == routine {
                return match has(&made, reg) {
                    Some(k) if k == text => Ok(()),
                    _ => Err("it ends the program with another message where the result does not fit".into()),
                };
            }
            let next = self.decode(at)?;
            at = match self.step.flow {
                Flow::Next => next,
                Flow::Jump(to) => to,
                Flow::JumpTo(r) => has(&made, r).ok_or(NOT)?,
                _ => return Err(NOT.into()),
            };
            for w in &self.step.writes {
                let k = match w.from {
                    Item::Const(k) => Some(k),
                    Item::Sum(r, more) => has(&made, r).map(|k| k.wrapping_add_signed(more)),
                    Item::Insert(r, k, place) => has(&made, r).map(|x| x & !(0xFFFF << place) | u64::from(k) << place),
                    _ => None,
                };
                let (Slot::Reg(r, 0), Some(k)) = (w.to, k) else { return Err(NOT.into()) };
                made.retain(|m| m.0 != r);
                made.push((r, k));
            }
        }
        Err(NOT.into())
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

    fn ints(&self) -> std::ops::Range<Reg> {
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
        let mut flags = std::mem::take(&mut self.state.flags);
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
                    if let crate::machine::Where::Stack(at) = self.state.locate(a, &self.tokens) {
                        stack.push((at, at + i64::from(w.bytes)));
                    }
                }
            }
        }
        self.state.flags = flags;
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
                        old.meet(&made);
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
                self.p.kept(n, self.me)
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
        // what it knew when it jumped.
        let mut ahead: BTreeMap<u64, State> = BTreeMap::new();
        let mut table = None;
        // On x86-64 where such a jump goes, once it is computed.
        let mut entry = None;
        let mut at = p.from;
        let mut falls = true;
        let mut finished = false;
        // A comparison reads its operands, and nothing else.
        let tests = matches!(end, End::Branch { .. } | End::Switch { .. });
        if tests {
            self.begin(&mut args.iter().copied(), &p.args, (0, None, matches!(end, End::Branch { .. })));
        }
        let mut by = 0;
        let mut may = p.args.iter().fold(self.always(), |m, a| if let Place::Reg(r) = a { m | 1 << r } else { m });
        self.gone = 0;
        self.bottom = self.state.sp;
        self.ranges = p.args.iter().filter_map(|a| if let Place::Stack(at) = a { Some((*at, at + 8)) } else { None }).collect();
        while at < p.to {
            self.land(ahead.remove(&at), &mut falls)?;
            let next = self.decode(at)?;
            // Without a free register for the jump by a table, one is put on the stack and taken back.
            let own = matches!(end, End::Switch { .. })
                && (self.step.sp == SpChange::Add(-8) || self.step.load == Some((Address::based(SP, 0), 8)) && entry.is_some());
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
                if let Some((a, _)) = self.step.load.filter(|(a, _)| a.index) {
                    if let Some(Kind::Const(t)) = a.base.filter(|r| (*r as usize) < REGS).map(|r| self.tokens.kind(self.state.reg(r, 0))) {
                        table = Some(t);
                    }
                }
                let flow = self.known(self.step.flow);
                match flow {
                    Flow::Next => {
                        self.run(at)?;
                        if let ([Write { to: Slot::Reg(r, 0), .. }], Some((a, 8))) = (&self.step.writes[..], self.step.load) {
                            entry = (a.index && table.is_some()).then(|| self.state.reg(*r, 0));
                        }
                    }
                    // Up to the end of the code, behind which there may be something that fills the room in front of a loop.
                    Flow::Branch(to) if at < to && to <= p.to => match ahead.get_mut(&to) {
                        Some(other) => {
                            if !other.meet(&self.state, &mut self.tokens) {
                                return Err("two ways meet with different stacks".into());
                            }
                        }
                        None => _ = ahead.insert(to, self.state.clone()),
                    },
                    Flow::Branch(to) => self.goes(to, &edges, &mut taken)?,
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
                            _ => self.goes(to, &edges, &mut taken)?,
                        }
                    }
                    Flow::Table(_, _) | Flow::JumpTo(_) if matches!(end, End::Switch { .. }) => {
                        if let (Flow::JumpTo(r), Arch::X86_64) = (flow, self.p.image.arch) {
                            if entry != Some(self.state.reg(r, 0)) {
                                return Err("it jumps to something else than an entry of a table".into());
                            }
                        }
                        (falls, finished) = (false, true);
                        self.table(flow, table, &edges, &mut taken)?;
                    }
                    // The address is on the stack if no register is free.
                    Flow::Ret if matches!(end, End::Switch { .. }) => {
                        let on_top = self.state.stack.get(self.state.sp);
                        if on_top.is_none() || on_top != entry {
                            return Err("it returns to something else than an entry of a table".into());
                        }
                        by |= self.state.made.stack(self.state.sp, 8);
                        self.state.sp += 8;
                        (falls, finished) = (false, true);
                        self.table(Flow::JumpTo(0), table, &edges, &mut taken)?;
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
        self.land(ahead.remove(&at), &mut falls)?;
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
            self.goes(at, &edges, &mut taken)?;
            finished = true;
        }
        let known = match end {
            End::Branch { known, .. } => *known,
            End::Switch { .. } => matches!(p.args[..], [Place::Const(_)]),
            _ => false,
        };
        if !finished || !known && taken.contains(&false) {
            return Err("the code does not go to every block that follows".into());
        }
        if tests && !known && !self.one_way(&edges)? {
            self.whole(by, 0, args)?;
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
    /// goes on here too.
    fn land(&mut self, ahead: Option<State>, falls: &mut bool) -> Result<(), String> {
        let Some(ahead) = ahead else { return Ok(()) };
        if !*falls {
            self.state = ahead;
        } else if !self.state.meet(&ahead, &mut self.tokens) {
            return Err("two ways meet with different stacks".into());
        }
        *falls = true;
        Ok(())
    }

    /// A jump by a table: `at` is where it is if its entries are distances, as on ARM64 and in libraries.
    fn table(&mut self, flow: Flow, at: Option<u64>, edges: &[&Edge], taken: &mut [bool]) -> Result<(), String> {
        for k in 0..edges.len() as u64 {
            let to = match flow {
                Flow::Table(at, _) => {
                    self.around.bytes(at + 8 * k).get(..8).map(|b| u64::from_le_bytes(b.try_into().expect("eight bytes")))
                }
                _ if self.p.image.arch == Arch::X86_64 => at.and_then(|at| {
                    let b = self.around.bytes(at + 8 * k).get(..8)?;
                    Some(at.wrapping_add(u64::from_le_bytes(b.try_into().expect("eight bytes"))))
                }),
                _ => at.and_then(|at| {
                    let b = self.around.bytes(at + 4 * k).get(..4)?;
                    Some(at.wrapping_add_signed(i32::from_le_bytes(b.try_into().expect("four bytes")).into()))
                }),
            };
            let to = to.ok_or("there is no table of jumps")?;
            let k = k as usize;
            self.goes(to, &edges[k..k + 1], &mut taken[k..k + 1])?;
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
        self.leave(self.p.kept(n, self.me))?;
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
