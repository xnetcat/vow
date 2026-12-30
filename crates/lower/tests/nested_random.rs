//! Random data types that contain themselves through others, copyable and linear ones, with vectors:
//! values of them are borrowed, copied, compared, shown, taken apart, made again by a function that calls
//! itself under a constructor, moved through a group, kept by stored
//! functions and used by several threads. Many of their numbers take one, two or four bytes in memory
//! (docs/LANGUAGE.md 9.3), and are often the first or the last one that fits. The generator knows what each program prints. Every
//! program runs in the interpreter, natively with and without the optimiser and as WebAssembly, and
//! must leave no block behind; a block freed twice shows as a wrong text or a wrong count.
//!
//! `VOW_NESTED=FROM..TO cargo test -p vow-lower --test nested_random` runs these seeds instead.

mod common;

use std::fmt::Write as _;

use common::{eq_and_show, run_all_files};

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % n as u64) as usize
    }
    fn percent(&mut self, p: usize) -> bool {
        self.below(100) < p
    }
}

#[derive(Clone, Debug)]
enum Ty {
    Int,
    /// A number of the type with this place in `SMALL`.
    Small(usize),
    Bool,
    Str,
    /// The type that is being declared.
    Itself,
    Param(usize),
    /// A type declared before, by its number, with its arguments.
    Data(usize, Vec<Ty>),
    Vec(Box<Ty>),
}

/// Types of numbers that take less than 8 bytes in memory: the name, the least number and the largest.
const SMALL: [(&str, i64, i64); 9] = [
    ("u8", 0, 255),
    ("i8", -128, 127),
    ("u16", 0, 65535),
    ("i16", -32768, 32767),
    ("u32", 0, 4294967295),
    ("i32", -2147483648, 2147483647),
    ("Under(256)", 0, 255),
    ("Around(128)", -128, 128),
    ("Around(32768)", -32768, 32768),
];

struct Data {
    name: String,
    /// The parameters, and whether each is `Own`.
    params: Vec<bool>,
    linear: bool,
    ctors: Vec<Vec<Ty>>,
}

#[derive(Clone)]
enum Value {
    Int(i64),
    Bool(bool),
    Str(usize),
    Ctor(usize, Vec<Value>),
    Vec(Vec<Value>),
}

/// The types of one case, the last of which is the root, without parameters.
struct Types(Vec<Data>);

fn is_linear(t: &Ty, ds: &[Data], me: &Data) -> bool {
    match t {
        Ty::Int | Ty::Small(_) | Ty::Bool => false,
        Ty::Str | Ty::Vec(_) => true,
        Ty::Itself => me.linear,
        Ty::Param(k) => me.params[*k],
        Ty::Data(i, _) => ds[*i].linear,
    }
}

/// Whether the type that is being declared occurs in `t`.
fn has_itself(t: &Ty) -> bool {
    match t {
        Ty::Itself => true,
        Ty::Data(_, args) => args.iter().any(has_itself),
        Ty::Vec(t) => has_itself(t),
        _ => false,
    }
}

/// Whether `t` may be copied and has the type that is being declared as an argument.
fn copyable_around_itself(t: &Ty, ds: &[Data]) -> bool {
    match t {
        Ty::Data(i, args) => (!ds[*i].linear && has_itself(t)) || args.iter().any(|a| copyable_around_itself(a, ds)),
        Ty::Vec(t) => copyable_around_itself(t, ds),
        _ => false,
    }
}

/// A type for a field of `me`; a linear one only when `linear` allows it.
fn random_type(r: &mut Rng, ds: &[Data], me: &Data, linear: bool, depth: usize) -> Ty {
    for _ in 0..50 {
        let t = match r.below(10) {
            0 if r.percent(65) => Ty::Small(r.below(SMALL.len())),
            0 => Ty::Int,
            1 => Ty::Bool,
            2 => Ty::Str,
            3 => Ty::Itself,
            4 | 5 if !me.params.is_empty() => Ty::Param(r.below(me.params.len())),
            6..=8 if !ds.is_empty() && depth > 0 => {
                let i = r.below(ds.len());
                let arg = |own: &bool| {
                    // The type itself is what makes a case interesting.
                    let me_too = *own && me.linear && r.percent(40);
                    let sort = *own && r.percent(75);
                    if me_too {
                        Ty::Itself
                    } else {
                        random_type(r, ds, me, sort, depth - 1)
                    }
                };
                Ty::Data(i, ds[i].params.iter().map(arg).collect())
            }
            9 if depth > 0 => {
                let sort = r.percent(60);
                Ty::Vec(Box::new(random_type(r, ds, me, sort, depth - 1)))
            }
            _ => continue,
        };
        if linear || !is_linear(&t, ds, me) {
            return t;
        }
    }
    Ty::Int
}

impl Types {
    fn random(r: &mut Rng, case: usize) -> Types {
        let mut ds: Vec<Data> = Vec::new();
        let n = 1 + r.below(3);
        for i in 0..=n {
            let root = i == n;
            let mut d = Data { name: format!("T{case}_{i}"), params: Vec::new(), linear: root || r.percent(45), ctors: Vec::new() };
            if !root {
                d.params = (0..1 + r.below(2)).map(|_| r.percent(75)).collect();
            }
            for _ in 0..1 + r.below(3) {
                let mut fields = Vec::new();
                for _ in 0..usize::from(root) + r.below(4) {
                    // A recursive type that may be copied does not exist at run time.
                    let t = random_type(r, &ds, &d, d.linear, 2);
                    fields.push(if !d.linear && has_itself(&t) { Ty::Int } else { t });
                }
                d.ctors.push(fields);
            }
            ds.push(d);
        }
        Types(ds)
    }

    fn root(&self) -> &Data {
        self.0.last().expect("a root")
    }

    fn show_type(&self, t: &Ty, me: &Data) -> String {
        match t {
            Ty::Int => "i64".into(),
            Ty::Small(k) => SMALL[*k].0.into(),
            Ty::Bool => "Bool".into(),
            Ty::Str => "Str".into(),
            Ty::Itself if me.params.is_empty() => me.name.clone(),
            Ty::Itself => format!("{}({})", me.name, (0..me.params.len()).map(|k| format!("P{k}")).collect::<Vec<_>>().join(", ")),
            Ty::Param(k) => format!("P{k}"),
            Ty::Data(i, args) => {
                format!("{}({})", self.0[*i].name, args.iter().map(|a| self.show_type(a, me)).collect::<Vec<_>>().join(", "))
            }
            Ty::Vec(t) => format!("vec.Vec({})", self.show_type(t, me)),
        }
    }

    fn declarations(&self) -> String {
        let mut s = String::new();
        for d in &self.0 {
            let params: Vec<String> =
                d.params.iter().enumerate().map(|(k, own)| format!("P{k}: {}", if *own { "Own" } else { "Type" })).collect();
            let params = if params.is_empty() { String::new() } else { format!("({})", params.join(", ")) };
            let ctors: Vec<String> = d
                .ctors
                .iter()
                .enumerate()
                .map(|(c, fields)| {
                    let fields: Vec<String> = fields.iter().enumerate().map(|(j, t)| format!("f{j}: {}", self.show_type(t, d))).collect();
                    if fields.is_empty() {
                        format!("c{c}")
                    } else {
                        format!("c{c}({})", fields.join(", "))
                    }
                })
                .collect();
            let (own, words) = if d.linear { (" : Own", "free, clone, eq, show") } else { ("", "eq, show") };
            let _ = writeln!(s, "type {}{params}{own} {{ {} }} derive ({words})", d.name, ctors.join(", "));
        }
        s
    }

    /// A type of a field, with the parameters of its data type replaced; `whole` is that type.
    fn at(t: &Ty, args: &[Ty], whole: &Ty) -> Ty {
        match t {
            Ty::Param(k) => args[*k].clone(),
            Ty::Itself => whole.clone(),
            Ty::Data(i, a) => Ty::Data(*i, a.iter().map(|t| Self::at(t, args, whole)).collect()),
            Ty::Vec(t) => Ty::Vec(Box::new(Self::at(t, args, whole))),
            t => t.clone(),
        }
    }

    /// The types of the fields of `t`, a data type that occurs in the root.
    fn fields(&self, t: &Ty, ctor: usize) -> Vec<Ty> {
        let (d, args): (&Data, &[Ty]) = match t {
            Ty::Data(i, args) => (&self.0[*i], args),
            _ => (self.root(), &[]),
        };
        d.ctors[ctor].iter().map(|f| Self::at(f, args, t)).collect()
    }

    fn data(&self, t: &Ty) -> &Data {
        if let Ty::Data(i, _) = t {
            &self.0[*i]
        } else {
            self.root()
        }
    }

    /// A value, or nothing when `depth` is not enough for one; `left` bounds its size.
    fn value(&self, r: &mut Rng, t: &Ty, depth: usize, left: &mut usize) -> Option<Value> {
        *left = left.checked_sub(1)?;
        match t {
            Ty::Int => Some(Value::Int(r.below(1000) as i64)),
            Ty::Small(k) => {
                let (_, lo, hi) = SMALL[*k];
                Some(Value::Int([lo, hi, lo + r.below((hi - lo) as usize) as i64][r.below(3)]))
            }
            Ty::Bool => Some(Value::Bool(r.percent(50))),
            Ty::Str => Some(Value::Str(r.below(100_000))),
            Ty::Vec(t) => {
                let n = if depth == 0 { 0 } else { r.below(4) };
                Some(Value::Vec((0..n).map_while(|_| self.value(r, t, depth - 1, left)).collect()))
            }
            _ if depth == 0 => None,
            _ => {
                let n = self.data(t).ctors.len();
                let first = r.below(n);
                (0..n).map(|k| (first + k) % n).find_map(|c| {
                    let fields = self.fields(t, c);
                    let values = fields.iter().map(|f| self.value(r, f, depth - 1, left)).collect::<Option<Vec<_>>>()?;
                    Some(Value::Ctor(c, values))
                })
            }
        }
    }

    /// The expression that makes `v`, of the type `t`.
    fn expr(&self, t: &Ty, v: &Value) -> String {
        match (t, v) {
            (Ty::Str, Value::Str(n)) => format!("Str.from_i64({n})"),
            (Ty::Vec(t), Value::Vec(vs)) => {
                let ty = self.show_type(t, self.root());
                vs.iter().fold(format!("vec.new({ty})"), |e, v| format!("vec.push({ty}, {e}, {})", self.expr(t, v)))
            }
            (_, Value::Ctor(c, vs)) => {
                let types = if let Ty::Data(_, args) = t { args.as_slice() } else { &[] };
                let types = types.iter().map(|a| self.show_type(a, self.root()));
                let args: Vec<String> = types.chain(self.fields(t, *c).iter().zip(vs).map(|(t, v)| self.expr(t, v))).collect();
                let name = format!("{}.c{c}", self.data(t).name);
                if args.is_empty() {
                    name
                } else {
                    format!("{name}({})", args.join(", "))
                }
            }
            _ => shown(v),
        }
    }

    /// Every number and string in `v` that field accesses get to from `path`, with what it gives as a number.
    fn paths(&self, t: &Ty, v: &Value, path: &str, out: &mut Vec<(String, i64)>) {
        match v {
            Value::Int(n) => out.push((path.into(), *n)),
            Value::Bool(b) => out.push((format!("(if {path} {{ 1 }} else {{ 0 }})"), i64::from(*b))),
            Value::Str(n) => out.push((format!("Str.len({path})"), n.to_string().len() as i64)),
            Value::Vec(vs) => {
                let Ty::Vec(t) = t else { return };
                out.push((format!("vec.len({}, {path})", self.show_type(t, self.root())), vs.len() as i64));
            }
            Value::Ctor(c, vs) if self.data(t).ctors.len() == 1 => {
                for (j, (t, v)) in self.fields(t, *c).iter().zip(vs).enumerate() {
                    self.paths(t, v, &format!("{path}.f{j}"), out);
                }
            }
            Value::Ctor(..) => {}
        }
    }
}

/// How the values of the root are made again, with every number of its own one higher: the calls of the
/// function itself stand under a constructor, as they are or with a name before it, also under the
/// constructors of the first field of another type that has values of the root.
struct Again {
    text: String,
    /// The calls of itself.
    calls: usize,
}

impl Types {
    /// The number of the field that is taken apart, too, in this constructor of the root.
    fn opened(&self, fields: &[Ty]) -> Option<usize> {
        let of_root = |t: &Ty, c: usize| self.fields(t, c).iter().any(|f| matches!(f, Ty::Itself));
        fields.iter().position(|t| matches!(t, Ty::Data(..)) && (0..self.data(t).ctors.len()).any(|c| of_root(t, c)))
    }

    fn again(&self, r: &mut Rng, name: &str) -> Again {
        let (root, mut calls, mut arms, mut inside) = (self.root(), 0, String::new(), false);
        let pattern = |c: usize, n: usize, v: &str| {
            let vars: Vec<String> = (0..n).map(|j| format!("{v}{j}")).collect();
            if n == 0 {
                format!("c{c}")
            } else {
                format!("c{c}({})", vars.join(", "))
            }
        };
        for c in 0..root.ctors.len() {
            let fields = self.fields(&Ty::Itself, c);
            let opened = self.opened(&fields);
            // The fields made again, the calls that get a name in `lets`.
            let mut made = |fields: &[Ty], v: &str, lets: &mut String| -> Vec<String> {
                fields
                    .iter()
                    .enumerate()
                    .map(|(j, t)| match t {
                        Ty::Int => format!("{v}{j} + 1"),
                        Ty::Itself => {
                            calls += 1;
                            if r.percent(50) {
                                return format!("{name}({v}{j})");
                            }
                            *lets += &format!("let {v}r{j} = {name}({v}{j}); ");
                            format!("{v}r{j}")
                        }
                        _ => format!("{v}{j}"),
                    })
                    .collect()
            };
            let mut lets = String::new();
            let args = made(&fields, "f", &mut lets);
            let whole = |args: &[String]| {
                if args.is_empty() {
                    format!("{}.c{c}", root.name)
                } else {
                    format!("{}.c{c}({})", root.name, args.join(", "))
                }
            };
            let body = match opened {
                None => whole(&args),
                Some(at) => {
                    inside = true;
                    let Ty::Data(i, types) = &fields[at] else { unreachable!() };
                    let types: Vec<String> = types.iter().map(|t| self.show_type(t, root)).collect();
                    let inner = (0..self.0[*i].ctors.len()).map(|k| {
                        let of = self.fields(&fields[at], k);
                        let mut lets = String::new();
                        let own: Vec<String> = types.iter().cloned().chain(made(&of, "g", &mut lets)).collect();
                        let mut args = args.clone();
                        args[at] = if own.is_empty() {
                            format!("{}.c{k}", self.0[*i].name)
                        } else {
                            format!("{}.c{k}({})", self.0[*i].name, own.join(", "))
                        };
                        format!("{} => {{ {lets}{} }}", pattern(k, of.len(), "g"), whole(&args))
                    });
                    format!("match f{at} {{ {} }}", inner.collect::<Vec<_>>().join(", "))
                }
            };
            arms += &format!("    {} => {{ {lets}{body} }},\n", pattern(c, fields.len(), "f"));
        }
        // What is inside of another type is not seen to be smaller.
        let word = if inside || r.percent(40) { "proc" } else { "fn" };
        Again { text: format!("{word} {name}(d: {0}) -> {0} {{\n  match d {{\n{arms}  }}\n}}\n", root.name), calls }
    }

    /// What that function makes of `v`.
    fn made_again(&self, v: &Value) -> Value {
        let Value::Ctor(c, vs) = v else { unreachable!() };
        let fields = self.fields(&Ty::Itself, *c);
        let opened = self.opened(&fields);
        let own = |t: &Ty, v: &Value| match (t, v) {
            (Ty::Int, Value::Int(n)) => Value::Int(n + 1),
            (Ty::Itself, v) => self.made_again(v),
            (_, v) => v.clone(),
        };
        let all = |ts: &[Ty], vs: &[Value]| ts.iter().zip(vs).map(|(t, v)| own(t, v)).collect::<Vec<_>>();
        let mut made = all(&fields, vs);
        if let Some((at, Value::Ctor(k, inner))) = opened.map(|at| (at, &vs[at])) {
            made[at] = Value::Ctor(*k, all(&self.fields(&fields[at], *k), inner));
        }
        Value::Ctor(*c, made)
    }
}

/// The text of a value as `derive (show)` writes it.
fn shown(v: &Value) -> String {
    let all = |vs: &[Value]| vs.iter().map(shown).collect::<Vec<_>>().join(", ");
    match v {
        Value::Int(n) => n.to_string(),
        Value::Bool(b) => b.to_string(),
        Value::Str(n) => format!("\"{n}\""),
        Value::Ctor(c, vs) if vs.is_empty() => format!("c{c}"),
        Value::Ctor(c, vs) => format!("c{c}({})", all(vs)),
        Value::Vec(vs) => format!("[{}]", all(vs)),
    }
}

/// What is done with each root type `D` and value `VALUE`; `READ` adds up what field accesses of `a` get to.
const USES: &str = "
rec {
  proc pingK(n: i64, d: D) -> D { if n == 0 { d } else { pongK(d, n - 1) } }
  proc pongK(d: D, n: i64) -> D { let c = D.clone(d); D.free(d); pingK(n, c) }
}
proc askK(ref f: fun.Proc(i64, Str), n: i64) -> Str { fun.call(i64, Str, f, n) }
proc runK() -> Unit {
  let a = VALUE;
  std.print_line(D.show(a));
  let read = READ;
  let b = D.clone(a);
  let again = READ;
  let same = D.eq(a, b);
  std.print_line(if same { \"same\" } else { \"other\" });
  let last = READ;
  std.print_line(D.show(a));
  D.free(a);
  let c = pingK(3, D.clone(b));
  io.print_i64(read); io.print_i64(again); io.print_i64(last);
  let made = againK(D.clone(b));
  std.print_line(D.show(made));
  D.free(made);
  let f = fun.new(D, i64, Str, b, proc(ref e: D, n: i64) => if n == 0 { D.show(e) } else { let c = D.clone(e); let s = D.show(c); D.free(c); s }, proc(e: D) => D.free(e));
  par let p = askK(f, 0), q = askK(f, 1);
  std.print_line(p); std.print_line(q);
  let once = fun.once(D, D, Bool, D.clone(c), proc(e: D, x: D) => { let r = D.eq(e, x); D.free(e); D.free(x); r }, proc(e: D) => D.free(e));
  let left = fun.once(D, D, Bool, D.clone(c), proc(e: D, x: D) => { D.free(x); D.free(e); true }, proc(e: D) => D.free(e));
  let ran = fun.run(D, Bool, once, c);
  std.print_line(if ran { \"ran\" } else { \"other\" });
  fun.drop_once(D, Bool, left);
  fun.drop(i64, Str, f)
}
";

const NUMBERS: &str = "
type Under(n: i64) = i64 where self in 0..n
type Around(n: i64) = i64 where -n <= self && self <= n
";
const FILES: [&str; 10] = [
    "std/option.vow",
    "std/vec.vow",
    "std/fun.vow",
    "std/table/key.vow",
    "std/u8.vow",
    "std/i8.vow",
    "std/u16.vow",
    "std/i16.vow",
    "std/u32.vow",
    "std/i32.vow",
];

/// Runs one program for `seed`: how many of its types have themselves in a type that may be copied, how
/// many values were read by field accesses, and how many calls stand under a constructor.
fn program(seed: u64) -> [usize; 3] {
    let mut r = Rng::new(seed);
    let mut forms = Rng::new(seed ^ 0xA5A5);
    let (mut src, mut main, mut want) = (String::new(), String::new(), String::new());
    let (mut copyable, mut reads, mut calls, mut case) = (0, 0, 0, 0);
    while case < 8 {
        let types = Types::random(&mut r, case);
        let root = types.root();
        let nested = |t: &Ty| has_itself(t) && !matches!(t, Ty::Itself);
        if !root.ctors.iter().flatten().any(nested) {
            continue;
        }
        let Some(v) = types.value(&mut r, &Ty::Itself, 5, &mut 60) else { continue };
        let mut paths = Vec::new();
        types.paths(&Ty::Itself, &v, "a", &mut paths);
        copyable += usize::from(root.ctors.iter().flatten().any(|t| copyable_around_itself(t, &types.0)));
        reads += paths.len();
        let sum: i64 = paths.iter().map(|p| p.1).sum();
        let read = paths.iter().fold("0".to_string(), |s, p| format!("{s} + {}", p.0));
        src += &types.declarations();
        let again = types.again(&mut forms, &format!("again{case}"));
        calls += again.calls;
        src += &again.text;
        let uses = USES.replace("VALUE", &types.expr(&Ty::Itself, &v)).replace("READ", &read);
        // `D` is a word of its own there, `K` ends the names.
        let uses = uses.replace("D.", &format!("{}.", root.name)).replace("K(", &format!("{case}("));
        src += &["(D", " D", "<D"].iter().fold(uses, |s, w| s.replace(w, &format!("{}{}", &w[..1], root.name)));
        let _ = writeln!(main, "  run{case}();");
        let s = shown(&v);
        let made = shown(&types.made_again(&v));
        let _ = writeln!(want, "{s}\nsame\n{s}\n{sum}\n{sum}\n{sum}\n{made}\n{s}\n{s}\nran");
        case += 1;
    }
    let names = eq_and_show(&[
        ("u8", &[]),
        ("i8", &[]),
        ("u16", &[]),
        ("i16", &[]),
        ("u32", &[]),
        ("i32", &[]),
        ("Under", &["n"]),
        ("Around", &["n"]),
    ]);
    let src = format!("{NUMBERS}{names}{src}proc main() -> i64 {{\n{main}  0\n}}\n");
    let ran = std::panic::catch_unwind(|| run_all_files(&FILES.into_iter().chain([&*src]).collect::<Vec<_>>()));
    match ran {
        Ok((out, code)) => assert_eq!((&*out, code), (&*want, 0), "seed {seed}:\n{src}"),
        Err(_) => panic!("seed {seed}:\n{src}"),
    }
    [copyable, reads, calls]
}

/// Seeds in four threads: `cargo test` gives this file one.
fn seeds(from: u64, to: u64) {
    let next = std::sync::atomic::AtomicU64::new(from);
    let work = || {
        let mut found = [0; 3];
        loop {
            let seed = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            if seed >= to {
                return found;
            }
            found = sum(found, program(seed));
        }
    };
    let [copyable, reads, calls] = std::thread::scope(|scope| {
        let all: Vec<_> =
            (0..4).map(|_| std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, work).expect("a thread")).collect();
        all.into_iter().map(|t| t.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).fold([0; 3], sum)
    });
    println!("{} programs, {copyable} types inside of a copyable one, {reads} fields read, {calls} calls under a constructor", to - from);
    // The cases that this is about are among them.
    assert!([copyable, reads, calls].iter().all(|n| *n as u64 >= to - from), "{copyable} {reads} {calls}");
}

fn sum(a: [usize; 3], b: [usize; 3]) -> [usize; 3] {
    std::array::from_fn(|i| a[i] + b[i])
}

#[test]
fn random_nested_types() {
    let given = std::env::var("VOW_NESTED").ok();
    let range = given.as_deref().and_then(|v| v.split_once("..")).and_then(|(a, b)| Some((a.parse().ok()?, b.parse().ok()?)));
    assert_eq!(given.is_some(), range.is_some(), "VOW_NESTED is FROM..TO");
    let (from, to) = range.unwrap_or((0, 12));
    seeds(from, to);
}
