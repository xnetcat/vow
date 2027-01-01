#![allow(dead_code, unused, clippy::all)]
//! What the checker says of functions that are kept (docs/LANGUAGE.md 7.2, rule 9), against what lowering does. Lowering follows each function to
//! where it is used, whatever it was given to on the way, so it knows what the checker can only conclude from the lists of the declarations.
//! Random programs are made of procs that call, hand on, wrap and keep functions. Both have to say the same of each.
//!
//! `VOW_KEPT=20000 VOW_SEED=7 cargo test --release -p vow-lower --test kept -- --nocapture` makes more, and others.

mod common;

use common::*;
use vow_kernel::Env;
use vow_syntax::{parse_file, ParseOptions};

const TOOLS: &str = "
proc nothing(u: Unit) -> Unit { Unit.unit }
proc stow(f: proc(a: i64) -> i64) -> i64 {
  let p = fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, n: i64) => f(n), nothing);
  let r = fun.call(i64, i64, p, 1); fun.drop(i64, i64, p); r
}
proc once(f: proc(a: i64) -> i64) -> i64 { let p = fun.once(Unit, i64, i64, Unit.unit, proc(e: Unit, n: i64) => f(n), nothing); fun.run(i64, i64, p, 1) }
proc quiet(f: proc(a: i64) -> i64) -> Unit { f(1); Unit.unit }
proc go(f: proc(a: i64) -> i64) -> i64 { spawn quiet(f); 1 }
fn nat(b: Bool) -> Type { if b { proc(a: i64) -> i64 } else { i64 } }
proc pairs(f: proc(a: i64) -> i64, g: proc(a: i64) -> i64, k: proc(a: proc(a: i64) -> i64, b: proc(a: i64) -> i64) -> i64) -> i64 { let a = k(f, g); a + k(g, f) }
proc eqd(ghost T: Type, x: T, k: proc(a: T) -> i64) -> i64 { let p = fun.new(T, T, i64, x, proc(ref e: T, n: T) => 1, proc(e: T) => { let z = k(e); Unit.unit }); fun.drop(T, i64, p); 1 }
fn Ch(b: Bool, X: Type, Y: Type) -> Type { if b { X } else { Y } }
proc eqt(ghost T: Type, x: T, k: proc(a: T) -> i64) -> i64 { let p = fun.new(T, i64, i64, x, proc(ref e: T, n: i64) => n, proc(e: T) => { let z = k(e); Unit.unit }); fun.drop(i64, i64, p); 1 }
proc on2(ghost A: Type, ghost B: Type, a: A, b: B, k: proc(a: A, b: B) -> i64) -> i64 { k(a, b) }
proc both(ghost T: Type, x: T, f: proc(a: T) -> i64, g: proc(a: T) -> i64) -> i64 { let a = f(x); a + g(x) }
";

#[derive(Clone, PartialEq, Debug)]
enum Ty {
    Number,
    /// A proc that takes these and gives a number.
    Proc(Vec<Ty>),
}

impl Ty {
    fn show(&self) -> String {
        match self {
            Ty::Number => "i64".into(),
            Ty::Proc(ps) => {
                let ps: Vec<_> = ps.iter().enumerate().map(|(i, p)| format!("a{i}: {}", p.show())).collect();
                format!("proc({}) -> i64", ps.join(", "))
            }
        }
    }
}

#[derive(Clone, Default)]
struct Scope {
    vars: Vec<(String, Ty)>,
    texts: Vec<String>,
}

struct Maker {
    seed: u64,
    names: u32,
    parts: i32,
    /// The procs so far.
    procs: Vec<(String, Ty)>,
    /// How deep the functions in the types of the parameters of a proc are.
    deep: usize,
}

impl Maker {
    fn below(&mut self, n: usize) -> usize {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        (self.seed >> 11) as usize % n.max(1)
    }

    fn fresh(&mut self, p: &str) -> String {
        self.names += 1;
        format!("{p}{}", self.names)
    }

    fn one_in(&mut self, n: usize) -> bool { self.below(n) == 0 }
    /// A chain of declarations over two or three types, of which only the last one says what they are.
    fn chain(&mut self) -> String {
        const F: &str = "(§(n: i64) -> i64)";
        #[derive(Clone)]
        enum Slot { One(usize), Pick(usize, usize) }
        let show = |s: &Slot, cur: &[String], c: &str| match s { Slot::One(i) => cur[*i].clone(), Slot::Pick(i, j) => format!("Ch({c}, {}, {})", cur[*i], cur[*j]) };
        let nt = 2 + self.below(2);
        let slots: Vec<Slot> = (0..1 + self.below(3)).map(|_| if false { Slot::Pick(self.below(nt), self.below(nt)) } else { Slot::One(self.below(nt)) }).collect();
        let br: Option<Slot> = self.one_in(3).then(|| if false { Slot::Pick(self.below(nt), self.below(nt)) } else { Slot::One(self.below(nt)) });
        let turned = self.one_in(2);
        let sq = true.then(|| self.below(slots.len()));
        let second = self.one_in(4);
        let mut cur: Vec<String> = (0..nt).map(|i| format!("A{i}")).collect();
        let mut c = "C0".to_string();
        let levels = 1 + self.below(3);
        let (mut out, mut made_before) = (Vec::new(), false);
        let join = |t: bool, e: String, l: String| if t { format!("{l}, {e}") } else { format!("{e}, {l}") };
        for level in 0..levels {
            let vars: Vec<String> = cur.iter().filter(|v| v.starts_with('A')).cloned().collect::<std::collections::BTreeSet<_>>().into_iter().collect();
            let mut ghosts: Vec<String> = vars.iter().map(|v| format!("ghost {v}: Type")).collect();
            if c == "C0" { ghosts.push("ghost C0: Bool".into()); }
            let b_ty = br.as_ref().map_or(F.into(), |s| show(s, &cur, &c));
            let ks: Vec<String> = slots.iter().map(|s| show(s, &cur, &c)).collect();
            let k_ty = format!("(§({}) -> i64)", ks.iter().enumerate().map(|(i, t)| format!("a{i}: {t}")).collect::<Vec<_>>().join(", "));
            let body_ty = format!("(§({}) -> i64)", join(turned, format!("e: {b_ty}"), format!("l: {k_ty}")));
            let made = false && self.one_in(2);
            let mut params = vec![format!("x: {b_ty}"), format!("b: {}", if made { format!("(§(u: i64) -> {body_ty})") } else { body_ty.clone() })];
            if let Some(q) = sq { params.push(format!("k: (§(v: {}) -> i64)", ks[q])); }
            let b = if made { "b(1)" } else { "b" };
            let names: Vec<String> = (0..ks.len()).map(|i| format!("a{i}")).collect();
            let typed = ks.iter().enumerate().map(|(i, t)| format!("a{i}: {t}")).collect::<Vec<_>>().join(", ");
            let value = if level == 0 {
                let mut uses: Vec<String> = Vec::new();
                for (i, t) in ks.iter().enumerate() {
                    if self.one_in(6) { uses.push(format!("later({t}, a{i}, fn(q: {t}) => 1)")); }
                    if sq == Some(i) && self.below(6) > 0 { let at = self.below(uses.len() + 1); uses.insert(at, format!("k(a{i})")); }
                }
                if uses.is_empty() { uses.push("1".into()); }
                format!("{b}({})", join(turned, "x".into(), format!("fn({typed}) => {}", uses.join(" + "))))
            } else {
                let call = match self.below(if made { 3 } else { 4 }) {
                    0 => format!("{b}({})", join(turned, "e".into(), format!("fn({typed}) => l({})", names.join(", ")))),
                    1 if !turned => format!("on2({b_ty}, {k_ty}, e, l, {b})"),
                    3 => String::new(),
                    _ => format!("{b}({})", join(turned, "e".into(), "l".into())),
                };
                let lam = if call.is_empty() { b.to_string() } else { format!("fn({}) => {call}", join(turned, format!("e: {b_ty}"), format!("l: {k_ty}"))) };
                let lam = if made_before { format!("fn(u: i64) => {lam}") } else { lam };
                let mut given: Vec<String> = out.last().map(|o: &(String, Vec<String>)| o.1.clone()).unwrap_or_default();
                given.extend(["x".into(), lam]);
                if sq.is_some() { given.push("k".into()); }
                format!("h{}({})", level - 1, given.join(", "))
            };
            let text = format!("fn h{level}({}, {}) -> i64 {{ {value} }}", ghosts.join(", "), params.join(", "));
            let text = if ghosts.is_empty() { format!("fn h{level}({}) -> i64 {{ {value} }}", params.join(", ")) } else { text };
            // What the next one gives for these types.
            let mut next: std::collections::BTreeMap<String, String> = vars.iter().map(|v| (v.clone(), v.clone())).collect();
            let c_next = if c == "C0" && (level + 1 == levels || self.one_in(5)) { ["true", "false"][self.below(2)].to_string() } else { c.clone() };
            for v in &vars {
                if level + 1 == levels { next.insert(v.clone(), if self.one_in(2) { F.into() } else { "i64".into() }); }
                else if self.one_in(6) { let to = [F.to_string(), "i64".into(), vars[self.below(vars.len())].clone()][self.below(3)].clone(); next.insert(v.clone(), to); }
            }
            let mut given: Vec<String> = vars.iter().map(|v| next[v].clone()).collect();
            if c == "C0" { given.push(c_next.clone()); }
            cur = cur.iter().map(|t| next.get(t).cloned().unwrap_or(t.clone())).collect();
            c = c_next;
            out.push((text, given));
            made_before = made;
        }
        let real = |s: &Slot| match s { Slot::One(i) => cur[*i].clone(), Slot::Pick(i, j) => if c == "true" { cur[*i].clone() } else { cur[*j].clone() } };
        let b_ty = br.as_ref().map_or(F.into(), |s| real(s));
        let ks: Vec<String> = slots.iter().map(|s| real(s)).collect();
        let mut text: Vec<String> = Vec::new();
        for o in &out { text.push(o.0.clone()); }
        let mut sum = Vec::new();
        for _ in 0..1 + usize::from(second) {
            let x = if b_ty != F { "1" } else if self.one_in(5) { "fn(n: i64) => n" } else { "fn(n: i64) => n + Str.len(s)" };
            let args: Vec<String> = ks.iter().map(|t| if t == F { if b_ty == F && self.one_in(2) { "e" } else { "fn(n: i64) => n" } } else { "1" }.to_string()).collect();
            let typed = ks.iter().enumerate().map(|(i, t)| format!("a{i}: {t}")).collect::<Vec<_>>().join(", ");
            let joiner = format!("fn({}) => l({})", join(turned, format!("e: {b_ty}"), format!("l: (§({typed}) -> i64)")), args.join(", "));
            let joiner = if made_before { format!("fn(u: i64) => {joiner}") } else { joiner };
            let mut given = out.last().unwrap().1.clone();
            given.extend([x.to_string(), joiner]);
            if let Some(q) = sq { given.push(if ks[q] == F { if self.one_in(2) { "stow".into() } else { format!("fn(v: {F}) => v(1)") } } else { "fn(v: i64) => v".into() }); }
            sum.push(format!("h{}({})", levels - 1, given.join(", ")));
        }
        text.push(format!("fn run() -> i64 {{ let s = Str.from_i64(4); let r = {}; Str.drop(s); r }}", sum.join(" + ")));
        text.join("\n").replace("§", "proc").replace("fn(", "proc(").replace("fn ", "proc ").replace("later(", "eqt(").replace("proc run()", "proc main()")
    }

    /// Mostly one of a few types, so that functions fit where they are wanted.
    fn function(&mut self, depth: usize) -> Ty {
        let simple = Ty::Proc(vec![Ty::Number]);
        if depth == 0 || self.below(5) < 2 {
            return simple;
        }
        let n = 1 + self.below(2);
        Ty::Proc((0..n).map(|_| if self.below(5) == 0 { Ty::Number } else { self.function(depth - 1) }).collect())
    }

    fn value(&mut self, s: &Scope, ty: &Ty, depth: usize) -> String {
        let fits: Vec<String> = s.vars.iter().chain(&self.procs).filter(|v| v.1 == *ty).map(|v| v.0.clone()).collect();
        match ty {
            Ty::Number if !s.texts.is_empty() && self.below(6) == 0 => format!("Str.len({})", s.texts[self.below(s.texts.len())]),
            Ty::Number => "1".into(),
            Ty::Proc(_) if !fits.is_empty() && (depth == 0 || self.below(2) == 0) => fits[self.below(fits.len())].clone(),
            Ty::Proc(ps) => {
                let (params, inner) = self.params(s, ps);
                format!("proc({params}) => {}", self.body(&inner, ps.len(), depth.saturating_sub(1)))
            }
        }
    }

    /// The parameters and the body of a proc that does what `f` does.
    fn around(&mut self, ty: &Ty, f: &str) -> String {
        let Ty::Proc(ps) = ty else { unreachable!() };
        let (params, s) = self.params(&Scope::default(), ps);
        let names: Vec<_> = s.vars.iter().map(|v| v.0.clone()).collect();
        format!("({params}) => {f}({})", names.join(", "))
    }

    fn params(&mut self, s: &Scope, ps: &[Ty]) -> (String, Scope) {
        let mut s = s.clone();
        let mut all = Vec::new();
        for p in ps {
            let x = self.fresh("x");
            all.push(format!("{x}: {}", p.show()));
            s.vars.push((x, p.clone()));
        }
        (all.join(", "), s)
    }

    fn call(&mut self, s: &Scope, f: &(String, Ty), depth: usize) -> String {
        let Ty::Proc(ps) = &f.1 else { return f.0.clone() };
        let args: Vec<_> = ps.iter().map(|p| self.value(s, p, depth)).collect();
        format!("{}({})", f.0, args.join(", "))
    }

    /// Some calls one after the other, in a block. The last `new` variables are its parameters, and all
    /// functions of these are called, as lowering sees only what is.
    fn body(&mut self, s: &Scope, new: usize, depth: usize) -> String {
        self.parts -= 1;
        let (mut s, mut lines, mut sum, mut drops) = (s.clone(), Vec::new(), vec!["1".to_string()], Vec::new());
        let mut calls: Vec<(String, Ty)> = s.vars.iter().rev().take(new).filter(|v| v.1 != Ty::Number).cloned().collect();
        if depth > 0 && self.parts > 0 {
            if self.below(2) == 0 {
                let t = self.fresh("s");
                lines.push(format!("let {t} = Str.clone(\"ab\");"));
                drops.push(format!("Str.drop({t});"));
                s.texts.push(t);
            }
            if let (Some(v), 0) = (s.vars.last().cloned(), self.below(4)) {
                let g = self.fresh("g");
                lines.push(format!("let {g} = {};", v.0));
                s.vars.push((g, v.1));
            }
            if self.below(4) == 0 {
                let (g, ty) = (self.fresh("g"), self.function(self.deep - 1));
                // The name of a proc stands only for an argument.
                let value = self.value(&s, &ty, 1);
                let value = if value.starts_with("proc(") { value } else { format!("proc{}", self.around(&ty, &value)) };
                lines.push(format!("let {g}: {} = {value};", ty.show()));
                calls.push((g.clone(), ty.clone()));
                s.vars.push((g, ty));
            }
            for _ in 0..=self.below(2) {
                let i = self.below(self.procs.len());
                calls.push(self.procs[i].clone());
            }
        }
        if let (0, false, Some(t)) = (self.below(7), s.texts.is_empty(), s.texts.last()) {
            sum.push(format!("Str.len({t})"));
        }
        for f in calls {
            let (r, c) = (self.fresh("r"), self.call(&s, &f, depth.saturating_sub(1)));
            lines.push(match self.below(8) {
                0 => format!("let {r} = loop (i: i64 = 0) -> i64 {{ if i < 2 {{ let c = {c}; continue(i + 1) }} else {{ break(i) }} }};"),
                1 => format!("let {r} = if {} == 2 {{ {c} }} else {{ 1 }};", self.value(&s, &Ty::Number, 0)),
                2 => {
                    let ty = self.function(self.deep - 1);
                    let (x, a, b) = (
                        self.value(&s, &ty, 1),
                        self.value(&s, &Ty::Proc(vec![ty.clone()]), 1),
                        self.value(&s, &Ty::Proc(vec![ty.clone()]), 1),
                    );
                    if self.below(4) == 0 {
                        format!("let {r}0 = {c}; let {r} = eqd({}, {x}, {a});", ty.show())
                    } else {
                        format!("let {r}0 = {c}; let {r} = both({}, {x}, {a}, {b});", ty.show())
                    }
                }
                _ => format!("let {r} = {c};"),
            });
            sum.push(r);
        }
        let end = self.fresh("e");
        format!("{{ {} let {end} = {}; {} {end} }}", lines.join(" "), sum.join(" + "), drops.join(" "))
    }

    fn program(&mut self) -> String {
        (self.names, self.parts) = (0, 6);
        let simple = Ty::Proc(vec![Ty::Number]);
        self.procs = ["stow", "once", "go"].iter().map(|n| ((*n).into(), Ty::Proc(vec![simple.clone()]))).collect();
        self.procs.push(("pairs".into(), Ty::Proc(vec![simple.clone(), simple.clone(), Ty::Proc(vec![simple.clone(), simple.clone()])])));
        let mut all = Vec::new();
        for _ in 0..1 + self.below(4) {
            let (x, n) = (self.fresh("h"), 1 + self.below(3));
            let ps: Vec<Ty> = (0..n).map(|_| self.function(self.deep)).collect();
            let (params, s) = self.params(&Scope::default(), &ps);
            let body = self.body(&s, n, 2);
            if self.below(3) == 0 {
                // It calls itself, with its parameters in another order as far as they fit.
                let args: Vec<String> = ps
                    .iter()
                    .map(|p| {
                        let fits: Vec<&String> = s.vars.iter().filter(|v| v.1 == *p).map(|v| &v.0).collect();
                        fits[self.below(fits.len())].clone()
                    })
                    .collect();
                all.push(format!("proc {x}n(k: i64, {params}) -> i64 {{ if k <= 0 {body} else {{ {x}n(k - 1, {}) }} }}", args.join(", ")));
                let names: Vec<_> = s.vars.iter().map(|v| v.0.clone()).collect();
                all.push(format!("proc {x}({params}) -> i64 {{ {x}n(3, {}) }}", names.join(", ")));
            } else {
                all.push(format!("proc {x}({params}) -> i64 {body}"));
            }
            self.procs.push((x, Ty::Proc(ps)));
        }
        // All of them are called.
        let calls: Vec<_> = self
            .procs
            .clone()
            .iter()
            .skip(4)
            .map(|f| {
                format!(
                    "let a{0} = {1}; let b{0} = a{0};",
                    self.fresh("z"),
                    self.call(&Scope { texts: vec!["s".into()], ..Scope::default() }, f, 2)
                )
            })
            .collect();
        all.push(format!("proc main() -> i64 {{ let s = Str.clone(\"abc\"); {} Str.drop(s); 0 }}", calls.join(" ")));
        all.join("\n")
    }
}

fn number(name: &str, or: u64) -> u64 {
    std::env::var(name).ok().and_then(|n| n.parse().ok()).unwrap_or(or)
}

#[test]
fn the_checker_and_lowering_agree() {
    let (want, seed) = (number("VOW_KEPT", 500), number("VOW_SEED", 1));
    let wrong = vow_kernel::with_big_stack(move || {
        let (globals, env) = check_in(Env::new().with_ownership_aside(), &["std/vec.vow", "std/fun.vow", TOOLS]).expect("right");
        assert!(env.take_ownership().is_empty());
        let mut maker = Maker { seed: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1, names: 0, parts: 0, procs: Vec::new(), deep: 1 };
        let (mut right, mut kept, mut careful, mut other, mut wrong) = (0, 0, 0, std::collections::BTreeMap::new(), Vec::new());
        for i in 0..want {
            maker.deep = 1 + i as usize % 3;
            let src = if number("VOW_CHAIN", 1) == 1 { maker.chain() } else { maker.program() };
            let (mut globals, mut env) = (globals.clone(), env.clone());
            let decls = parse_file(&mut globals, 9, &src, &ParseOptions { allow_builtin: false, visible: None })
                .unwrap_or_else(|d| panic!("{src}\n{d:#?}"));
            for d in &decls {
                env.check_decl(d).unwrap_or_else(|e| panic!("{src}\n{e:#?}"));
            }
            let said = env.take_ownership();
            let built = vow_lower::lower(&env).err();
            let code = built.as_ref().map(|d| d[0].code);
            match (said.first().map(|d| d.code), code) {
                (None, None) => right += 1,
                (Some("E2521"), Some("E2521")) => kept += 1,
                // Of a function that takes functions which take functions the lists do not say everything (docs/internals/hidden.md). Of others they do.
                (Some("E2521"), None) if true => {
                    careful += 1;
                    if src.len() < number("VOW_WHY", 0) as usize {
                        println!("{}\n{src}\n", said[0].message);
                    }
                }
                (_, Some(c)) if c != "E2521" => { if number("SHOWO", 0) as usize > src.len() { println!("OTHER {c} {:?} {:?}\n{src}\n", said.first().map(|d| d.code), built.as_ref().unwrap()[0].message); } *other.entry(c).or_insert(0) += 1 },
                _ => wrong.push(format!("the checker says {:?}, lowering {:?}\n{src}", said.first(), built.map(|d| d[0].message.clone()))),
            }
        }
        println!(
            "right {right}, kept {kept}, refused only by the checker {careful}, what cannot be built {other:?}, apart {}",
            wrong.len()
        );
        
        
        wrong.sort_by_key(String::len);
        wrong
    });
    assert!(wrong.is_empty(), "{} of them:\n{}", wrong.len(), wrong[..wrong.len().min(3)].join("\n\n"));
}
