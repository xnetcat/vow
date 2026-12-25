//! `vow check --stack`: how much stack the threads of a program need, and which recursion has no bound.
//!
//! The numbers are those that the program is built with (`vow_backend::stack`): what each function takes comes from the
//! code that was made for it, how often it is active from the calls of the lowered program (`vow_lower::Nesting`).

use std::collections::BTreeSet;

use vow_backend::stack::Frame;
use vow_backend::StackUse;
use vow_core::{Decl, Diag, Ends, FnKind, Span};
use vow_ir::{FuncId, Program};
use vow_lower::Nesting;

use crate::codes::{E_STACK_TOO_LARGE, E_STACK_UNBOUNDED};
use crate::json::Json;
use crate::{render, Checked, Target};

/// Where a function of the compiled program comes from.
pub struct Place {
    /// Its name in the program, with the types of an instance.
    pub name: String,
    pub span: Span,
}

/// One function on the deepest way.
pub struct Step {
    pub place: Place,
    /// The bytes that one call takes.
    pub bytes: u64,
    /// How many calls may be active at once; 0: nobody knows.
    pub times: u64,
}

/// Functions that call each other, as deep as they like.
pub struct Circle {
    /// The declarations and lambdas in it.
    pub places: Vec<Place>,
    pub why: Why,
}

/// Why a recursion has no bound.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    /// It is as deep as the data that it takes apart.
    Data,
    /// Nothing says how large its measure can be.
    Measure,
    /// Procs that call each other, and nothing says that they end.
    Proc,
    /// What the compiler adds: groups of tasks end as deep as they are nested.
    Runtime,
    /// Its frames together are more than a number holds, or a function gets one that calls it.
    Other,
}

impl Why {
    pub fn word(self) -> &'static str {
        match self {
            Why::Data => "data",
            Why::Measure => "measure",
            Why::Proc => "proc",
            Why::Runtime => "runtime",
            Why::Other => "other",
        }
    }

    fn text(self) -> &'static str {
        match self {
            Why::Data => "as deep as the data it takes apart",
            Why::Measure => "no `where` says how large its measure can be",
            Why::Proc => "a proc may call itself for ever",
            Why::Runtime => "as deep as groups of tasks are nested",
            Why::Other => "how deep it goes is not known",
        }
    }
}

/// What `vow check --stack` says.
pub struct Report {
    pub target: Target,
    /// The bytes that `main` needs, if there is a bound, and the way that needs them.
    pub main: (Option<u64>, Vec<Step>),
    /// The same for the thread that needs the most, if the program starts one.
    pub threads: Option<(Option<u64>, Vec<Step>)>,
    pub unbounded: Vec<Circle>,
}

impl Report {
    /// For a checked program with a `main`, built for `target`, a native one.
    pub fn of(checked: &Checked, target: Target) -> Result<Report, Vec<Diag>> {
        let (program, nesting) = vow_lower::lower_counted(checked.checker.env(), target.backend())?;
        let options = vow_backend::Options::default();
        let (_, used) = crate::emit_native(checked, &program, &nesting, target, &options)?;
        Ok(Report::new(checked, target, &program, &nesting, &used))
    }

    fn new(checked: &Checked, target: Target, program: &Program, nesting: &Nesting, used: &StackUse) -> Report {
        let place = |f: Option<FuncId>| {
            let i = f.map(|f| f.0 as usize);
            let name = i.map_or_else(|| "the calls of a `par let`".to_string(), |i| program.funcs[i].name.clone());
            let span = i.and_then(|i| nesting.origins[i].as_ref()).map_or(Span::NONE, |o| o.span);
            Place { name, span }
        };
        let nested = |f: &Frame| f.func.map_or(1, |g| if f.circle.is_empty() { 1 } else { nesting.nested[g.0 as usize] });
        let way = |first: Option<FuncId>| {
            let mut out = Vec::new();
            let mut at = used.frames.iter().find(|f| f.func == first);
            // Each step leaves a circle for good.
            while let Some(f) = at.filter(|_| out.len() <= used.frames.len()) {
                out.push(Step { place: place(f.func), bytes: f.bytes, times: nested(f) });
                at = f.next.and_then(|g| used.frames.iter().find(|h| h.func == Some(g)));
            }
            out
        };
        let mut unbounded = Vec::new();
        let mut seen = BTreeSet::new();
        for f in used.frames.iter().filter(|f| !f.circle.is_empty()) {
            let unknown = f.circle.iter().any(|g| nesting.nested[g.0 as usize] == 0);
            if !unknown || !seen.insert(f.circle.iter().copied().min()) {
                continue;
            }
            let mut places: Vec<Place> = Vec::new();
            for g in &f.circle {
                let p = place(Some(*g));
                // The instances and loops of a declaration are one.
                if p.span == Span::NONE || places.iter().all(|q| q.span != p.span) {
                    places.push(p);
                }
            }
            places.sort_by_key(|p| (p.span.file, p.span.start));
            unbounded.push(Circle { why: why(checked, nesting, &f.circle), places });
        }
        unbounded.sort_by_key(|c| c.places.first().map(|p| (p.span.file, p.span.start)));
        let main = (used.main, way(Some(program.main)));
        Report { target, main, threads: used.threads.map(|t| (t, way(None))), unbounded }
    }

    /// `E2700` or `E2701` if a thread may need more than `most` bytes.
    pub fn check(&self, most: u64) -> Vec<Diag> {
        let mut out = Vec::new();
        let threads = self.threads.iter().map(|t| ("another thread", t));
        for (who, (need, way)) in std::iter::once(("`main`", &self.main)).chain(threads) {
            let first = way.iter().find(|s| s.place.span != Span::NONE).map_or(Span::NONE, |s| s.place.span);
            match need {
                Some(b) if *b <= most => {}
                Some(b) => {
                    let msg = format!("{who} may need {b} bytes of stack, and {most} are allowed");
                    out.push(Diag::new(E_STACK_TOO_LARGE, first, msg).note(format!("the deepest way: {}", way_text(way))));
                }
                None => {
                    let last = way.iter().find(|s| s.times == 0).map_or(first, |s| s.place.span);
                    let msg = format!("nothing bounds the stack that {who} needs");
                    out.push(Diag::new(E_STACK_UNBOUNDED, last, msg).note(format!("the way there: {}", way_text(way))));
                }
            }
        }
        out
    }

    pub fn text(&self, checked: &Checked) -> String {
        let mut out = String::new();
        let threads = self.threads.iter().map(|t| ("every other thread", t));
        for (who, (need, way)) in std::iter::once(("main", &self.main)).chain(threads) {
            let need = need.map_or_else(|| "no bound".to_string(), |b| format!("at most {b} bytes"));
            out.push_str(&format!("stack of {who} ({}): {need}\n  {}\n", self.target.name(), way_text(way)));
        }
        for c in &self.unbounded {
            let names: Vec<String> = c.places.iter().map(|p| place_text(checked, p)).collect();
            out.push_str(&format!("no bound: {}: {}\n", names.join(", "), c.why.text()));
        }
        out
    }

    pub fn json(&self, checked: &Checked) -> Json {
        let number = |n: u64| Json::Num(i64::try_from(n).unwrap_or(i64::MAX));
        let place = |p: &Place| {
            let mut out = vec![("name", Json::str(p.name.clone()))];
            if let Some((file, line, column)) = position(checked, p.span) {
                out.extend([("file", Json::str(file)), ("line", number(line as u64)), ("column", number(column as u64))]);
            }
            out
        };
        let step = |s: &Step| {
            let mut out = place(&s.place);
            let times = if s.times == 0 { Json::Null } else { number(s.times) };
            out.extend([("bytes", number(s.bytes)), ("times", times)]);
            Json::Obj(out)
        };
        let thread = |(need, way): &(Option<u64>, Vec<Step>)| {
            Json::Obj(vec![("bytes", need.map_or(Json::Null, number)), ("way", Json::Arr(way.iter().map(step).collect()))])
        };
        let circle = |c: &Circle| {
            let functions = Json::Arr(c.places.iter().map(|p| Json::Obj(place(p))).collect());
            Json::Obj(vec![("why", Json::str(c.why.word())), ("functions", functions)])
        };
        Json::Obj(vec![
            ("target", Json::str(self.target.name())),
            ("main", thread(&self.main)),
            ("threads", self.threads.as_ref().map_or(Json::Null, thread)),
            ("unbounded", Json::Arr(self.unbounded.iter().map(circle).collect())),
        ])
    }
}

/// Why the functions in `circle` have no bound: what the first of these is true of.
fn why(checked: &Checked, nesting: &Nesting, circle: &[FuncId]) -> Why {
    let env = checked.checker.env();
    let decls: BTreeSet<_> = circle.iter().filter_map(|f| nesting.origins[f.0 as usize].as_ref()).map(|o| &o.decl).collect();
    let fns: Vec<_> = decls
        .iter()
        .filter_map(|d| match env.decl(d) {
            Some(Decl::Fn(f)) => Some(f),
            _ => None,
        })
        .collect();
    if fns.is_empty() {
        Why::Runtime
    } else if fns.iter().any(|f| f.kind == FnKind::Proc && f.ends != Ends::Always) {
        Why::Proc
    } else if fns.iter().any(|f| f.decreases.is_none()) {
        Why::Data
    } else if fns.iter().any(|f| env.depth(&f.name).all.is_none()) {
        Why::Measure
    } else {
        Why::Other
    }
}

pub(crate) fn position(checked: &Checked, span: Span) -> Option<(String, usize, usize)> {
    let source = checked.sources.get(span.file as usize).filter(|_| span != Span::NONE)?;
    let at = render::position(&source.text, span.start as usize);
    Some((source.path.clone(), at.line, at.col))
}

pub(crate) fn place_text(checked: &Checked, p: &Place) -> String {
    match position(checked, p.span) {
        Some((file, line, col)) => format!("`{}` ({file}:{line}:{col})", p.name),
        None => format!("`{}`", p.name),
    }
}

/// `main 64 -> f 48 x 101 -> g 32 x ?`
fn way_text(way: &[Step]) -> String {
    let step = |s: &Step| match s.times {
        1 => format!("{} {}", s.place.name, s.bytes),
        0 => format!("{} {} x ?", s.place.name, s.bytes),
        n => format!("{} {} x {n}", s.place.name, s.bytes),
    };
    way.iter().map(step).collect::<Vec<_>>().join(" -> ")
}
