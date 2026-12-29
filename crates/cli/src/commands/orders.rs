//! `vow test --schedules N`: a test with threads runs in the interpreter, in many orders of the threads
//! (`vow_backend::schedule`). An order that fails is told as steps that a person can follow, with the lines of the
//! program, who waits for what, and the numbers with which exactly that happens again.

use std::collections::{BTreeMap, HashMap};
use std::time::Duration;

use vow_backend::schedule::{self, End, Limits, Op, Places, Ran, Step, What};
use vow_core::{Diag, Name, Span};

use super::test::{FAIL, PASS};
use crate::effects::{Effects, Kind, Kinds};
use crate::host::OneProcessor;
use crate::{codes, render, Checked, FIRST_USER_FILE};

/// Calls in one run, and operations that other threads can notice: more is a run that does not end.
const MOST_CALLS: u64 = 200_000_000;
const MOST_STEPS: u64 = 100_000;
/// Of a longer story only the beginning and the end are told.
const FIRST_LINES: usize = 12;
const LAST_LINES: usize = 48;
/// A wider drawing is left out of the text.
const WIDEST: usize = 118;

/// The first word of the name of one in a story.
const CELL: &str = "cell";

/// What a run with made up time and one thread at a time can answer for.
const INSIDE: [Kind; 5] = [Kind::Clock, Kind::Random, Kind::Threads, Kind::Output, Kind::Wait];
/// Procs that only wait, but for something outside.
const OUTSIDE: [&str; 2] = ["task.ready", "task.on_signals"];

/// A test whose threads can be put in order.
pub struct Program {
    program: vow_ir::Program,
    places: Vec<Place>,
}

/// A place that the program names while it runs.
struct Place {
    /// What is called there.
    name: String,
    /// `file.vow:12`
    at: String,
    /// In `std/shared.vow`, whose cells are channels.
    cell: bool,
}

pub struct Settings {
    pub orders: u64,
    pub seed: u64,
    pub time: Duration,
    pub shrink: Duration,
    /// Bytes.
    pub memory: u64,
    /// Only this order.
    pub order: Option<Vec<u32>>,
}

pub struct Report {
    pub orders: u64,
    /// There are no others.
    pub all: bool,
    /// The time was over before the orders were.
    pub stopped: bool,
    pub elapsed: Duration,
    pub failed: Option<Failed>,
}

/// One line of the story.
pub struct Told {
    /// `None`: all wait, and the time goes on.
    pub thread: Option<usize>,
    /// The whole line, without the number in front.
    pub text: String,
    /// What the thread does, without its name and the place.
    pub does: String,
    pub waits: bool,
    /// The thread that begins with this step.
    pub starts: Option<usize>,
    ends: bool,
}

pub struct Failed {
    pub steps: Vec<Told>,
    /// The threads in the story.
    pub threads: Vec<usize>,
    /// The story as a drawing: one column for each of them, one line for each step.
    pub drawing: Vec<String>,
    /// How many steps the story leaves out, after the first [`FIRST_LINES`].
    pub left_out: usize,
    /// What a name in the story stands for, and then who waits for what.
    pub names: Vec<String>,
    pub waiting: Vec<String>,
    pub order: Vec<u32>,
    pub changes: u32,
    /// `None` when only this order ran.
    pub search: Option<Search>,
}

pub struct Search {
    pub first_changes: u32,
    pub tries: u64,
    pub fewest: bool,
}

/// The program for the test `name`; `None` when it has neither threads that could notice each other nor something to wait for: one thread
/// alone may wait for ever, too. Errors: it has threads and needs something of the outside world, which would not be the same in every order.
pub fn prepare(checked: &Checked, effects: &Effects, name: &str) -> Result<Option<Program>, Vec<Diag>> {
    let test: Name = name.into();
    let reached = effects.reach(std::slice::from_ref(&test), &|_, _| false);
    let threads = reached.kinds().has(Kind::Threads);
    if !threads && checked.checker.env().decl("chan.new").is_none() {
        return Ok(None);
    }
    let words = |way: Vec<crate::effects::Step>| way.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join(" -> ");
    let inside = Kinds::of(&INSIDE);
    let mut outside: Vec<(String, Vec<_>)> =
        reached.ways().into_iter().filter(|(k, _)| !inside.has(*k)).map(|(k, way)| (k.word().to_string(), way)).collect();
    if outside.is_empty() {
        let wants = reached.procs.iter().find(|p| OUTSIDE.contains(&&***p));
        outside.extend(wants.map(|p| ("signals or files".to_string(), reached.way(p))));
    }
    if !outside.is_empty() {
        if !threads {
            return Ok(None);
        }
        let own = |s: &&crate::effects::Step| s.span.file == FIRST_USER_FILE;
        let refuse = |(what, way): (String, Vec<crate::effects::Step>)| {
            let at = way.iter().rev().find(own).map_or(Span::NONE, |s| s.span);
            let proc = way.last().map_or("", |s| s.name.as_str()).to_string();
            Diag::new(
                codes::E_ORDERS_OUTSIDE,
                at,
                format!("`{name}` cannot run in many orders: it reaches the outside world ({what}) through `{proc}`"),
            )
            .note(words(way))
            .note("give the test a fake: a `service` with an `impl` for tests, as those of std/fake.vow")
        };
        return Err(outside.into_iter().map(refuse).collect());
    }
    let library: Vec<u32> = (0..checked.sources.len() as u32).filter(|f| effects.is_library(*f)).collect();
    let (program, sites) = vow_lower::lower_schedules(checked.given(), name, i64::from(PASS), i64::from(FAIL), &library)?;
    if !schedule::has_orders(&program) {
        return Ok(None);
    }
    let mut lines = HashMap::new();
    let place = |s: vow_lower::Site| {
        let source = checked.sources.get(s.span.file as usize);
        let line = *lines
            .entry((s.span.file, s.span.start))
            .or_insert_with(|| source.map_or(0, |f| render::position(&f.text, s.span.start as usize).line));
        let file = source.map_or("", |f| f.path.as_str());
        // The line above has the way to the file of the test.
        let short = if s.span.file == FIRST_USER_FILE { file.rsplit('/').next().unwrap_or(file) } else { file };
        Place { name: s.name, at: format!("{short}:{line}"), cell: !s.user && file.ends_with("shared.vow") }
    };
    Ok(Some(Program { program, places: sites.into_iter().map(place).collect() }))
}

/// What came out, in the order of `test.rs`: why it failed, what it printed, and the rest.
pub fn run(p: &Program, s: &Settings) -> (Option<String>, String, Report) {
    let limits = Limits { memory: s.memory.min(i64::MAX as u64) as i64, fuel: MOST_CALLS, steps: MOST_STEPS, time: s.time };
    let passes = |r: &Ran| r.end == End::Returned(i64::from(PASS));
    let nothing = |e: vow_backend::BackendError| {
        (
            Some(format!("cannot run: {e}")),
            String::new(),
            Report { orders: 0, all: false, stopped: false, elapsed: Duration::ZERO, failed: None },
        )
    };
    if let Some(tape) = &s.order {
        let start = std::time::Instant::now();
        let ran = match schedule::replay(&p.program, tape, limits) {
            Ok(ran) => ran,
            Err(e) => return nothing(e),
        };
        let failed = (!passes(&ran)).then(|| p.failed(&ran, None));
        let report = Report { orders: 1, all: false, stopped: false, elapsed: start.elapsed(), failed };
        return (report.failed.is_some().then(|| why(&p.program, &ran.end, s.time)), text(&ran.output), report);
    }
    let settings = schedule::Settings { orders: s.orders, seed: s.seed, time: s.time, shrink: s.shrink, limits };
    let found = {
        let mut here = OneProcessor::here();
        schedule::explore(&p.program, &settings, &passes, &mut || here.again())
    };
    let found = match found {
        Ok(found) => found,
        Err(e) => return nothing(e),
    };
    let mut report = Report { orders: found.orders, all: found.all, stopped: found.stopped, elapsed: found.elapsed, failed: None };
    let Some(f) = found.failed else { return (None, String::new(), report) };
    let search = Search { first_changes: f.first_changes, tries: f.tries, fewest: f.fewest };
    report.failed = Some(p.failed(&f.ran, Some(search)));
    (Some(why(&p.program, &f.ran.end, s.time)), text(&f.ran.output), report)
}

fn text(output: &[u8]) -> String {
    super::test::capture(output)
}

fn why(program: &vow_ir::Program, end: &End, time: Duration) -> String {
    match end {
        End::Returned(n) if *n == i64::from(PASS) => "passed".into(),
        End::Returned(_) => "returned false".into(),
        End::Aborted(134) => "out of memory (status 134)".into(),
        End::Aborted(n) if n & 255 == 134 => format!("{} (status 134)", program.message(n >> 8)),
        End::Aborted(n) => format!("stopped with status {n} before the test returned"),
        End::Deadlock { waiting, .. } if waiting.len() == 1 => "a deadlock: the only thread that is left waits for ever".into(),
        End::Deadlock { waiting, .. } if waiting.len() == 1 => "a deadlock: the only thread that is left waits for ever".into(),
        End::Deadlock { waiting, .. } if waiting.len() == 2 => "a deadlock: both threads wait for ever".into(),
        End::Deadlock { waiting, .. } => format!("a deadlock: all {} threads wait for ever", waiting.len()),
        End::Endless => format!("no end after {MOST_STEPS} operations on channels, cells and tokens"),
        End::Late => format!("timed out after {} s in the interpreter", time.as_secs()),
        End::Error(e) => e.clone(),
    }
}

/// `3:1,7:2`: the choices that are not 0, each with how many come before it.
pub fn order_text(tape: &[u32]) -> String {
    let chosen: Vec<String> = tape.iter().enumerate().filter(|(_, n)| **n != 0).map(|(i, n)| format!("{i}:{n}")).collect();
    if chosen.is_empty() {
        "0".into()
    } else {
        chosen.join(",")
    }
}

/// The choices that [`order_text`] wrote.
pub fn order_of(text: &str) -> Option<Vec<u32>> {
    let mut tape = Vec::new();
    for part in text.split(',').filter(|_| text != "0") {
        let (at, n) = part.split_once(':')?;
        let (at, n): (usize, u32) = (at.parse().ok()?, n.parse().ok()?);
        if at < tape.len() || at as u64 > MOST_STEPS {
            return None;
        }
        tape.resize(at, 0);
        tape.push(n);
    }
    Some(tape)
}

pub fn thread(t: usize) -> String {
    if t == 0 {
        "main".into()
    } else {
        format!("thread {t}")
    }
}

/// Something that threads share, in the story.
struct Thing {
    /// `cell 1`
    name: String,
    /// Who took it from the cell, and in which step; for a channel, who used it last at each end.
    received: Option<(usize, usize)>,
    sent: Option<(usize, usize)>,
}

impl Program {
    fn name(&self, site: Option<u32>) -> &str {
        site.map_or("", |s| &self.places[s as usize].name)
    }

    /// ``  (`shared.use` at t.vow:4, in `add` at t.vow:16)``, or nothing where the user has no line.
    fn at(&self, places: &Places) -> String {
        let one = |p: &u32| format!("`{}` at {}", self.places[*p as usize].name, self.places[*p as usize].at);
        let all: Vec<String> = places.iter().flatten().map(one).collect();
        if all.is_empty() {
            String::new()
        } else {
            format!(" ({})", all.join(", in "))
        }
    }

    /// What the thread does with `thing`, without the place.
    fn does(&self, op: &Op, thing: &str) -> String {
        let cell = thing.starts_with(CELL);
        match self.name(op.site) {
            "chan.recv" if cell => format!("takes {thing}"),
            "chan.send" if cell => format!("gives {thing} back"),
            "chan.close" | "chan.stop" if cell => format!("lets go of {thing}"),
            "chan.recv" | "task.recv_once" => format!("receives from {thing}"),
            "chan.send" | "task.send_once" => format!("sends to {thing}"),
            "chan.close" => format!("closes a sender of {thing}"),
            "chan.stop" => format!("drops a receiver of {thing}"),
            "arc.release" => format!("gives back a handle to {thing}"),
            "task.ticket" => "draws the next number".into(),
            "task.flag" => "asks whether it is to stop".into(),
            "task.pause_once" => "waits for a stop".into(),
            "task.stop" => "stops a token".into(),
            "task.threads" => "waits for its tasks".into(),
            "time.wait_once" => "sleeps".into(),
            _ => "comes to a branch of its `par let`".into(),
        }
    }

    /// What it waits for, in `waits for ever: ..`.
    fn wants(&self, op: &Op, thing: Option<&Thing>, me: usize) -> String {
        let who = |t: usize| if t == me { "itself".into() } else { thread(t) };
        let step = |(t, s): (usize, usize)| format!("{} in step {s}", who(t));
        let name = thing.map_or("something", |t| t.name.as_str());
        let cell = name.starts_with(CELL);
        let last = |verb: &str, by: Option<(usize, usize)>| {
            by.map_or(format!("nobody has {verb}"), |b| format!("the last one was {verb} by {}", step(b)))
        };
        match (self.name(op.site), thing) {
            ("chan.recv", Some(t)) if cell => match t.received {
                Some(by) => format!("{name}, which was taken by {}", step(by)),
                None => name.to_string(),
            },
            ("chan.recv" | "task.recv_once", Some(t)) => format!("a value in {name}; {}, and it is not closed", last("sent", t.sent)),
            ("chan.send" | "task.send_once", Some(t)) => format!("room in {name}; {}", last("received", t.received)),
            ("task.pause_once", _) => "a token that nobody stops".into(),
            ("task.threads", _) => "the tasks of its group".into(),
            _ if op.object < 0 => "a branch of its `par let`, which another thread runs".into(),
            _ => name.to_string(),
        }
    }

    /// The story of a run that failed.
    fn failed(&self, ran: &Ran, search: Option<Search>) -> Failed {
        let mut things: HashMap<i64, Thing> = HashMap::new();
        let mut count: BTreeMap<&str, usize> = BTreeMap::new();
        let mut told: Vec<Told> = Vec::new();
        let mut steps = ran.steps.iter().peekable();
        let mut names: Vec<(String, String)> = Vec::new();
        // The cell that a thread took in the last step.
        let mut taken: Option<(usize, Op)> = None;
        while let Some(Step { thread: t, what }) = steps.next() {
            let number = told.len() + 1;
            let mut say = |does: String, at: String, starts: Option<usize>, ends: bool| {
                told.push(Told { thread: Some(*t), text: format!("{} {does}{at}", thread(*t)), does, waits: false, starts, ends });
            };
            match what {
                What::Makes(op) if matches!(self.name(op.site), "chan.new" | "arc.new") => {
                    let kind = if self.name(op.site) == "arc.new" {
                        "shared value"
                    } else if op.site.is_some_and(|s| self.places[s as usize].cell) {
                        CELL
                    } else {
                        "channel"
                    };
                    let n = count.entry(kind).or_default();
                    *n += 1;
                    let name = format!("{kind} {n}");
                    names.push((name.clone(), format!("{name} was made by {}{}", thread(*t), self.at(&op.places))));
                    things.insert(op.object, Thing { name, received: None, sent: None });
                }
                What::Makes(_) => {}
                What::Starts { thread: new, places } => say(format!("starts {}", thread(*new)), self.at(places), Some(*new), false),
                What::Takes { from } => say(format!("takes a branch of the `par let` of {}", thread(*from)), String::new(), None, false),
                What::Ends => say("ends".into(), String::new(), None, true),
                What::Time(ns) => {
                    let ms = *ns as f64 / 1e6;
                    let text = format!("all wait, and the time goes on to {ms} ms after the start");
                    told.push(Told { thread: None, text, does: format!("the time is {ms} ms"), waits: false, starts: None, ends: false });
                }
                What::Does(op) | What::GoesOn(op) | What::Waits(op) => {
                    let waits = matches!(what, What::Waits(_))
                        || steps.next_if(|s| s.thread == *t && matches!(s.what, What::Waits(o) if o == *op)).is_some();
                    let name = self.name(op.site);
                    let thing = things.get_mut(&op.object);
                    // What is in a new cell is put there as it is put back later.
                    let new = name == "chan.send" && thing.as_ref().is_some_and(|t| t.name.starts_with(CELL) && t.sent.is_none());
                    let its = thing.as_ref().map_or("a channel".to_string(), |t| t.name.clone());
                    let mut does = self.does(op, &its);
                    let mut text = format!("{does}{}", self.at(&op.places));
                    if waits {
                        if !matches!(name, "task.threads" | "task.pause_once" | "time.wait_once") {
                            text.push_str(", and has to wait");
                            does.push_str(": waits");
                        }
                    } else if let Some(thing) = thing {
                        match name {
                            "chan.recv" | "task.recv_once" => thing.received = Some((*t, number)),
                            "chan.send" | "task.send_once" => thing.sent = Some((*t, number)),
                            _ => {}
                        }
                    }
                    let took = std::mem::replace(&mut taken, (its.starts_with(CELL) && name == "chan.recv" && !waits).then_some((*t, *op)));
                    match took {
                        _ if new => {}
                        // It took the cell in the step before.
                        Some((by, o)) if by == *t && name == "chan.send" && !waits && (o.object, o.places) == (op.object, op.places) => {
                            told.pop();
                            does = format!("uses {its}");
                            text = format!("{} {does}{}", thread(*t), self.at(&op.places));
                            told.push(Told { thread: Some(*t), text, does, waits, starts: None, ends: false });
                        }
                        _ => {
                            if matches!(what, What::GoesOn(_)) {
                                (text, does) = (format!("goes on: {text}"), format!("goes on: {does}"));
                            }
                            let text = format!("{} {text}", thread(*t));
                            if told.last().is_none_or(|l| l.text != text) {
                                told.push(Told { thread: Some(*t), text, does, waits, starts: None, ends: false });
                            }
                        }
                    }
                    continue;
                }
            }
            taken = None;
        }
        let mut waiting = Vec::new();
        let mut stuck: Vec<(usize, String)> = Vec::new();
        if let End::Deadlock { waiting: w, free } = &ran.end {
            for w in w {
                let wants = self.wants(&w.op, things.get(&w.op.object), w.thread);
                waiting.push(format!("{} waits for {wants}{}", thread(w.thread), self.at(&w.op.places)));
                stuck.push((w.thread, format!("waits for {}", wants.split([',', ';']).next().unwrap_or(""))));
            }
            if *free > 0 {
                waiting.push(
                    "a branch of a `par let` has not begun: that needs a processor with nothing else to do, which there need not be".into(),
                );
            }
        }
        let mut left_out = 0;
        if told.len() > FIRST_LINES + LAST_LINES + 1 {
            left_out = told.len() - FIRST_LINES - LAST_LINES;
        }
        let (threads, drawing) = draw(&told, left_out, &stuck);
        if left_out > 0 {
            told.drain(FIRST_LINES..FIRST_LINES + left_out);
        }
        let all = told.iter().map(|t| &t.text).chain(&waiting).map(String::as_str).collect::<Vec<_>>().join("\n") + "\n";
        let mentioned = |n: &str| all.match_indices(n).any(|(i, _)| !all[i + n.len()..].starts_with(|c: char| c.is_ascii_digit()));
        let names = names.into_iter().filter(|(n, _)| mentioned(n)).map(|(_, text)| text).collect();
        Failed { steps: told, threads, drawing, left_out, names, waiting, order: ran.tape.clone(), changes: ran.changes, search }
    }
}

/// The threads in a story and the story as a drawing, without `left_out` steps after the first [`FIRST_LINES`]. In a column stands what its thread does; else `|`
/// where the thread could go on, `:` where it waits, and nothing before it begins and after its end. `stuck`: what the threads wait for in the end.
fn draw(steps: &[Told], left_out: usize, stuck: &[(usize, String)]) -> (Vec<usize>, Vec<String>) {
    let mut threads: Vec<usize> =
        steps.iter().flat_map(|s| s.thread.into_iter().chain(s.starts)).chain(stuck.iter().map(|s| s.0)).collect();
    threads.sort_unstable();
    threads.dedup();
    let mut rows: Vec<(String, Vec<String>)> = vec![(String::new(), threads.iter().map(|t| thread(*t)).collect())];
    // What stands for each thread where it does nothing.
    let mut idle: Vec<&str> = threads.iter().map(|t| if *t == 0 { "|" } else { "" }).collect();
    for (i, s) in steps.iter().enumerate() {
        let mut row: Vec<String> = idle.iter().map(|s| s.to_string()).collect();
        for (c, t) in threads.iter().enumerate() {
            if s.thread == Some(*t) {
                row[c] = s.does.clone();
                idle[c] = match (s.ends, s.waits) {
                    (true, _) => "",
                    (_, true) => ":",
                    _ => "|",
                };
            } else if s.starts == Some(*t) {
                row[c] = "begins".into();
                idle[c] = "|";
            } else if s.thread.is_none() && c == 0 {
                row[c] = s.does.clone();
            }
        }
        match i.checked_sub(FIRST_LINES) {
            Some(0) if left_out > 0 => rows.push(("  ..".into(), vec![String::new(); threads.len()])),
            Some(n) if n < left_out => {}
            _ => rows.push((format!("{:3}.", i + 1), row)),
        }
    }
    if !stuck.is_empty() {
        let last = |t: &usize| stuck.iter().find(|s| s.0 == *t).map_or(String::new(), |s| s.1.clone());
        rows.push((String::new(), threads.iter().map(last).collect()));
    }
    let widths: Vec<usize> = (0..threads.len()).map(|c| rows.iter().map(|r| r.1[c].chars().count()).max().unwrap_or(0)).collect();
    let digits = rows.iter().map(|r| r.0.len()).max().unwrap_or(0);
    let line = |(number, row): &(String, Vec<String>)| {
        let cells = row.iter().zip(&widths).map(|(text, w)| format!("{text:<w$}"));
        format!("{number:digits$} {}", cells.collect::<Vec<_>>().join("   ")).trim_end().to_string()
    };
    let drawing = rows.iter().map(line).collect();
    (threads, drawing)
}

impl Report {
    /// `all 312 orders`, or `200 orders, not all`: in how many a test passed.
    pub fn text(&self) -> String {
        match (self.all, self.orders) {
            (true, 1) => "the only order".into(),
            (true, n) => format!("all {n} orders"),
            (_, 1) => "1 order, not all".into(),
            (_, n) if self.stopped => format!("{n} orders in {:.0} s, not all", self.elapsed.as_secs_f64()),
            (_, n) => format!("{n} orders, not all"),
        }
    }
}

impl Failed {
    /// The steps with their numbers.
    pub fn numbered(&self) -> impl Iterator<Item = (usize, &Told)> {
        self.steps.iter().enumerate().map(|(i, s)| (if i < FIRST_LINES { i } else { i + self.left_out } + 1, s))
    }

    /// The lines below the one that says why the test failed.
    pub fn lines(&self, orders: u64, elapsed: Duration, again: &str) -> Vec<String> {
        let mut out = Vec::new();
        // One thread is no picture, and of a story that is cut nobody looks at two copies.
        if self.threads.len() > 1 && self.left_out == 0 && self.drawing.iter().all(|l| l.chars().count() <= WIDEST) {
            out.extend(self.drawing.iter().cloned());
            out.push(String::new());
        }
        out.extend(self.names.iter().cloned());
        for (n, step) in self.numbered() {
            if self.left_out > 0 && n == FIRST_LINES + self.left_out + 1 {
                out.push(format!("  .. {} more steps", self.left_out));
            }
            out.push(format!("{n:3}. {}", step.text));
        }
        out.extend(self.waiting.iter().cloned());
        let changes = |n: u32| format!("{n} change{} of the thread", if n == 1 { "" } else { "s" });
        if let Some(s) = &self.search {
            let mut line = format!("order {orders}, after {:.2} s, with {}", elapsed.as_secs_f64(), changes(s.first_changes));
            if s.tries > 0 {
                let fewer = if self.changes < s.first_changes { format!("; {} left", self.changes) } else { String::new() };
                let fewest = if s.fewest { ", and none with fewer fails" } else { "" };
                line.push_str(&format!("{fewer}{fewest} ({} tried)", s.tries));
            }
            out.push(line);
        }
        out.push(format!("again: {again}"));
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_order_is_read_as_it_is_written() {
        for tape in [vec![], vec![1], vec![0, 0, 3], vec![2, 0, 0, 1, 1]] {
            assert_eq!(order_of(&order_text(&tape)), Some(tape));
        }
        for bad in ["", "1", "x:1", "3:1,3:2", "3:1,2:1", "1:-1", "99999999999:1", "1:1,"] {
            assert_eq!(order_of(bad), None, "{bad}");
        }
    }
}
