//! What a program that checks can do without: names that nothing uses, conditions that are always
//! the same, copies that a borrow would save.
//!
//! A rule looks at the text and proposes a change ([`rules`]). Whether it is right is not decided here: the engine
//! checks the program with the change, and what does not check then is not reported. So a finding
//! does not depend on how clever a rule is, and a fix leaves a program that checks.
//!
//! **The same.** A program that checks can still do something else: `_x` for `x` can be the name of another parameter, and a `let` that
//! moves can hide a variable. A rule sees to that where it can, and each says why. What decides is [`same`]: a fix is only one when
//! the kernel has the same for every declaration before and after it, with variables for names and without what never runs.
//!
//! **Trials.** A change is tried in a copy of its declaration, which stands before the original under a name of its own and calls
//! itself where the original does. So the originals stay as they are and nothing that uses them is checked again, each change
//! has its own answer, and one pass over the file answers for many of them. What is found has to check together, too: first the changes of each
//! declaration, in a copy, and in the end all of them in the text itself.
//!
//! **What nobody runs.** The checkers do not see comments, nor the program that `vow test` makes. So a fix is also only one when each comment
//! is still there, in its order, but for those of what it removes as a whole ([`Fix`]), and when `vow test` makes the same of the tests.
//! What is found and has no such fix is reported without one.

use std::cell::Cell;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use vow_core::{Decl, Diag};
use vow_kernel::Env;

pub use crate::edits::apply;
use crate::edits::{merged, Edits};
use crate::engine::{Analysis, Engine};
use crate::names::{Names, UseKind};
use crate::outline;
use crate::session::{Session, Stop, Stopped};
use same::{Answer, Claim, Same};
use tested::Tests;
use vow_syntax::comments::keeps_comments;

mod rules;
mod same;
mod tested;

/// Something to look for.
pub struct Rule {
    pub name: &'static str,
    /// What it finds, for a list.
    pub about: &'static str,
    /// Whether it is only looked for when somebody names it: what it finds can be meant like that.
    pub asked: bool,
}

pub const RULES: &[Rule] = &[
    Rule { name: "unused-import", about: "an import that nothing in the file needs", asked: false },
    Rule { name: "unused-variable", about: "a variable or a parameter that nothing uses", asked: false },
    Rule { name: "unused-declaration", about: "a declaration of a program that nothing in it uses", asked: false },
    Rule { name: "ignored-failure", about: "a call that can fail, and nobody looks", asked: false },
    Rule { name: "no-effect", about: "a statement that computes something and throws it away", asked: false },
    Rule { name: "constant-condition", about: "a condition that is always true, or never", asked: false },
    Rule { name: "unneeded-fact", about: "a `ghost let` without which everything checks", asked: false },
    Rule { name: "needless-copy", about: "a copy where the value itself could be lent", asked: false },
    Rule { name: "allocates-in-loop", about: "a value that each round makes, always the same, and frees", asked: false },
    Rule { name: "could-be-fn", about: "a `proc` that does nothing that a `fn` cannot", asked: false },
    Rule { name: "condition-may-wrap", about: "a sum in the condition of a type that wraps for some values", asked: false },
    Rule { name: "unused-field", about: "a name in a pattern that nothing uses", asked: true },
    Rule { name: "may-wrap", about: "a sum or a product that may be too large for an `i64`", asked: true },
    Rule { name: "unused-allow", about: "a comment that allows what nothing does", asked: false },
];

pub fn rule(name: &str) -> Option<&'static Rule> {
    RULES.iter().find(|r| r.name == name)
}

/// A change that takes care of a finding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fix {
    pub title: String,
    pub edits: Edits,
    /// The bytes of what it removes as a whole, with the comments in it: a declaration, or a comment.
    whole: Vec<Range<usize>>,
    /// What it says of a condition whose `if` it takes out.
    claim: Option<Claim>,
}

impl Fix {
    fn new(title: &str, edits: Edits) -> Fix {
        Fix { title: title.into(), edits: merged(&edits), whole: Vec::new(), claim: None }
    }

    /// One that removes `parts` and all that is in them.
    fn removes(title: &str, parts: Vec<Range<usize>>) -> Fix {
        Fix { whole: parts.clone(), ..Fix::new(title, parts.into_iter().map(|p| (p, String::new())).collect()) }
    }
}

/// The changes of all fixes of `findings`, as one: what `vow lint --fix` writes and what an editor gets for `source.fixAll.vow`.
pub fn fix_all(findings: &[Finding]) -> Edits {
    merged(&findings.iter().flat_map(changes).collect::<Edits>())
}

#[derive(Clone, Debug)]
pub struct Finding {
    pub rule: &'static str,
    /// The bytes it is about.
    pub at: std::ops::Range<usize>,
    pub message: String,
    pub help: Option<String>,
    pub fix: Option<Fix>,
}

impl Finding {
    /// Whether the fix changes what a file can use that imports this one.
    pub fn outward(&self) -> bool {
        // A variable inside is nobody else's.
        self.fix.as_ref().is_some_and(|x| NOTICED.contains(&self.rule) && (self.rule != "unused-variable" || x.title == PARAMETER))
    }
}

/// Why there is nothing to say about a file.
pub enum Refused {
    Stopped,
    /// It does not check. The analysis says why.
    Errors(Rc<Analysis>),
}

impl From<Stopped> for Refused {
    fn from(_: Stopped) -> Refused {
        Refused::Stopped
    }
}

/// What to do next about a candidate.
enum Next {
    /// See whether the program checks with this change.
    Ask(Edits),
    Nothing,
    Found(Verdict),
}

struct Verdict {
    message: String,
    help: Option<String>,
    /// The first of these with which the program checks is the fix.
    fixes: Vec<Fix>,
    /// Whether there is nothing to report when none does.
    certain: bool,
}

/// What to do after these answers.
type Decide = Box<dyn Fn(&[bool]) -> Next>;

/// What a rule proposes: a place, and what to do after the answers so far.
struct Candidate {
    rule: &'static str,
    at: std::ops::Range<usize>,
    next: Decide,
    /// Whether other files can notice the change.
    outward: bool,
    /// Two changes that each say [`NEVER_HERE`] at one place. When neither of them checks, there is nothing to ask.
    places: Option<[Edits; 2]>,
}

/// Checks only where nothing ever runs, and says nothing to what comes after it.
const NEVER_HERE: &str = " ghost let _ = { ghost let _: Eq(Bool, true, false) = auto; Unit.unit };";

struct Running {
    candidate: Candidate,
    answers: Vec<bool>,
    verdict: Option<Verdict>,
    /// How many fixes of the verdict did not check.
    refused: usize,
    /// Whether one of them would take out or move what can end the program.
    stops: bool,
    /// Whether one of them would take a comment away, and was right otherwise.
    comment: bool,
}

/// Why a finding has no fix, or one that leaves the value where it is.
const CAN_STOP: &str = "the value stays, for it can end the program: a sum, a difference or a product in it may not fit into an `i64`";

/// Why a finding has no fix, or one that leaves the value where it is.
const HAS_COMMENT: &str = "`vow lint --fix` leaves it, for a comment would go with it or come to stand somewhere else";

impl Running {
    /// The change to try, or `Err` with what was found.
    fn trial(&mut self) -> Result<Change, Option<Box<Finding>>> {
        if self.verdict.is_none() {
            match (self.candidate.next)(&self.answers) {
                Next::Ask(edits) => return Ok(Change::asks(edits)),
                Next::Nothing => return Err(None),
                Next::Found(v) => self.verdict = Some(v),
            }
        }
        match &self.verdict {
            Some(v) => match v.fixes.get(self.refused) {
                Some(fix) => Ok(Change::of_fix(fix)),
                None if v.certain && !self.stops && !self.comment => Err(None),
                None => Err(Some(Box::new(self.finding(None)))),
            },
            None => Err(None),
        }
    }

    fn finding(&self, fix: Option<Fix>) -> Finding {
        let (mut message, mut help) = self.verdict.as_ref().map(|v| (v.message.clone(), v.help.clone())).unwrap_or_default();
        if self.stops {
            help = Some(CAN_STOP.into());
            if self.candidate.rule == "no-effect" {
                message = "nothing uses this value".into();
            }
        }
        if self.comment && fix.is_none() {
            help = Some(HAS_COMMENT.into());
        }
        Finding { rule: self.candidate.rule, at: self.candidate.at.clone(), message, help, fix }
    }

    /// Takes the answer to the last trial. A finding when that was a fix that checks.
    fn answer(&mut self, answer: Answer) -> Option<Finding> {
        match &self.verdict {
            None => self.answers.push(answer == Answer::Yes),
            Some(v) if answer == Answer::Yes => return Some(self.finding(v.fixes.get(self.refused).cloned())),
            Some(_) => {
                self.refused += 1;
                self.stops |= answer == Answer::UnlessItStops;
                self.comment |= answer == Answer::ButForAComment;
            }
        }
        None
    }
}

/// Something to try.
#[derive(Clone)]
struct Change {
    edits: Edits,
    /// The parts that it removes whole.
    whole: Vec<Range<usize>>,
    /// For a fix, after which everything has to do the same, what it says of conditions. A question has none of this.
    claims: Option<Vec<Claim>>,
}

impl Change {
    /// The fixes of all `findings`.
    fn of<'f>(findings: impl IntoIterator<Item = &'f Finding>) -> Change {
        let mut all = Change { edits: Vec::new(), whole: Vec::new(), claims: Some(Vec::new()) };
        for f in findings.into_iter().filter_map(|f| f.fix.as_ref()) {
            all.add(&Change::of_fix(f));
        }
        all
    }

    fn of_fix(f: &Fix) -> Change {
        Change { edits: f.edits.clone(), whole: f.whole.clone(), claims: Some(f.claim.iter().cloned().collect()) }
    }

    /// To see whether something checks.
    fn asks(edits: Edits) -> Change {
        Change { edits, whole: Vec::new(), claims: None }
    }

    fn add(&mut self, other: &Change) {
        self.edits.extend(other.edits.iter().cloned());
        self.whole.extend(other.whole.iter().cloned());
        self.claims.iter_mut().for_each(|c| c.extend(other.claims.iter().flatten().cloned()));
    }

    fn and(&self, other: &Change) -> Change {
        let mut both = self.clone();
        both.add(other);
        both
    }
}

fn overlap(a: &Edits, b: &Edits) -> bool {
    a.iter().any(|(x, _)| b.iter().any(|(y, _)| (x.start < y.end && y.start < x.end) || (x == y)))
}

/// What is copied for a trial: a declaration, or the whole `rec { .. }` around it.
struct Unit {
    at: std::ops::Range<usize>,
    /// What it declares.
    names: HashSet<String>,
}

/// The trials about one file.
struct Trials<'s> {
    session: &'s mut Session,
    path: &'s Path,
    shown: String,
    text: Rc<str>,
    /// The program as it is, for what is done to all of the text.
    before: Option<(Rc<Analysis>, Env)>,
    /// What `vow test` makes of that.
    tested: Option<Rc<Tests>>,
    units: Vec<Unit>,
    /// What the names of copies end with, and then a number. Without `_`, which would make them laws (LANGUAGE.md 8.1).
    suffix: String,
    stop: Stop<'s>,
    helpers: Option<&'s Helpers<'s>>,
    /// The work of the engine at which this ends.
    until: u64,
    /// Whether it came to that.
    too_much: bool,
    /// The bytes of copies that are checked at once.
    at_once: usize,
}

/// The work for one file, in steps of the kernel ([`Engine::effort`]): so much takes two or three minutes of a processor. Trials of many places in a
/// long declaration can take any time.
pub const MOST_WORK: u64 = 1_000_000_000;
/// The bytes of copies that all threads together check at once, for what the checkers know of them takes thousands of times the memory. A
/// copy that is longer is alone.
const AT_ONCE: usize = 64 << 10;

/// What there is to say about a file.
#[derive(Debug, Default)]
pub struct Looked {
    pub findings: Vec<Finding>,
    /// Whether it was left out, because it would take more than [`MOST_WORK`].
    pub too_much: bool,
    /// Whether it is there for others to import, and is in no package, so that nobody knows all who do.
    pub open: bool,
}

/// What is said of a file with [`Looked::too_much`].
pub const TOO_MUCH: &str = "this file takes too much work and was left out: its declarations are long and have many places to look at";

/// Threads for the trials of a command that has the machine for itself.
pub struct Helpers<'h> {
    pub threads: usize,
    /// An engine for one of them.
    pub engine: &'h (dyn Fn() -> Engine + Sync),
    /// The work for the trials of one file, such as [`MOST_WORK`].
    pub work: u64,
}

/// How many trials are worth a thread, which has to read the program first.
const FOR_A_THREAD: usize = 8;

/// The units of a file, in the order of the text.
fn units(names: &Names) -> Vec<Unit> {
    let mut out: Vec<Unit> = Vec::new();
    for item in &names.items {
        let at = item.group.clone().unwrap_or(item.span.clone());
        if out.last().is_none_or(|u| u.at != at) {
            out.push(Unit { at, names: HashSet::new() });
        }
        out.last_mut().into_iter().for_each(|u| u.names.extend(item.name.iter().map(|n| n.0.clone())));
    }
    out
}

/// A candidate about a part of a unit, or about the whole file.
type Asked = (Option<usize>, Candidate);

impl<'s> Trials<'s> {
    fn new(
        session: &'s mut Session,
        path: &'s Path,
        shown: String,
        names: &Names,
        stop: Stop<'s>,
        helpers: Option<&'s Helpers<'s>>,
        work: u64,
    ) -> Trials<'s> {
        let mut suffix = "lint".to_string();
        while names.text.contains(&suffix) {
            suffix.push('x');
        }
        let until = session.engine.effort().get().saturating_add(work);
        let text = names.text.clone();
        Trials {
            session,
            path,
            shown,
            text,
            before: None,
            tested: None,
            units: units(names),
            suffix,
            stop,
            helpers,
            until,
            too_much: false,
            at_once: AT_ONCE,
        }
    }

    /// Finishes the analysis of the open file `path`, as long as that is not too much work.
    fn complete(&mut self, path: &Path) -> Result<Rc<Analysis>, Stopped> {
        self.within(|engine, stop| engine.complete(path, stop))
    }

    /// Does something that ends when `stop` says so, or when there was too much work.
    fn within<T>(&mut self, f: impl FnOnce(&mut Engine, Stop) -> Option<T>) -> Result<T, Stopped> {
        let (work, until, over) = (self.session.engine.effort(), self.until, Cell::new(false));
        let stop = || {
            over.set(over.get() || work.get() > until);
            over.get() || (self.stop)()
        };
        let done = if stop() { None } else { f(&mut self.session.engine, &stop) };
        self.too_much |= over.get();
        done.ok_or(Stopped)
    }

    /// Whether the whole file checks with `change`, and what is left of it does the same.
    fn check(&mut self, change: &Change) -> Result<bool, Stopped> {
        Ok(self.checks(change)? == Answer::Yes)
    }

    fn checks(&mut self, change: &Change) -> Result<Answer, Stopped> {
        let text = apply(&self.text, &change.edits);
        let after = self.set(&text)?;
        if !after.diags.is_empty() {
            return Ok(Answer::No);
        }
        let Some(claims) = &change.claims else { return Ok(Answer::Yes) };
        let Some((program, old)) = &self.before else { return Ok(Answer::No) };
        let Some(new) = self.session.engine.checkers(self.path) else { return Ok(Answer::No) };
        let gone = |d: &&Decl| change.whole.iter().any(|r| r.contains(&(d.span().start as usize)));
        let before: Vec<&Decl> = own_decls(program).into_iter().filter(|d| !gone(d)).collect();
        let answer = Same::new(old, new.env(), not_library(&after)).all(&before, &own_decls(&after), claims);
        let program = program.clone();
        if answer == Answer::Yes && self.tests(&program, true) != self.tests(&after, false) {
            return Ok(Answer::No);
        }
        Ok(self.with_comments(answer, change))
    }

    /// `answer` about a fix, unless that would take a comment away or past another one.
    fn with_comments(&self, answer: Answer, change: &Change) -> Answer {
        let kept = || keeps_comments(&self.text, &apply(&self.text, &change.edits), &change.whole);
        if answer == Answer::Yes && change.claims.is_some() && !kept() {
            return Answer::ButForAComment;
        }
        answer
    }

    /// What `vow test` makes of the tests of `program`, or why it does not. The program as it `was` is asked about again and again.
    fn tests(&mut self, program: &Analysis, was: bool) -> Rc<Tests> {
        if let Some(known) = self.tested.as_ref().filter(|_| was) {
            return known.clone();
        }
        let tests = Rc::new(self.session.tests(program));
        if was {
            self.tested = Some(tests.clone());
        }
        tests
    }

    fn set(&mut self, text: &str) -> Result<Rc<Analysis>, Stopped> {
        self.session.engine.set_text(self.path, &self.shown, text.into());
        self.complete(self.path)
    }

    /// The unit with `edits`, under other names.
    fn copy(&self, unit: usize, edits: &Edits, number: usize) -> String {
        let unit = &self.units[unit];
        let within = |r: &std::ops::Range<usize>| r.start - unit.at.start..r.end - unit.at.start;
        // What changes with it in other declarations is tried with all of the file.
        let own = edits.iter().filter(|(r, _)| unit.at.start <= r.start && r.end <= unit.at.end);
        let edits: Edits = own.map(|(r, new)| (within(r), new.clone())).collect();
        let names = Names::of(apply(&self.text[unit.at.clone()], &edits).into());
        let suffix = format!("{}{number}", self.suffix);
        let mut renamed: Edits = Vec::new();
        for item in &names.items {
            // The name of a `bench` is a text.
            let end = item.name.as_ref().map(|n| n.1.end - usize::from(item.kind == outline::Kind::Bench));
            renamed.extend(end.map(|e| (e..e, suffix.clone())));
        }
        for u in names.uses.iter().filter(|u| u.kind == UseKind::Path { variable: None } && unit.names.contains(&u.path)) {
            renamed.push((u.at().end..u.at().end, suffix.clone()));
        }
        apply(&names.text, &renamed)
    }

    /// For each of `asked`, a unit and changes in it, whether that checks. Many of them are shared out to threads.
    fn answers(&mut self, asked: &[(usize, Change)]) -> Result<Vec<Answer>, Stopped> {
        let threads = self.helpers.map_or(1, |h| h.threads.min(asked.len() / FOR_A_THREAD).max(1));
        let Some(helpers) = self.helpers.filter(|_| threads > 1) else {
            let answers = self.answers_here(asked)?;
            return Ok(answers.into_iter().zip(asked).map(|(a, (_, change))| self.with_comments(a, change)).collect());
        };
        let open: Vec<(PathBuf, String)> = {
            let engine = &self.session.engine;
            let others = engine.open_files().into_iter().filter(|p| p != self.path);
            others.filter_map(|p| Some((p.clone(), engine.text(&p)?.to_string()))).collect()
        };
        let (path, shown, text) = (self.path, &*self.shown, &*self.text);
        // Every so-manyth, for those next to each other are about the same declaration and take equally long.
        let part = |n: usize| asked.iter().skip(n).step_by(threads).cloned().collect::<Vec<_>>();
        let effort = self.session.engine.effort();
        let (left, at_once) = (self.until.saturating_sub(effort.get()) / threads as u64, AT_ONCE / threads);
        let work = |n: usize| {
            let mut session = Session::new((helpers.engine)());
            for (p, text) in &open {
                session.engine.set_text(p, &p.to_string_lossy(), text.as_str().into());
            }
            let names = Names::of(text.into());
            let used = session.engine.effort();
            // To read the program is no trial, and ends as it did in the main thread.
            let mut trials = Trials::new(&mut session, path, shown.to_string(), &names, &|| false, None, u64::MAX);
            trials.set(text)?;
            let before = used.get();
            (trials.until, trials.at_once) = (before + left, at_once);
            let answers = trials.answers_here(&part(n));
            Ok((answers.ok(), used.get() - before))
        };
        let parts = std::thread::scope(|s| {
            let running: Vec<_> = (0..threads).map(|n| s.spawn(move || work(n))).collect();
            running.into_iter().map(|r| r.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).collect::<Result<Vec<_>, _>>()
        })?;
        // Nobody stops a thread but its share of the work.
        effort.set(effort.get() + parts.iter().map(|p| p.1).sum::<u64>());
        self.too_much |= parts.iter().any(|p| p.0.is_none());
        let parts = parts.into_iter().map(|p| p.0).collect::<Option<Vec<_>>>().ok_or(Stopped)?;
        Ok(asked.iter().enumerate().map(|(i, (_, change))| self.with_comments(parts[i % threads][i / threads], change)).collect())
    }

    /// The same on this thread. What the checkers know of a copy is only kept for those that are checked at once.
    fn answers_here(&mut self, asked: &[(usize, Change)]) -> Result<Vec<Answer>, Stopped> {
        let mut order: Vec<usize> = (0..asked.len()).collect();
        order.sort_by_key(|n| asked[*n].0);
        let mut answers = vec![Answer::No; asked.len()];
        let mut left = &order[..];
        while !left.is_empty() {
            let mut bytes = 0;
            let fit = left.iter().take_while(|n| {
                let at = &self.units[asked[**n].0].at;
                bytes += at.end - at.start;
                bytes <= self.at_once
            });
            let (now, later) = left.split_at(fit.count().max(1));
            let part: Vec<(usize, Change)> = now.iter().map(|n| asked[*n].clone()).collect();
            for (n, answer) in now.iter().zip(self.answers_at_once(&part)?) {
                answers[*n] = answer;
            }
            left = later;
        }
        Ok(answers)
    }

    fn answers_at_once(&mut self, asked: &[(usize, Change)]) -> Result<Vec<Answer>, Stopped> {
        let mut answers: Vec<Option<Answer>> = vec![None; asked.len()];
        let copies: Vec<String> = asked.iter().enumerate().map(|(n, (unit, c))| self.copy(*unit, &c.edits, n)).collect();
        loop {
            // The copies that have no answer yet, each before its unit.
            let mut open: Vec<usize> = (0..asked.len()).filter(|n| answers[*n].is_none()).collect();
            if open.is_empty() {
                break;
            }
            open.sort_by_key(|n| asked[*n].0);
            let (mut text, mut done) = (String::new(), 0);
            let mut places = Vec::new();
            // By how much the originals have moved.
            let mut moved: HashMap<usize, usize> = HashMap::new();
            for n in &open {
                let start = self.units[asked[*n].0].at.start;
                text.push_str(&self.text[done..start]);
                done = start;
                places.push(text.len()..text.len() + copies[*n].len());
                text.push_str(&copies[*n]);
                text.push('\n');
                moved.insert(asked[*n].0, text.len() - start);
            }
            text.push_str(&self.text[done..]);
            let analysis = self.set(&text)?;
            let Some(own) = analysis.loaded.root().map(|f| f.file) else { return Err(Stopped) };
            // The copy around a byte.
            let copy = |at: usize| places.partition_point(|p| p.start <= at).checked_sub(1).filter(|i| at <= places[*i].end);
            let wrong: HashSet<usize> =
                analysis.diags.iter().filter(|d| d.span.file == own).filter_map(|d| copy(d.span.start as usize)).collect();
            // It is right only when the checkers said so: with an error in one declaration, others may not have been looked at.
            let (mut right, mut unknown) = (HashSet::new(), HashSet::new());
            for c in analysis.stages.last().filter(|s| s.report.file == own).into_iter().flat_map(|s| &s.report.decls) {
                if let Some(i) = copy(c.decl.span().start as usize) {
                    if c.elab.is_some() { &mut right } else { &mut unknown }.insert(i);
                }
            }
            let checkers = self.session.engine.checkers(self.path);
            let mut same = checkers.as_ref().map(|c| Same::new(c.env(), c.env(), not_library(&analysis)));
            let decls = own_decls(&analysis);
            let within = |r: Range<usize>| decls.iter().copied().filter(|d| r.contains(&(d.span().start as usize))).collect::<Vec<_>>();
            let before = answers.iter().flatten().count();
            for (i, n) in open.iter().enumerate() {
                if wrong.contains(&i) {
                    answers[*n] = Some(Answer::No);
                } else if right.contains(&i) && !unknown.contains(&i) {
                    let (unit, change) = &asked[*n];
                    let Some(claims) = &change.claims else {
                        answers[*n] = Some(Answer::Yes);
                        continue;
                    };
                    let (by, at) = (moved[unit], &self.units[*unit].at);
                    let original = within(at.start + by..at.end + by);
                    let claims: Vec<Claim> = claims.iter().map(|(r, always)| (r.start + by..r.end + by, *always)).collect();
                    answers[*n] = same.as_mut().map(|s| {
                        s.renamed(format!("{}{n}", self.suffix));
                        if original.is_empty() {
                            Answer::No
                        } else {
                            s.all(&original, &within(places[i].clone()), &claims)
                        }
                    });
                }
            }
            if answers.iter().flatten().count() == before {
                break;
            }
        }
        Ok(answers.into_iter().map(|a| a.unwrap_or(Answer::No)).collect())
    }

    /// Asks about each of `candidates`. What is reported checks together, but for findings without a fix.
    fn run(&mut self, candidates: Vec<Asked>) -> Result<Vec<(bool, Finding)>, Stopped> {
        let mut found: Vec<(bool, Finding)> = Vec::new();
        let mut accepted = Change::of([]);
        let mut running: Vec<(usize, Running)> = Vec::new();
        for (unit, candidate) in candidates {
            let mut one = Running { candidate, answers: Vec::new(), verdict: None, refused: 0, stops: false, comment: false };
            if let Some(unit) = unit {
                running.push((unit, one));
                continue;
            }
            // What stands outside of declarations is about all of them, and so each goes alone.
            loop {
                let change = match one.trial() {
                    Ok(change) => change,
                    Err(finding) => {
                        found.extend(finding.map(|f| (one.candidate.outward, *f)));
                        break;
                    }
                };
                let all = accepted.and(&change);
                let answer = self.checks(&if change.claims.is_some() { all.clone() } else { Change::asks(all.edits.clone()) })?;
                if let Some(finding) = one.answer(answer) {
                    accepted = all;
                    found.push((one.candidate.outward, finding));
                    break;
                }
            }
        }
        self.leave_out_what_runs(&mut running)?;
        // By unit, in the order of the rules.
        let mut inside: BTreeMap<usize, Vec<(bool, Finding)>> = BTreeMap::new();
        while !running.is_empty() {
            let mut asked = Vec::new();
            let mut waiting = Vec::new();
            for (unit, mut one) in running {
                match one.trial() {
                    Ok(change) => {
                        asked.push((unit, change));
                        waiting.push((unit, one));
                    }
                    Err(finding) => found.extend(finding.map(|f| (one.candidate.outward, *f))),
                }
            }
            let answers = self.answers(&asked)?;
            running = Vec::new();
            for ((unit, mut one), answer) in waiting.into_iter().zip(answers) {
                match one.answer(answer) {
                    Some(finding) => inside.entry(unit).or_default().push((one.candidate.outward, finding)),
                    None => running.push((unit, one)),
                }
            }
        }
        let good = self.together(inside)?;
        let all = accepted.and(&Change::of(good.iter().map(|(_, f)| f)));
        if all.edits.is_empty() || self.check(&all)? {
            found.extend(good);
        } else {
            self.halves(good, &mut accepted, &mut found)?;
        }
        Ok(found)
    }

    /// Takes out the candidates with two places where something may run. One copy of each unit asks about all its places, so this takes as long as
    /// a check, where a trial for each takes as long as many. That something never runs is asked again, alone.
    fn leave_out_what_runs(&mut self, running: &mut Vec<(usize, Running)>) -> Result<(), Stopped> {
        let mut by_unit: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (n, (unit, _)) in running.iter().enumerate().filter(|(_, (_, one))| one.candidate.places.is_some()) {
            by_unit.entry(*unit).or_default().push(n);
        }
        if by_unit.is_empty() {
            return Ok(());
        }
        let runs = self.what_runs(&by_unit, running)?;
        let mut n = 0;
        running.retain(|_| {
            n += 1;
            !runs.contains(&(n - 1))
        });
        Ok(())
    }

    /// The candidates of `by_unit`, which has their numbers in `running`, of which both places may run. In a declaration that is too much work for
    /// the checker with the questions in it, that is all of them. None of them when the text has errors.
    fn what_runs(&mut self, by_unit: &BTreeMap<usize, Vec<usize>>, running: &[(usize, Running)]) -> Result<HashSet<usize>, Stopped> {
        let (mut text, mut done) = (String::new(), 0);
        // Each copy, and each place in the text with its candidate.
        let mut copies: Vec<(Range<usize>, &[usize])> = Vec::new();
        let mut places: Vec<(Range<usize>, usize)> = Vec::new();
        for (number, (unit, of)) in by_unit.iter().enumerate() {
            let mut inner_first = of.clone();
            // What ends at one byte ends from the inside to the outside, and what is inside begins later.
            inner_first.sort_by_key(|n| std::cmp::Reverse(running[*n].1.candidate.at.start));
            let (mut all, mut said) = (Edits::new(), Vec::new());
            for n in inner_first {
                for edits in running[n].1.candidate.places.iter().flatten() {
                    said.extend(edits.iter().filter(|e| e.1.contains(NEVER_HERE)).map(|e| (e.0.start, n)));
                    all.extend(edits.iter().cloned());
                }
            }
            said.sort_by_key(|(at, _)| *at);
            let copy = self.copy(*unit, &all, number);
            let start = self.units[*unit].at.start;
            text.push_str(&self.text[done..start]);
            done = start;
            let found: Vec<usize> = copy.match_indices(NEVER_HERE).map(|(at, _)| text.len() + at).collect();
            if found.len() != said.len() {
                return Ok(HashSet::new());
            }
            places.extend(found.iter().zip(said).map(|(at, (_, n))| (*at..at + NEVER_HERE.len(), n)));
            copies.push((text.len()..text.len() + copy.len(), of));
            text.push_str(&copy);
            text.push('\n');
        }
        text.push_str(&self.text[done..]);
        let (path, text) = (self.path, text.into());
        let ranges: Vec<Range<usize>> = copies.iter().map(|c| c.0.clone()).collect();
        // `None` also comes from a stop, and nobody else says why.
        let mut stopped = false;
        let wrong = self.within(|engine, stop| {
            let wrong = engine.refusals(path, &text, &ranges, stop);
            stopped = wrong.is_none() && stop();
            Some(wrong)
        })?;
        if stopped {
            return Err(Stopped);
        }
        let Some(wrong) = wrong else { return Ok(HashSet::new()) };
        let gave_up = |code: &str| code == vow_kernel::codes::E_GAVE_UP || vow_cache::gave_up(code);
        let within = |d: &Diag, r: &Range<usize>| r.contains(&(d.span.start as usize));
        let mut runs = HashSet::new();
        for (copy, of) in &copies {
            if wrong.iter().any(|d| gave_up(d.code) && within(d, copy)) {
                runs.extend(of.iter().copied());
                continue;
            }
            let mut refused: HashMap<usize, usize> = HashMap::new();
            for (at, n) in places.iter().filter(|(at, _)| copy.contains(&at.start)) {
                *refused.entry(*n).or_default() += usize::from(wrong.iter().any(|d| within(d, at)));
            }
            runs.extend(refused.into_iter().filter(|(_, times)| *times == 2).map(|(n, _)| n));
        }
        Ok(runs)
    }

    /// For each unit those of its findings whose changes check together.
    fn together(&mut self, inside: BTreeMap<usize, Vec<(bool, Finding)>>) -> Result<Vec<(bool, Finding)>, Stopped> {
        let mut out = Vec::new();
        let mut units: Vec<(usize, Vec<(bool, Finding)>)> = Vec::new();
        for (unit, findings) in inside {
            let mut taken: Edits = Vec::new();
            let mut kept = Vec::new();
            for (outward, finding) in findings {
                // What another change removes or replaces is looked at again after that.
                if !overlap(&changes(&finding), &taken) {
                    taken.extend(changes(&finding));
                    kept.push((outward, finding));
                }
            }
            units.push((unit, kept));
        }
        let all = |f: &[(bool, Finding)]| Change::of(f.iter().map(|(_, f)| f));
        let answers = self.answers(&units.iter().map(|(u, f)| (*u, all(f))).collect::<Vec<_>>())?;
        let mut apart = Vec::new();
        for ((unit, findings), answer) in units.into_iter().zip(answers) {
            if answer == Answer::Yes {
                out.extend(findings);
            } else {
                apart.push((unit, Vec::new(), VecDeque::from(findings)));
            }
        }
        // Two of these are good alone and not together: one after the other.
        while !apart.is_empty() {
            let asked: Vec<(usize, Change)> =
                apart.iter().map(|(u, good, next)| (*u, all(good).and(&all(&next.as_slices().0[..1])))).collect();
            let answers = self.answers(&asked)?;
            for ((_, good, next), answer) in apart.iter_mut().zip(answers) {
                let one = next.pop_front();
                good.extend(one.filter(|_| answer == Answer::Yes));
            }
            for (_, good, _) in apart.iter_mut().filter(|a| a.2.is_empty()) {
                out.append(good);
            }
            apart.retain(|a| !a.2.is_empty());
        }
        Ok(out)
    }

    /// Those of `findings` with which the text itself checks. Another declaration may have needed what a change took away, for it sees the body of a `fn`.
    fn halves(&mut self, findings: Vec<(bool, Finding)>, accepted: &mut Change, found: &mut Vec<(bool, Finding)>) -> Result<(), Stopped> {
        let all = accepted.and(&Change::of(findings.iter().map(|(_, f)| f)));
        if self.check(&all)? {
            *accepted = all;
            found.extend(findings);
        } else if findings.len() > 1 {
            let mut first = findings;
            let second = first.split_off(first.len() / 2);
            self.halves(first, accepted, found)?;
            self.halves(second, accepted, found)?;
        }
        Ok(())
    }
}

/// The declarations of the file that was looked at, as the kernel wrote them out.
fn own_decls(analysis: &Analysis) -> Vec<&Decl> {
    let own = analysis.stages.last().filter(|s| analysis.loaded.root().is_some_and(|f| f.file == s.report.file));
    own.into_iter().flat_map(|s| &s.report.decls).filter_map(|c| c.elab.as_deref()).collect()
}

/// The numbers of the files that are not of the library.
fn not_library(analysis: &Analysis) -> HashSet<u32> {
    analysis.loaded.files.iter().filter(|f| !f.library).map(|f| f.file).collect()
}

/// The changes of a fix.
fn changes(f: &Finding) -> Edits {
    f.fix.iter().flat_map(|f| f.edits.iter().cloned()).collect()
}

/// What a comment allows: the rules, and the bytes of the text where.
struct Allowed {
    at: std::ops::Range<usize>,
    names: Vec<(String, std::ops::Range<usize>)>,
    inside: std::ops::Range<usize>,
}

impl Allowed {
    fn covers(&self, at: usize) -> bool {
        self.inside.start <= at && at < self.inside.end.max(1)
    }
}

/// What comes before the names in a comment that allows something.
const ALLOW: &str = "lint: allow ";

/// The comments `// lint: allow NAME, NAME: why`. One before the first import or declaration, with an empty line behind it, counts
/// for the file, one above a declaration for that, and one on a line, or alone on the line before, for that line.
fn allowed(names: &Names) -> Vec<Allowed> {
    let text = &*names.text;
    let mut out = Vec::new();
    let first = names.tokens.first().map_or(0, |t| outline::range(t).start);
    let mut start = 0;
    let lines: Vec<(usize, &str)> = text
        .split_inclusive('\n')
        .map(|l| {
            start += l.len();
            (start - l.len(), l)
        })
        .collect();
    for (n, (from, line)) in lines.iter().enumerate() {
        let Some(slashes) = line.find("//").filter(|i| line[*i..].trim_start_matches('/').trim_start().starts_with(ALLOW)) else {
            continue;
        };
        // Two slashes in a string are no comment: a token covers them.
        let at = from + slashes;
        let near = names.tokens.partition_point(|t| outline::range(t).end <= at);
        if names.tokens.get(near).is_some_and(|t| outline::range(t).start < at) {
            continue;
        }
        let list = at + line[slashes..].find(ALLOW).unwrap_or_default() + ALLOW.len();
        let rest = &text[list..from + line.trim_end().len()];
        let mut place = list;
        let mut found = Vec::new();
        for part in rest.split(':').next().unwrap_or_default().split(',') {
            let name = part.trim();
            let begin = place + (part.len() - part.trim_start().len());
            found.push((name.to_string(), begin..begin + name.len()));
            place += part.len() + 1;
        }
        let whole = |i: usize| lines[i].0..lines[i].0 + lines[i].1.len();
        let comment = |i: &usize| lines[*i].1.trim_start().starts_with("//");
        let inside = if line[..slashes].trim().is_empty() {
            // The first line after the comment.
            let next = (n + 1..lines.len()).find(|i| !comment(i));
            match next {
                Some(i) if at < first && lines[i].1.trim().is_empty() => 0..text.len(),
                Some(i) => {
                    let begin = lines[i].0 + (lines[i].1.len() - lines[i].1.trim_start().len());
                    let item = names.items.iter().find(|d| d.span.start == begin);
                    item.map_or(whole(i), |d| d.span.clone())
                }
                None => whole(n),
            }
        } else {
            whole(n)
        };
        out.push(Allowed { at: at..from + line.trim_end().len(), names: found, inside });
    }
    out
}

/// The bytes of the line, or of the whole lines, that `at` has for itself, and otherwise `at`.
fn whole_lines(text: &str, at: &std::ops::Range<usize>) -> std::ops::Range<usize> {
    let start = text[..at.start].rfind('\n').map_or(0, |i| i + 1);
    let end = text[at.end..].find('\n').map_or(text.len(), |i| at.end + i + 1);
    let alone = text[start..at.start].trim().is_empty() && text[at.end..end].trim().is_empty();
    if alone {
        start..end
    } else {
        at.clone()
    }
}

impl Session {
    /// What `rules` find in the open files `files`, in the order of each text. What one of them declares may be used in another.
    /// The texts stay as they are. A file that would take too much work is left out.
    ///
    /// `named` are the rules that somebody named, whose fixes may take from a file what one that is not among `files` imports it for.
    pub fn lint(
        &mut self,
        files: &[PathBuf],
        rules: &HashSet<&'static str>,
        named: &HashSet<&'static str>,
        stop: Stop,
        helpers: Option<&Helpers>,
    ) -> Result<Vec<Looked>, Refused> {
        let (mut whole, mut envs): (Vec<rules::File>, Vec<Option<Env>>) = (Vec::new(), Vec::new());
        for path in files {
            let analysis = self.engine.complete(path, stop).ok_or(Refused::Stopped)?;
            if !analysis.diags.is_empty() {
                return Err(Refused::Errors(analysis));
            }
            let Some(text) = self.engine.text(path).cloned() else { return Err(Refused::Stopped) };
            // Later the engine has other texts.
            envs.push(self.engine.checkers(path).map(|c| c.env().clone()));
            whole.push(rules::File { path: path.clone(), names: self.names(&text), analysis, others: Others::default() });
        }
        if rules.iter().any(|r| NOTICED.contains(r)) {
            let mut known = HashMap::new();
            for file in whole.iter_mut() {
                file.others = self.others(&file.path, files, &mut known);
                file.others.library = !file.is_program();
            }
        }
        let mut out = Vec::new();
        for (n, file) in whole.iter().enumerate() {
            let shown = file.analysis.loaded.root().map(|f| f.path.clone()).unwrap_or_default();
            let text = file.names.text.clone();
            // Without helpers someone waits in an editor, and this runs again after every change.
            let work = helpers.map_or(MOST_WORK / 4, |h| h.work);
            let mut trials = Trials::new(self, &file.path, shown, &file.names, stop, helpers, work);
            trials.before = envs[n].clone().map(|env| (file.analysis.clone(), env));
            let place = |at: usize| trials.units.iter().position(|u| u.at.start <= at && at < u.at.end);
            let candidates = rules::candidates(&whole, n, envs[n].as_ref(), rules);
            let candidates = candidates.into_iter().map(|c| (place(c.at.start).filter(|_| c.rule != "unused-import"), c)).collect();
            let found = trials.run(candidates).and_then(|found| trials.seen_outside(&whole, n, found));
            let unused = found.and_then(|mut found| {
                if rules.contains("unused-declaration") {
                    trials.unused(&whole, n, &mut found)?;
                }
                Ok(found)
            });
            let left = unused.and_then(|mut found| {
                let fixes = |f: &[Finding]| f.iter().filter(|f| f.fix.is_some()).count();
                let before = fixes(&found);
                settle(&file.names, &mut found, rules);
                for f in found.iter_mut().filter(|f| file.others.need(f, named)) {
                    f.fix = None;
                    f.help = Some(file.others.why());
                }
                // They were right together, and now there are fewer, or there is a comment that goes, which a `derive` may read.
                if fixes(&found) != before || found.iter().any(|f| f.rule == "unused-allow") {
                    trials.those_left(&mut found)?;
                }
                Ok(found)
            });
            let too_much = trials.too_much;
            // Whatever happened, the text is that of the caller again.
            self.engine.set_text(&file.path, &file.shown(), text);
            let found = match left {
                Err(Stopped) if too_much => {
                    out.push(Looked { findings: Vec::new(), too_much, open: false });
                    continue;
                }
                left => left?,
            };
            out.push(Looked { findings: found, too_much: false, open: file.is_open() });
        }
        for path in files {
            self.engine.complete(path, stop).ok_or(Refused::Stopped)?;
        }
        Ok(out)
    }
}

impl Trials<'_> {
    /// Leaves out the changes that a file which imports this one does not check with.
    fn seen_outside(&mut self, files: &[rules::File], own: usize, found: Vec<(bool, Finding)>) -> Result<Vec<Finding>, Stopped> {
        let outside: Vec<&rules::File> =
            files.iter().enumerate().filter(|(i, f)| *i != own && f.imports(&files[own])).map(|(_, f)| f).collect();
        let mut out = Vec::new();
        let all: Edits = found.iter().filter(|(outward, _)| *outward).flat_map(|(_, f)| changes(f)).collect();
        let good = outside.is_empty() || all.is_empty() || self.others(&all, &outside)?;
        for (outward, finding) in found {
            if good || !outward || self.others(&changes(&finding), &outside)? {
                out.push(finding);
            }
        }
        Ok(out)
    }

    /// Takes from `found` the changes that are not right without those that are gone.
    fn those_left(&mut self, found: &mut [Finding]) -> Result<(), Stopped> {
        if self.check(&Change::of(found.iter()))? {
            return Ok(());
        }
        let mut good = Change::of([]);
        for f in found.iter_mut().filter(|f| f.fix.is_some()) {
            let all = good.and(&Change::of([&*f]));
            if self.check(&all)? {
                good = all;
            } else {
                f.fix = None;
            }
        }
        Ok(())
    }

    fn others(&mut self, edits: &Edits, outside: &[&rules::File]) -> Result<bool, Stopped> {
        let text = apply(&self.text, edits);
        self.session.engine.set_text(self.path, &self.shown, text.as_str().into());
        for f in outside {
            let after = self.complete(&f.path)?;
            let Some(checkers) = self.session.engine.checkers(&f.path).filter(|_| after.diags.is_empty()) else { return Ok(false) };
            // Its text is the same, but a name in it could mean something else now.
            if Same::new(checkers.env(), checkers.env(), not_library(&after)).all(&own_decls(&f.analysis), &own_decls(&after), &[])
                != Answer::Yes
                || self.session.tests(&f.analysis) != self.session.tests(&after)
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Adds to `before` the declarations that nothing uses, when the program with the changes there checks without all of them.
    fn unused(&mut self, files: &[rules::File], own: usize, before: &mut Vec<Finding>) -> Result<(), Stopped> {
        let mut found = rules::unused_declarations(files, own);
        let outside: Vec<&rules::File> =
            files.iter().enumerate().filter(|(i, f)| *i != own && f.imports(&files[own])).map(|(_, f)| f).collect();
        let checks = |t: &mut Self, more: &[Finding]| {
            let all = Change::of(before.iter().chain(more));
            Ok::<_, Stopped>(t.check(&all)? && t.others(&all.edits, &outside)?)
        };
        if found.is_empty() || checks(self, &found)? {
            before.append(&mut found);
            return Ok(());
        }
        // Something needs one of them without naming it, such as `auto` a law.
        let (mut good, mut out) = (Vec::new(), Vec::new());
        for f in found.drain(..).rev() {
            good.push(f);
            if checks(self, &good)? {
                out.extend(good.last().cloned());
            } else {
                good.pop();
            }
        }
        before.extend(out.into_iter().rev());
        Ok(())
    }
}

/// The files that import one which is looked at, and are not looked at themselves.
#[derive(Default)]
pub struct Others {
    /// Their names, and what they use.
    files: Vec<(String, Rc<Names>)>,
    /// Whether there may be more: a directory or a file cannot be read, or there are too many.
    unknown: bool,
    /// The file is there for others to import, which can stand anywhere.
    library: bool,
}

/// The rules whose fixes another file can notice that imports this one.
const NOTICED: [&str; 4] = ["unused-declaration", "unused-import", "could-be-fn", "unused-variable"];

impl Others {
    /// Whether the fix of `f` is left to who names its rule.
    fn need(&self, f: &Finding, named: &HashSet<&'static str>) -> bool {
        // Who imports a file has what that imports, too. Of its declarations, the rules leave alone those that are for others.
        let unknown = self.unknown || (self.library && f.rule == "unused-import");
        (unknown || !self.files.is_empty()) && f.outward() && !named.contains(f.rule)
    }

    fn why(&self) -> String {
        match self.files.first() {
            Some((name, _)) => format!("`{name}` imports this file, so the fix is only made when `--rule` names the rule"),
            None => "which files import this one is not known, so the fix is only made when `--rule` names the rule".into(),
        }
    }
}

/// What the fix of a parameter is called.
const PARAMETER: &str = "Begin its name with `_`";

impl Session {
    /// The files that import `path`, directly or through others, and are not among `looked`. `known` has what each file imports, for the
    /// next question.
    fn others(&mut self, path: &Path, looked: &[PathBuf], known: &mut HashMap<PathBuf, Vec<PathBuf>>) -> Others {
        let Some(all) = self.engine.host().beside(path) else { return Others { unknown: true, ..Others::default() } };
        // The files that each imports, of those that say so at all.
        let imports: Vec<(PathBuf, Vec<PathBuf>, String)> = all
            .into_iter()
            .map(|(p, text)| {
                let text = self.engine.text(&p).map_or(text, |t| t.to_string());
                if let Some(there) = known.get(&p) {
                    return (p, there.clone(), text);
                }
                let names = if text.contains("import") { Names::of(text.as_str().into()).imports } else { Vec::new() };
                let dir = p.parent().unwrap_or(Path::new("")).to_path_buf();
                let there =
                    names.iter().filter(|(i, _)| !i.starts_with("std/")).filter_map(|(i, _)| crate::disk::canonicalize(dir.join(i)).ok());
                let there: Vec<PathBuf> = there.collect();
                known.insert(p.clone(), there.clone());
                (p, there, text)
            })
            .collect();
        let mut reached: HashSet<&Path> = HashSet::from([path]);
        loop {
            let next: Vec<&Path> = imports
                .iter()
                .filter(|(p, there, _)| !reached.contains(p.as_path()) && there.iter().any(|i| reached.contains(i.as_path())))
                .map(|(p, _, _)| p.as_path())
                .collect();
            if next.is_empty() {
                break;
            }
            reached.extend(next);
        }
        let those = imports.iter().filter(|(p, _, _)| p != path && reached.contains(p.as_path()) && !looked.contains(p));
        let name = |p: &Path| p.file_name().map_or(String::new(), |n| n.to_string_lossy().into_owned());
        Others { files: those.map(|(p, _, text)| (name(p), Rc::new(Names::of(text.as_str().into())))).collect(), ..Others::default() }
    }
}

/// Whether `f` is about a part of what `edits` replace.
fn inside(f: &Finding, edits: &Edits) -> bool {
    edits.iter().any(|(r, _)| r.start <= f.at.start && f.at.end <= r.end)
}

/// Takes out what comments allow, reports those that allow nothing, and sorts.
fn settle(names: &Names, found: &mut Vec<Finding>, rules: &HashSet<&'static str>) {
    let mut used: HashSet<(usize, usize)> = HashSet::new();
    let allowed = allowed(names);
    found.retain(|f| {
        let mut keep = true;
        for (i, a) in allowed.iter().enumerate().filter(|(_, a)| a.covers(f.at.start)) {
            for (j, _) in a.names.iter().enumerate().filter(|(_, (n, _))| n == f.rule) {
                used.insert((i, j));
                keep = false;
            }
        }
        keep
    });
    if rules.contains("unused-allow") {
        for (i, a) in allowed.iter().enumerate() {
            for (j, (name, at)) in a.names.iter().enumerate() {
                let known = rule(name);
                // About a rule that nobody asked for now there is nothing to say.
                if used.contains(&(i, j)) || known.is_some_and(|r| !rules.contains(r.name)) {
                    continue;
                }
                let message = match known {
                    Some(_) => format!("nothing here is a case of `{name}`"),
                    None => format!("there is no rule `{name}`"),
                };
                let only = a.names.len() == 1 && known.is_some();
                let fix = only.then(|| {
                    let line = whole_lines(&names.text, &a.at);
                    let before = names.text[..line.start].trim_end_matches([' ', '\t']).len();
                    let start = if line.start == a.at.start { before } else { line.start };
                    let comment = start..line.end;
                    Fix::removes("Remove the comment", vec![comment])
                });
                found.push(Finding { rule: "unused-allow", at: at.clone(), message, help: None, fix });
            }
        }
    }
    // What is found in a declaration goes with it. One that a comment allows stays, and so does that.
    let gone = merged(&found.iter().filter(|f| f.rule == "unused-declaration").flat_map(changes).collect::<Edits>());
    found.retain(|f| f.rule == "unused-declaration" || !inside(f, &gone));
    found.sort_by_key(|f| (f.at.start, f.at.end));
}
