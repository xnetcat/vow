//! What a program that checks can do without: names that nothing uses, conditions that are always
//! the same, copies that a borrow would save.
//!
//! A rule looks at the text and proposes a change ([`rules`]). Whether it is right is not decided here: the engine
//! checks the program with the change, and what does not check then is not reported. So a finding
//! does not depend on how clever a rule is, and a fix leaves a program that checks. That the changed program does the same
//! is for the rule to see to, and each says why.
//!
//! **Trials.** A change is tried in a copy of its declaration, which stands before the original under a name of its own and calls
//! itself where the original does. So the originals stay as they are and nothing that uses them is checked again, each change
//! has its own answer, and one pass over the file answers for all of them. What is found has to check together, too: first the changes of each
//! declaration, in a copy, and in the end all of them in the text itself.

use std::collections::{BTreeMap, HashSet, VecDeque};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use crate::edits::Edits;
use crate::engine::{Analysis, Engine};
use crate::names::{Names, UseKind};
use crate::outline;
use crate::session::{Session, Stop, Stopped};

mod rules;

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
}

struct Running {
    candidate: Candidate,
    answers: Vec<bool>,
    verdict: Option<Verdict>,
    /// How many fixes of the verdict did not check.
    refused: usize,
}

impl Running {
    /// The change to try, or `Err` with what was found.
    fn trial(&mut self) -> Result<Edits, Option<Box<Finding>>> {
        if self.verdict.is_none() {
            match (self.candidate.next)(&self.answers) {
                Next::Ask(edits) => return Ok(edits),
                Next::Nothing => return Err(None),
                Next::Found(v) => self.verdict = Some(v),
            }
        }
        match &self.verdict {
            Some(v) => match v.fixes.get(self.refused) {
                Some(fix) => Ok(fix.edits.clone()),
                None if v.certain => Err(None),
                None => Err(Some(Box::new(self.finding(None)))),
            },
            None => Err(None),
        }
    }

    fn finding(&self, fix: Option<Fix>) -> Finding {
        let (message, help) = self.verdict.as_ref().map(|v| (v.message.clone(), v.help.clone())).unwrap_or_default();
        Finding { rule: self.candidate.rule, at: self.candidate.at.clone(), message, help, fix }
    }

    /// Takes the answer to the last trial. A finding when that was a fix that checks.
    fn answer(&mut self, yes: bool) -> Option<Finding> {
        match &self.verdict {
            None => self.answers.push(yes),
            Some(v) if yes => return Some(self.finding(v.fixes.get(self.refused).cloned())),
            Some(_) => self.refused += 1,
        }
        None
    }
}

/// `text` with the changes, which do not overlap, but for those inside of a part that another one replaces.
pub fn apply(text: &str, edits: &[(std::ops::Range<usize>, String)]) -> String {
    // What another change removes needs none of its own.
    let within = |x: &Range<usize>, y: &Range<usize>| {
        y.start <= x.start && x.end <= y.end && x != y && !(x.is_empty() && (x.start == y.start || x.end == y.end))
    };
    let edits: Edits = edits.iter().filter(|(x, _)| !edits.iter().any(|(y, _)| within(x, y))).cloned().collect();
    let mut sorted: Vec<_> = edits.iter().collect();
    sorted.sort_by_key(|(r, _)| (r.start, r.end));
    let (mut out, mut done) = (String::with_capacity(text.len()), 0);
    for (r, new) in sorted {
        out.push_str(text.get(done..r.start).unwrap_or_default());
        out.push_str(new);
        done = r.end.max(done);
    }
    out.push_str(text.get(done..).unwrap_or_default());
    out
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
    units: Vec<Unit>,
    /// What the names of copies end with, and then a number. Without `_`, which would make them laws (LANGUAGE.md 8.1).
    suffix: String,
    stop: Stop<'s>,
    helpers: Option<&'s Helpers<'s>>,
}

/// Threads for the trials of a command that has the machine for itself.
pub struct Helpers<'h> {
    pub threads: usize,
    /// An engine for one of them.
    pub engine: &'h (dyn Fn() -> Engine + Sync),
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
    ) -> Trials<'s> {
        let mut suffix = "lint".to_string();
        while names.text.contains(&suffix) {
            suffix.push('x');
        }
        Trials { session, path, shown, text: names.text.clone(), units: units(names), suffix, stop, helpers }
    }

    /// Whether the whole file checks with `edits`.
    fn check(&mut self, edits: &Edits) -> Result<bool, Stopped> {
        Ok(self.set(&apply(&self.text, edits))?.diags.is_empty())
    }

    fn set(&mut self, text: &str) -> Result<Rc<Analysis>, Stopped> {
        self.session.engine.set_text(self.path, &self.shown, text.into());
        self.session.engine.complete(self.path, self.stop).ok_or(Stopped)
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
    fn answers(&mut self, asked: &[(usize, Edits)]) -> Result<Vec<bool>, Stopped> {
        let threads = self.helpers.map_or(1, |h| h.threads.min(asked.len() / FOR_A_THREAD).max(1));
        let Some(helpers) = self.helpers.filter(|_| threads > 1) else { return self.answers_here(asked) };
        let open: Vec<(PathBuf, String)> = {
            let engine = &self.session.engine;
            let others = engine.open_files().into_iter().filter(|p| p != self.path);
            others.filter_map(|p| Some((p.clone(), engine.text(&p)?.to_string()))).collect()
        };
        let (path, shown, text) = (self.path, &*self.shown, &*self.text);
        // Every so-manyth, for those next to each other are about the same declaration and take equally long.
        let part = |n: usize| asked.iter().skip(n).step_by(threads).cloned().collect::<Vec<_>>();
        let work = |n: usize| {
            let mut session = Session::new((helpers.engine)());
            for (p, text) in &open {
                session.engine.set_text(p, &p.to_string_lossy(), text.as_str().into());
            }
            let names = Names::of(text.into());
            Trials::new(&mut session, path, shown.to_string(), &names, &|| false, None).answers_here(&part(n))
        };
        let parts: Vec<Result<Vec<bool>, Stopped>> = std::thread::scope(|s| {
            let running: Vec<_> = (0..threads).map(|n| s.spawn(move || work(n))).collect();
            running.into_iter().map(|r| r.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).collect()
        });
        let parts = parts.into_iter().collect::<Result<Vec<_>, _>>()?;
        Ok((0..asked.len()).map(|i| parts[i % threads][i / threads]).collect())
    }

    fn answers_here(&mut self, asked: &[(usize, Edits)]) -> Result<Vec<bool>, Stopped> {
        let mut answers: Vec<Option<bool>> = vec![None; asked.len()];
        let copies: Vec<String> = asked.iter().enumerate().map(|(n, (unit, edits))| self.copy(*unit, edits, n)).collect();
        loop {
            // The copies that have no answer yet, each before its unit.
            let mut open: Vec<usize> = (0..asked.len()).filter(|n| answers[*n].is_none()).collect();
            if open.is_empty() {
                break;
            }
            open.sort_by_key(|n| asked[*n].0);
            let (mut text, mut done) = (String::new(), 0);
            let mut places = Vec::new();
            for n in &open {
                let start = self.units[asked[*n].0].at.start;
                text.push_str(&self.text[done..start]);
                done = start;
                places.push(text.len()..text.len() + copies[*n].len());
                text.push_str(&copies[*n]);
                text.push('\n');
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
            let before = answers.iter().flatten().count();
            for (i, n) in open.iter().enumerate() {
                if wrong.contains(&i) {
                    answers[*n] = Some(false);
                } else if right.contains(&i) && !unknown.contains(&i) {
                    answers[*n] = Some(true);
                }
            }
            if answers.iter().flatten().count() == before {
                break;
            }
        }
        Ok(answers.into_iter().map(|a| a == Some(true)).collect())
    }

    /// Asks about each of `candidates`. What is reported checks together, but for findings without a fix.
    fn run(&mut self, candidates: Vec<Asked>) -> Result<Vec<(bool, Finding)>, Stopped> {
        let mut found: Vec<(bool, Finding)> = Vec::new();
        let mut accepted: Edits = Vec::new();
        let mut running: Vec<(usize, Running)> = Vec::new();
        for (unit, candidate) in candidates {
            let mut one = Running { candidate, answers: Vec::new(), verdict: None, refused: 0 };
            if let Some(unit) = unit {
                running.push((unit, one));
                continue;
            }
            // What stands outside of declarations is about all of them, and so each goes alone.
            while let Ok(edits) = one.trial() {
                let yes = self.check(&[&accepted[..], &edits].concat())?;
                if let Some(finding) = one.answer(yes) {
                    accepted.extend(edits);
                    found.push((one.candidate.outward, finding));
                    break;
                }
            }
        }
        // By unit, in the order of the rules.
        let mut inside: BTreeMap<usize, Vec<(bool, Finding)>> = BTreeMap::new();
        while !running.is_empty() {
            let mut asked = Vec::new();
            let mut waiting = Vec::new();
            for (unit, mut one) in running {
                match one.trial() {
                    Ok(edits) => {
                        asked.push((unit, edits));
                        waiting.push((unit, one));
                    }
                    Err(finding) => found.extend(finding.map(|f| (one.candidate.outward, *f))),
                }
            }
            let answers = self.answers(&asked)?;
            running = Vec::new();
            for ((unit, mut one), yes) in waiting.into_iter().zip(answers) {
                match one.answer(yes) {
                    Some(finding) => inside.entry(unit).or_default().push((one.candidate.outward, finding)),
                    None => running.push((unit, one)),
                }
            }
        }
        let good = self.together(inside)?;
        let all: Edits = accepted.iter().cloned().chain(good.iter().flat_map(|(_, f)| changes(f))).collect();
        if all.is_empty() || self.check(&all)? {
            found.extend(good);
        } else {
            self.halves(good, &mut accepted, &mut found)?;
        }
        Ok(found)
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
        let all = |f: &[(bool, Finding)]| f.iter().flat_map(|(_, f)| changes(f)).collect::<Edits>();
        let answers = self.answers(&units.iter().map(|(u, f)| (*u, all(f))).collect::<Vec<_>>())?;
        let mut apart = Vec::new();
        for ((unit, findings), yes) in units.into_iter().zip(answers) {
            if yes {
                out.extend(findings);
            } else {
                apart.push((unit, Vec::new(), VecDeque::from(findings)));
            }
        }
        // Two of these are good alone and not together: one after the other.
        while !apart.is_empty() {
            let asked: Vec<(usize, Edits)> =
                apart.iter().map(|(u, good, next)| (*u, [all(good), all(&next.as_slices().0[..1])].concat())).collect();
            let answers = self.answers(&asked)?;
            for ((_, good, next), yes) in apart.iter_mut().zip(answers) {
                let one = next.pop_front();
                good.extend(one.filter(|_| yes));
            }
            for (_, good, _) in apart.iter_mut().filter(|a| a.2.is_empty()) {
                out.append(good);
            }
            apart.retain(|a| !a.2.is_empty());
        }
        Ok(out)
    }

    /// Those of `findings` with which the text itself checks. Another declaration may have needed what a change took away, for it sees the body of a `fn`.
    fn halves(&mut self, findings: Vec<(bool, Finding)>, accepted: &mut Edits, found: &mut Vec<(bool, Finding)>) -> Result<(), Stopped> {
        let edits: Edits = findings.iter().flat_map(|(_, f)| changes(f)).collect();
        if self.check(&[&accepted[..], &edits].concat())? {
            accepted.extend(edits);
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
    /// The texts stay as they are.
    pub fn lint(
        &mut self,
        files: &[PathBuf],
        rules: &HashSet<&'static str>,
        stop: Stop,
        helpers: Option<&Helpers>,
    ) -> Result<Vec<Vec<Finding>>, Refused> {
        let mut whole: Vec<rules::File> = Vec::new();
        for path in files {
            let analysis = self.engine.complete(path, stop).ok_or(Refused::Stopped)?;
            if !analysis.diags.is_empty() {
                return Err(Refused::Errors(analysis));
            }
            let Some(text) = self.engine.text(path).cloned() else { return Err(Refused::Stopped) };
            whole.push(rules::File { path: path.clone(), names: self.names(&text), analysis });
        }
        let env = files.first().and_then(|f| self.engine.checkers(f)).map(|c| c.env().clone());
        let mut out = Vec::new();
        for (n, file) in whole.iter().enumerate() {
            let shown = file.analysis.loaded.root().map(|f| f.path.clone()).unwrap_or_default();
            let text = file.names.text.clone();
            let mut trials = Trials::new(self, &file.path, shown, &file.names, stop, helpers);
            let place = |at: usize| trials.units.iter().position(|u| u.at.start <= at && at < u.at.end);
            let candidates = rules::candidates(&whole, n, env.as_ref(), rules);
            let candidates = candidates.into_iter().map(|c| (place(c.at.start).filter(|_| c.rule != "unused-import"), c)).collect();
            let found = trials.run(candidates).and_then(|found| trials.seen_outside(&whole, n, found));
            let unused = found.and_then(|mut found| {
                if rules.contains("unused-declaration") {
                    trials.unused(&whole, n, &mut found)?;
                }
                Ok(found)
            });
            // Whatever happened, the text is that of the caller again.
            self.engine.set_text(&file.path, &file.shown(), text);
            let mut found = unused?;
            settle(&file.names, &mut found, rules);
            out.push(found);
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

    fn others(&mut self, edits: &Edits, outside: &[&rules::File]) -> Result<bool, Stopped> {
        let text = apply(&self.text, edits);
        self.session.engine.set_text(self.path, &self.shown, text.as_str().into());
        for f in outside {
            if !self.session.engine.complete(&f.path, self.stop).ok_or(Stopped)?.diags.is_empty() {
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
        let checks = |t: &mut Self, e: &Edits| {
            let all: Edits = e.iter().cloned().chain(before.iter().flat_map(changes)).collect();
            Ok::<_, Stopped>(t.check(&all)? && t.others(&all, &outside)?)
        };
        let all: Edits = found.iter().flat_map(changes).collect();
        if found.is_empty() || checks(self, &all)? {
            before.append(&mut found);
            return Ok(());
        }
        // Something needs one of them without naming it, such as `auto` a law.
        let mut good: Edits = Vec::new();
        let mut out = Vec::new();
        for f in found.drain(..).rev() {
            let all = [&good[..], &changes(&f)].concat();
            if checks(self, &all)? {
                good = all;
                out.push(f);
            }
        }
        before.extend(out.into_iter().rev());
        Ok(())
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
                    Fix { title: "Remove the comment".into(), edits: vec![(start..line.end, String::new())] }
                });
                found.push(Finding { rule: "unused-allow", at: at.clone(), message, help: None, fix });
            }
        }
    }
    // What is found in a declaration goes with it. One that a comment allows stays, and so does that.
    let gone: Edits = found.iter().filter(|f| f.rule == "unused-declaration").flat_map(changes).collect();
    found.retain(|f| f.rule == "unused-declaration" || !inside(f, &gone));
    found.sort_by_key(|f| (f.at.start, f.at.end));
}
