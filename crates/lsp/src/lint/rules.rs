//! The rules: what each looks at, what it proposes, and why the changed program does the same.
//!
//! What a rule knows is why its fix is a good one. That the program does the same is decided for all of them by [`super::same`], for each declaration that
//! is left. It has to be so because:
//!
//! - `unused-import`: a name means one thing in all files, so what checks without the import has the same declarations;
//! - `unused-variable`: a new name for a parameter changes no term, and `_` for a variable leaves its value. The value only goes when it has no effect;
//! - `unused-field`: a name in a pattern becomes `_`, and the match is the same;
//! - `unused-declaration`: nothing that starts leads to it, and those that are left are the same;
//! - `no-effect`: the statement has no effect, and nothing sees its value;
//! - `constant-condition`: the branch that goes never runs, and the condition has no effect;
//! - `unneeded-fact`: nothing of a `ghost let` runs. A sum elsewhere can lose its proof with it and gets a test, which never fails;
//! - `needless-copy`: the copy has the value of the original, and to free it has no effect;
//! - `allocates-in-loop`: the value depends on nothing of the loop, and to make and to free it has no effect, also when no round runs;
//! - `could-be-fn`: the body is the same, calls no proc and ends;
//! - `unused-allow`: a comment.
//!
//! "No effect" means that no proc is called and that the value cannot end the program: it has no sum with a test, and calls no `fn` that comes to one. The other
//! rules have no fix.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::path::PathBuf;
use std::rc::Rc;

use vow_core::{Decl, FnKind, Mult, Span, Term};
use vow_kernel::Env;
use vow_syntax::comments::comments;
use vow_syntax::Tok;

use super::{whole_lines, Candidate, Finding, Fix, Next, Others, Verdict, NEVER_HERE, PARAMETER};
use crate::edits::Edits;
use crate::engine::Analysis;
use crate::found::{self, By, BESIDE};
use crate::names::{Names, Role, SiteKind, Use, UseKind};
use crate::outline::{self, range, Kind};

/// A file that is looked at, and what the checkers know of it.
pub struct File {
    pub path: PathBuf,
    pub names: Rc<Names>,
    pub analysis: Rc<Analysis>,
    /// Who else imports it.
    pub others: Others,
}

impl File {
    fn number(&self) -> Option<u32> {
        self.analysis.loaded.root().map(|f| f.file)
    }

    pub fn shown(&self) -> String {
        self.analysis.loaded.root().map(|f| f.path.clone()).unwrap_or_default()
    }

    /// Whether `other` is a part of its program.
    pub fn imports(&self, other: &File) -> bool {
        self.analysis.loaded.files.iter().skip(1).any(|f| Some(f.file) == other.number())
    }

    /// Its declarations as the kernel wrote them out.
    fn decls(&self) -> impl Iterator<Item = &Decl> {
        let own = self.analysis.stages.last().filter(|s| Some(s.report.file) == self.number());
        own.into_iter().flat_map(|s| &s.report.decls).filter_map(|c| c.elab.as_deref())
    }

    fn package(&self) -> Option<String> {
        self.number().and_then(|n| self.analysis.loaded.package(n))
    }

    /// Whether others may import it, and there is no package that would say who.
    pub fn is_open(&self) -> bool {
        self.package().is_none() && !self.names.items.iter().any(|i| i.name.as_ref().is_some_and(|n| n.0 == "main"))
    }

    /// Whether it is started, and so nothing that is only for others to import.
    pub fn is_program(&self) -> bool {
        self.names.items.iter().any(|i| {
            let name = i.name.as_ref().map_or("", |n| n.0.as_str());
            name == "main" || i.kind == Kind::Bench || (i.kind == Kind::Proc && name.starts_with("test."))
        })
    }
}

/// What can fail and says nothing about the data then: what was read is there, and nothing was written.
const HARMLESS: [&str; 5] = ["io.close_reader", "net.close_listener", "net.stop_listening", "net.set_no_delay", "net.set_at_once"];

/// A proof of this checks only where nothing ever runs.
const NEVER: &str = " ghost let _: Eq(Bool, true, false) = auto;";

fn never() -> Next {
    Next::Nothing
}

/// Something that is right when the change `fix` checks.
fn certain(message: String, title: &str, fix: Edits) -> Next {
    Next::Found(Verdict { message, help: None, fixes: vec![Fix::new(title, fix)], certain: true })
}

struct Rules<'f> {
    file: &'f File,
    names: &'f Names,
    text: &'f str,
    out: Vec<Candidate>,
}

/// Looks for the cases of one rule.
type Run<'r> = &'r dyn Fn(&mut Rules);

/// The bytes of `a + b`, `a` and `b`, and the sign.
type Sum = ([Range<usize>; 3], &'static str);

/// What the rules that need trials have to say about the file `own`.
pub fn candidates(files: &[File], own: usize, env: Option<&Env>, rules: &HashSet<&'static str>) -> Vec<Candidate> {
    let file = &files[own];
    let mut r = Rules { file, names: &file.names, text: &file.names.text, out: Vec::new() };
    let runs: [(&str, Run); 12] = [
        ("unused-import", &|r| r.unused_imports()),
        ("constant-condition", &|r| r.constant_conditions()),
        ("allocates-in-loop", &|r| r.allocates_in_loop()),
        ("needless-copy", &|r| r.needless_copies()),
        ("no-effect", &|r| r.no_effect()),
        ("ignored-failure", &|r| r.ignored_failures()),
        ("unneeded-fact", &|r| r.unneeded_facts()),
        ("unused-variable", &|r| r.unused_variables(false)),
        ("unused-field", &|r| r.unused_variables(true)),
        ("could-be-fn", &|r| r.could_be_fn()),
        ("may-wrap", &|r| r.may_wrap(env)),
        ("condition-may-wrap", &|r| r.conditions_that_wrap()),
    ];
    for (name, run) in runs {
        if rules.contains(name) {
            run(&mut r);
        }
    }
    r.out
}

impl Rules<'_> {
    fn add(&mut self, rule: &'static str, at: Range<usize>, next: impl Fn(&[bool]) -> Next + 'static) {
        self.out.push(Candidate { rule, at, next: Box::new(next), outward: false, places: None });
    }

    /// Whether `name` is there for other files, and may have to stay as it is.
    fn for_others(&self, name: &str) -> bool {
        !self.file.is_program() && self.file.package().is_none_or(|p| of_package(name, &p))
    }

    /// Whether `path` is a constant, or a field of one.
    fn constant(&self, path: &str) -> bool {
        let all = || self.file.analysis.stages.iter().flat_map(|s| &s.report.decls).filter_map(|c| c.elab.as_deref()).flat_map(Decl::fns);
        prefixes(path).any(|p| all().any(|f| f.constant && *f.name == *p))
    }

    fn part(&self, at: &Range<usize>) -> &str {
        self.text.get(at.clone()).unwrap_or_default()
    }

    /// The same without its comments, for a message and for whoever looks at what is written there.
    fn code(&self, at: &Range<usize>) -> Cow<'_, str> {
        without_comments(self.part(at))
    }

    /// The first token from `at`.
    fn next_token(&self, at: usize) -> Option<&vow_syntax::Token> {
        let tokens = &self.names.tokens;
        tokens.get(tokens.partition_point(|t| (t.span.start as usize) < at)).filter(|t| t.tok != Tok::Eof)
    }

    /// The bytes of a statement that goes: its lines, when it has them for itself.
    fn gone(&self, at: &Range<usize>) -> (Range<usize>, String) {
        let lines = whole_lines(self.text, at);
        if lines != *at {
            return (lines, String::new());
        }
        // Otherwise with the space before it.
        let start = self.text[..at.start].trim_end_matches([' ', '\t']).len();
        (start..at.end, String::new())
    }

    /// How often each variable is used.
    fn used(&self) -> HashSet<usize> {
        let of = |k: &UseKind| if let UseKind::Path { variable } = k { *variable } else { None };
        self.names.uses.iter().filter_map(|u| of(&u.kind)).collect()
    }

    /// The program is the same without an import when it checks without it: what a program does is in
    /// its declarations, and a name means one thing in all files.
    fn unused_imports(&mut self) {
        let loaded = &self.file.analysis.loaded;
        let program = self.file.is_program();
        for (path, at) in &self.names.imports {
            let library = path.starts_with("std/");
            // Others may import this one for what it imports.
            if !library && !program {
                continue;
            }
            // The first look is cheap: does the text have a name that the file declares?
            let end = path.strip_prefix("std/").unwrap_or(path).trim_start_matches("./").trim_start_matches("../").to_string();
            let named = loaded.files.iter().skip(1).filter(|f| f.path.replace('\\', "/").ends_with(&end));
            let declared: HashSet<String> = named.flat_map(|f| outline::names(&f.text)).collect();
            if self.names.uses.iter().any(|u| prefixes(&u.path).any(|p| declared.contains(p))) {
                continue;
            }
            // A comment between the two can have such a word or such a sign.
            let of = self.names.tokens.partition_point(|t| range(t).start < at.start);
            let start = self.names.tokens[..of].iter().rfind(|t| t.tok == Tok::Import).map_or(at.start, |t| range(t).start);
            let end = self.names.tokens[of..].iter().find(|t| t.tok == Tok::Semi).map_or(at.end, |t| range(t).end);
            let mut whole = whole_lines(self.text, &(start..end));
            // An import that stood alone leaves one empty line, not two.
            if self.names.imports.len() == 1 && self.text[..whole.start].trim().is_empty() && whole != (start..end) {
                whole.end += empty_line(&self.text[whole.end..]);
            }
            let (edits, message) = (vec![(whole, String::new())], format!("nothing here needs `{path}`"));
            let next = move |_: &[bool]| certain(message.clone(), "Remove the import", edits.clone());
            self.out.push(Candidate { rule: "unused-import", at: start..end, next: Box::new(next), outward: true, places: None });
        }
    }

    /// Where a proof of the impossible checks, nothing ever runs. The branch that is left is the value that the `if`
    /// had, and the condition itself can go when it calls no proc.
    fn constant_conditions(&mut self) {
        let ghostly = self.proofs();
        for i in &self.names.ifs {
            // A constant is there to be changed, and says itself what it is.
            let constant =
                |u: &Use| u.kind == UseKind::Path { variable: None } && i.condition.contains(&u.at().start) && self.constant(&u.path);
            if self.names.uses.iter().any(constant) {
                continue;
            }
            // In a proof a case can be there for the reader, and nothing of it runs.
            if ghostly.iter().any(|g| g.start <= i.whole.start && i.whole.end <= g.end) {
                continue;
            }
            let then: Edits = vec![(i.then.start + 1..i.then.start + 1, NEVER.into())];
            let other: Edits = match &i.other {
                None => vec![(i.then.end..i.then.end, format!(" else {{{NEVER} }}"))],
                Some(o) if self.text[o.start..].starts_with('{') => vec![(o.start + 1..o.start + 1, NEVER.into())],
                Some(o) => vec![(o.start..o.start, format!("{{{NEVER} ")), (o.end..o.end, " }".into())],
            };
            let shared = |edits: &Edits| edits.iter().map(|(at, new)| (at.clone(), new.replace(NEVER, NEVER_HERE))).collect::<Edits>();
            let places = [shared(&then), shared(&other)];
            let step = self.names.steps.iter().find(|s| s.value == i.whole);
            let keep = |branch: &Range<usize>| -> Edits {
                let text = self.part(branch);
                let Some(inner) = text.strip_prefix('{').and_then(|t| t.strip_suffix('}')) else {
                    return vec![(i.whole.clone(), text.to_string())];
                };
                let binds = |t: &&vow_syntax::Token| t.tok == Tok::Let && branch.contains(&(t.span.start as usize));
                let plain = !self.names.tokens.iter().any(|t| binds(&t)) && !inner.contains("provide") && !inner.contains("//");
                // In brackets, or as the whole of a value, it needs none of its own.
                let alone = {
                    let before = self.text[..i.whole.start].trim_end();
                    let after = self.text[i.whole.end..].trim_start();
                    let opens = before.ends_with(['(', ',', '{', ';'])
                        || (before.ends_with('=') && !before.ends_with("=="))
                        || before.ends_with("=>");
                    let simple = |c: char| c.is_alphanumeric() || c == '_' || c == '.';
                    (opens && after.starts_with([')', ',', '}', ';'])) || inner.trim().chars().all(simple)
                };
                let bare = match step {
                    // Behind the last one nothing sees its variables.
                    Some(s) => {
                        (s.last || (plain && (inner.trim_end().ends_with(';') || inner.trim().is_empty()))) && !inner.trim().is_empty()
                    }
                    None => plain && alone && !inner.contains(';'),
                };
                vec![(i.whole.clone(), if bare { inner.trim().to_string() } else { text.to_string() })]
            };
            // `else { }` is as good as none.
            let empty = |r: &Range<usize>| self.part(r).trim_matches(['{', '}']).trim().is_empty();
            let left = match (i.other.as_ref().filter(|o| !empty(o)), step) {
                (Some(o), _) => keep(o),
                (None, Some(s)) if !s.last => vec![self.gone(&s.whole)],
                (None, _) => vec![(i.whole.clone(), "{}".into())],
            };
            let right = keep(&i.then);
            let written = self.code(&i.condition);
            let pure: Edits = vec![(i.condition.clone(), format!("({{ ghost let _ = {written}; {written} }})"))];
            let condition = written.split_whitespace().collect::<Vec<_>>().join(" ");
            let whole = i.whole.clone();
            let found = move |always: bool| {
                let message = format!("`{condition}` is {}", if always { "always true here" } else { "never true here" });
                let title = if always { "Leave the first branch" } else { "Leave out the first branch" };
                let edits = if always { right.clone() } else { left.clone() };
                let fixes = vec![Fix { claim: Some((whole.clone(), always)), ..Fix::new(title, edits) }];
                Next::Found(Verdict { message, help: None, fixes, certain: false })
            };
            self.add("constant-condition", i.condition.clone(), move |answers| match answers {
                [] => Next::Ask(then.clone()),
                [_] => Next::Ask(other.clone()),
                [false, true] | [true, false] => Next::Ask(pure.clone()),
                [false, true, true] => found(true),
                [true, false, true] => found(false),
                // The whole `if` never runs, or its condition calls a proc.
                _ => never(),
            });
            self.out.last_mut().into_iter().for_each(|c| c.places = Some(places.clone()));
        }
    }

    /// The parts of the text that are proofs: functions whose result is a fact, and values of a `ghost let`.
    fn proofs(&self) -> Vec<Range<usize>> {
        let facts = self.file.decls().flat_map(Decl::fns).filter(|f| proves(&f.ret));
        let whole = facts.map(|f| f.span.start as usize..f.span.end as usize);
        whole.chain(self.names.lets.iter().filter(|l| l.ghost).map(|l| l.whole.clone())).collect()
    }

    /// Nothing of a `ghost let` runs, and what checks without it does not need it.
    fn unneeded_facts(&mut self) {
        let used = self.used();
        for l in self.names.lets.iter().filter(|l| l.ghost && l.binder.is_none_or(|b| !used.contains(&b))) {
            let edits: Edits = vec![self.gone(&l.whole)];
            self.add("unneeded-fact", l.whole.clone(), move |_| {
                certain("nothing needs this: everything checks without it".into(), "Remove it", edits.clone())
            });
        }
    }

    /// The change that makes the statement `at` with the value `value` a ghost one. It checks when the value has no
    /// effect: no proc is called, and nothing is used up.
    fn ghost(&self, at: &Range<usize>, value: &Range<usize>) -> Edits {
        vec![(at.clone(), format!("ghost let _ = {};", self.part(value)))]
    }

    fn no_effect(&mut self) {
        let lets = self.names.lets.iter().filter(|l| !l.ghost && l.binder.is_none()).map(|l| (&l.whole, &l.value));
        let steps = self.names.steps.iter().filter(|s| !s.last).map(|s| (&s.whole, &s.value));
        let all: Vec<_> = lets.chain(steps).map(|(w, v)| (w.clone(), v.clone())).collect();
        for (whole, value) in all {
            // These are made of statements, of which each has its own turn.
            let word = self.part(&value).split(|c: char| !c.is_alphanumeric()).next().unwrap_or_default();
            if ["loop", "for", "continue", "break", "provide", ""].contains(&word) {
                continue;
            }
            let (ghost, gone) = (self.ghost(&whole, &value), vec![self.gone(&whole)]);
            self.add("no-effect", value, move |answers| match answers {
                [] => Next::Ask(ghost.clone()),
                [true] => certain("this has no effect, and nothing uses its value".into(), "Remove it", gone.clone()),
                _ => never(),
            });
        }
    }

    /// A failure is what `?` passes on: a value of a type with `ok` or `some` and another constructor.
    fn ignored_failures(&mut self) {
        let mut types: HashMap<usize, String> = HashMap::new();
        for f in self.file.decls().flat_map(Decl::fns) {
            walk(&f.body, false, &mut |t, ghost| {
                if let (Term::Let { name, ty: Some(ty), val, .. }, false) = (t, ghost) {
                    if let (true, Some(head)) = (&**name == "_", head(ty)) {
                        types.insert(val.span().start as usize, head.to_string());
                    }
                }
            });
        }
        let data = |name: &str| {
            let all = self.file.analysis.stages.iter().flat_map(|s| &s.report.decls);
            all.map(|c| &*c.decl).chain(self.file.decls()).find_map(|d| match d {
                Decl::Data(d) if &*d.name == name => Some(d),
                _ => None,
            })
        };
        let mut found = Vec::new();
        for s in self.names.steps.iter().filter(|s| !s.last) {
            let Some(name) = types.get(&s.value.start) else { continue };
            if self.code(&s.value).split_once('(').is_some_and(|(f, _)| HARMLESS.contains(&f)) {
                continue;
            }
            let Some(d) = data(name) else { continue };
            let good = |c: &str| c == "ok" || c == "some";
            let failures: Vec<&str> = d.ctors.iter().map(|c| &*c.name).filter(|c| !good(c)).collect();
            if d.ctors.iter().any(|c| good(&c.name)) && !failures.is_empty() {
                found.push((s.value.clone(), failures.join("`, `"), name.clone()));
            }
        }
        for (value, failures, name) in found {
            self.add("ignored-failure", value, move |_| {
                let message = format!("this can be `{failures}` (`{name}`), and nothing looks at it");
                // Which of these is meant nobody knows: there is no fix.
                let help = Some("`e?;` passes it on, `match` handles it, and `let _ = e;` says that it does not matter".into());
                Next::Found(Verdict { message, help, fixes: Vec::new(), certain: false })
            });
        }
    }

    /// A name that nothing mentions can go, or be `_`. A `let` whose value has no effect goes with it.
    fn unused_variables(&mut self, fields: bool) {
        let used = self.used();
        let quiet = self.quiet();
        for (i, b) in self.names.binders.iter().enumerate() {
            if (b.role == Role::Pattern) != fields || used.contains(&i) || b.name.starts_with('_') || quiet.contains(&b.at.start) {
                continue;
            }
            let message = format!("nothing uses `{}`", b.name);
            let blank = Fix::new("Write `_`", vec![(b.at.clone(), "_".into())]);
            match b.role {
                Role::Variable if self.names.loops.iter().any(|l| l.each == Some(i)) => {
                    self.add("unused-variable", b.at.clone(), move |_| certain(message.clone(), "Write `_`", blank.edits.clone()));
                }
                Role::Variable => {
                    let Some(l) = self.names.lets.iter().find(|l| l.binder == Some(i)) else { continue };
                    if l.ghost {
                        continue;
                    }
                    let (ghost, gone) = (self.ghost(&l.whole, &l.value), vec![self.gone(&l.whole)]);
                    self.add("unused-variable", b.at.clone(), move |answers| match answers {
                        [] => Next::Ask(ghost.clone()),
                        [pure, ..] => {
                            let remove = pure.then(|| Fix::new("Remove it", gone.clone()));
                            let fixes = remove.into_iter().chain([blank.clone()]).collect();
                            Next::Found(Verdict { message: message.clone(), help: None, fixes, certain: false })
                        }
                    });
                }
                Role::Pattern => self.add("unused-field", b.at.clone(), move |_| {
                    Next::Found(Verdict { message: message.clone(), help: None, fixes: vec![blank.clone()], certain: false })
                }),
                Role::Proof => {
                    // With the `with` before it, and the space before that. A comment there ends with its line, which stays.
                    let tokens = &self.names.tokens[..self.names.tokens.partition_point(|t| range(t).end <= b.at.start)];
                    let from = match tokens {
                        [.., before, with] if with.tok == Tok::With => {
                            let (before, with) = (range(before).end, range(with).start);
                            if self.text[before..with].trim().is_empty() {
                                before
                            } else {
                                with
                            }
                        }
                        _ => b.at.start,
                    };
                    let edits: Edits = vec![(from..b.at.end, String::new())];
                    self.add("unused-variable", b.at.clone(), move |_| certain(message.clone(), "Remove it", edits.clone()));
                }
                Role::Parameter => {
                    let at = b.at.clone();
                    // Also where a call names it.
                    let of = self.names.item_at(at.start).and_then(|i| self.names.items[i].name.as_ref());
                    let named =
                        |u: &&Use| u.path == b.name && matches!(&u.kind, UseKind::Argument { of: f } if of.is_some_and(|n| n.0 == *f));
                    let calls = self.names.uses.iter().filter(named).map(|u| u.at().start);
                    // Another parameter, a variable or a function can have the name already.
                    let taken = |n: &str| {
                        self.names.binders.iter().any(|b| b.name == n)
                            || self.names.uses.iter().any(|u| u.path.split('.').next() == Some(n))
                            || self.names.sites.iter().any(|s| s.name.split('.').next() == Some(n))
                    };
                    let mut new = format!("_{}", b.name);
                    while taken(&new) {
                        new.insert(0, '_');
                    }
                    let written = b.at.len();
                    let edits: Edits = std::iter::once(at.start).chain(calls).map(|at| (at..at + written, new.clone())).collect();
                    let next = move |_: &[bool]| {
                        let fixes = vec![Fix::new(PARAMETER, edits.clone())];
                        Next::Found(Verdict { message: message.clone(), help: None, fixes, certain: false })
                    };
                    // A call in another file can name it.
                    self.out.push(Candidate { rule: "unused-variable", at, next: Box::new(next), outward: true, places: None });
                }
                // What C gives back has a name for the reader.
                Role::Field(_) | Role::Result(_) => {}
            }
        }
    }

    /// Where the names of variables stand that say something without being used: ghosts and facts, which `auto` uses, and
    /// the parameters of what has no body, of a type, and of a lambda or of a function for such a place, whose number is given.
    fn quiet(&self) -> HashSet<usize> {
        let mut quiet = HashSet::new();
        let mut parameters = HashSet::new();
        let mut ghosts: Vec<(Span, String)> = Vec::new();
        for f in self.file.decls().flat_map(Decl::fns) {
            for p in &f.params {
                if p.mult != Mult::Ghost && !proves(&p.ty) {
                    parameters.insert((f.span.start as usize, p.name.to_string()));
                }
            }
            walk(&f.body, false, &mut |t, _| {
                if let Term::Match { arms, .. } = t {
                    for a in arms {
                        for (name, _) in a.binders.iter().zip(&a.mults).filter(|(_, m)| **m == Mult::Ghost) {
                            ghosts.push((a.span, name.to_string()));
                        }
                    }
                }
            });
        }
        // The functions that are used as values: they have the parameters that somebody else asks for.
        let tokens = &self.names.tokens;
        let called = |end: usize| tokens.get(tokens.partition_point(|t| range(t).start < end)).is_some_and(|t| t.tok == Tok::LParen);
        let values: HashSet<&str> = self.names.uses.iter().filter(|u| !called(u.at().end)).map(|u| u.path.as_str()).collect();
        for b in &self.names.binders {
            let item = self.names.item_at(b.at.start).map(|i| &self.names.items[i]);
            let loud = match b.role {
                Role::Parameter => item.is_some_and(|i| {
                    let name = i.name.as_ref().map_or("", |n| n.0.as_str());
                    let own = parameters.contains(&(i.span.start, b.name.clone())) && b.scope.end >= i.span.end;
                    !self.for_others(name) && own && !values.contains(name) && !name.starts_with("test.")
                }),
                Role::Pattern => !ghosts.iter().any(|(s, n)| *n == b.name && s.start as usize <= b.at.start && b.at.start < s.end as usize),
                _ => true,
            };
            if !loud {
                quiet.insert(b.at.start);
            }
        }
        quiet
    }

    /// The calls that free the variable `binder` as statements: `Str.drop(b);`, `vec.free_all(b, f);`.
    fn frees(&self, binder: usize) -> Vec<&crate::names::Step> {
        let name = &self.names.binders[binder].name;
        let is_free = |s: &&crate::names::Step| {
            let text = self.code(&s.value);
            let Some((path, rest)) = text.split_once('(') else { return false };
            let word = path.rsplit('.').next().unwrap_or_default();
            let first = rest.trim_start();
            ["drop", "free", "free_all"].contains(&word)
                && path.contains('.')
                && first.strip_prefix(name.as_str()).is_some_and(|r| r.trim_start().starts_with([')', ',']))
                && self.names.uses.iter().any(|u| u.kind == UseKind::Path { variable: Some(binder) } && s.value.contains(&u.at().start))
        };
        self.names.steps.iter().filter(is_free).collect()
    }

    /// A value never changes, so what only looks at a copy sees the same in the original, as long as that is there: until
    /// it is used up, which the checker sees. Its name has to mean the same in all these places.
    fn needless_copies(&mut self) {
        for l in self.names.lets.iter().filter(|l| !l.ghost) {
            let Some(binder) = l.binder else { continue };
            let value = self.code(&l.value).to_string();
            let Some((path, rest)) = value.split_once('(') else { continue };
            if !path.ends_with(".clone") || !path.chars().all(|c| c.is_alphanumeric() || c == '.' || c == '_') {
                continue;
            }
            let end = rest.find([',', ')', '(']).unwrap_or(rest.len());
            let original = rest[..end].trim().to_string();
            // `x` or `x.field`, and not `f(x)`.
            let word = |c: char| c.is_alphanumeric() || c == '_' || c == '.';
            if original.is_empty() || !original.chars().all(word) || rest[end..].starts_with('(') {
                continue;
            }
            let root = original.split('.').next().unwrap_or_default();
            let meant = |at: usize| self.names.variables_at(at).into_iter().find(|b| b.name == root).map(|b| b.at.start);
            // Without one it is a constant, or the checkers find that it is no value.
            let first = meant(l.value.start);
            let frees: Vec<_> = self.frees(binder).into_iter().map(|s| s.whole.clone()).collect();
            let of = UseKind::Path { variable: Some(binder) };
            let uses: Vec<_> = self.names.uses.iter().filter(|u| u.kind == of).map(|u| u.parts[0].clone()).collect();
            let rest: Vec<_> = uses.into_iter().filter(|u| !frees.iter().any(|f| f.contains(&u.start))).collect();
            if frees.is_empty() || rest.iter().any(|u| meant(u.start) != first) {
                continue;
            }
            let mut edits: Edits = vec![self.gone(&l.whole)];
            edits.extend(frees.iter().map(|f| self.gone(f)));
            edits.extend(rest.into_iter().map(|u| (u, original.clone())));
            let ghost = vec![(l.whole.start..l.whole.start, format!("ghost let _ = {value}; "))];
            let message = format!("this copies `{original}` only to look at it: `{original}` itself does");
            self.add("needless-copy", l.value.clone(), move |answers| match answers {
                [] => Next::Ask(ghost.clone()),
                // A proc, such as one that counts who shares something.
                [false, ..] => never(),
                _ => certain(message.clone(), "Use the original", edits.clone()),
            });
        }
    }

    /// The block around `at` that runs in each round but the last: the body of the loop, or the only branch of the `if` at its end that
    /// goes on.
    fn each_round(&self, body: &Range<usize>, at: &Range<usize>) -> Range<usize> {
        let mut block = body.clone();
        let goes_on =
            |r: &Range<usize>| self.names.tokens.iter().filter(|t| t.tok == Tok::Continue && r.contains(&(t.span.start as usize))).count();
        while let Some(i) = self.names.ifs.iter().find(|i| {
            let end = self.next_token(i.whole.end).map(|t| t.span.end as usize);
            block.start < i.whole.start && end == Some(block.end)
        }) {
            let branches = std::iter::once(&i.then).chain(&i.other);
            let mut on = branches.filter(|b| goes_on(b) > 0);
            match (on.next(), on.next()) {
                (Some(b), None) if b.start < at.start && at.end < b.end => block = b.clone(),
                _ => break,
            }
        }
        block
    }

    /// A value that depends on nothing of the loop is the same in each round. One round has to have only borrowed it, for it is
    /// there again in the next; what frees it comes after the loop. Freeing has no effect of its own: a `proc` that has one is no `fn`,
    /// and then the program is not the same.
    fn allocates_in_loop(&mut self) {
        let mut found = Vec::new();
        for l in self.names.lets.iter().filter(|l| !l.ghost) {
            let Some(binder) = l.binder else { continue };
            let around = |r: &Range<usize>| r.start < l.whole.start && l.whole.end <= r.end;
            let Some(of) = self.names.loops.iter().filter(|o| around(&o.body)).min_by_key(|o| o.body.len()) else { continue };
            let block = self.each_round(&of.body, &l.whole);
            // Not in another branch, where it may be made in few rounds or none.
            let before =
                self.names.tokens.iter().filter(|t| block.start < t.span.start as usize && (t.span.start as usize) < l.whole.start);
            let depth = before.fold(0i64, |d, t| match t.tok {
                Tok::LBrace | Tok::LParen => d + 1,
                Tok::RBrace | Tok::RParen => d - 1,
                _ => d,
            });
            let frees: Vec<_> = self.frees(binder).into_iter().map(|s| (s.whole.clone(), s.value.clone())).collect();
            let inside = |at: usize| l.value.contains(&at);
            let varies = self.names.uses.iter().filter(|u| inside(u.at().start)).any(|u| match u.kind {
                UseKind::Path { variable: Some(v) } => self.names.binders[v].at.start >= of.inside.start,
                _ => false,
            });
            let Some((_, free)) = frees.first() else { continue };
            if depth != 0 || varies || frees.iter().any(|(w, _)| !of.body.contains(&w.start)) {
                continue;
            }
            let (free, made) = (self.part(free).to_string(), self.part(&l.whole).to_string());
            let step = self.names.steps.iter().find(|s| s.value == of.whole);
            let outer = self.names.lets.iter().find(|o| !o.ghost && o.value == of.whole);
            let (start, mut edits): (usize, Edits) = match (step, outer) {
                (Some(s), _) if s.last => {
                    let mut name = "result".to_string();
                    while self.text.contains(&name) {
                        name.push('_');
                    }
                    let rest = format!(";\n{free};\n{name}");
                    (
                        s.whole.start,
                        vec![(s.whole.start..s.whole.start, format!("{made}\nlet {name} = ")), (s.whole.end..s.whole.end, rest)],
                    )
                }
                (Some(s), _) => (
                    s.whole.start,
                    vec![(s.whole.start..s.whole.start, format!("{made}\n")), (s.whole.end..s.whole.end, format!("\n{free};"))],
                ),
                (_, Some(o)) => (
                    o.whole.start,
                    vec![(o.whole.start..o.whole.start, format!("{made}\n")), (o.whole.end..o.whole.end, format!("\n{free};"))],
                ),
                _ => continue,
            };
            // A name between the two that hides one of the value.
            let roots = self.names.uses.iter().filter(|u| inside(u.at().start));
            let same = |at: usize, name: &str| self.names.variables_at(at).into_iter().find(|b| b.name == name).map(|b| b.at.start);
            let first = |p: &str| p.split('.').next().unwrap_or_default().to_string();
            if roots.map(|u| first(&u.path)).any(|n| same(start, &n) != same(l.whole.start, &n)) {
                continue;
            }
            // From its new place it is seen by more: the start values of the loop, what a round does before it, and what follows. The same
            // name means another variable there, or a declaration.
            let name = &self.names.binders[binder].name;
            let end = self.names.item_at(start).map_or(self.text.len(), |i| self.names.items[i].span.end);
            let seen = self.names.uses.iter().filter(|u| start <= u.at().start && u.at().start < end && first(&u.path) == *name);
            let own = UseKind::Path { variable: Some(binder) };
            if seen.into_iter().any(|u| u.kind != own && !matches!(u.kind, UseKind::Field | UseKind::Argument { .. })) {
                continue;
            }
            edits.push(self.gone(&l.whole));
            edits.extend(frees.iter().map(|(w, _)| self.gone(w)));
            let ghost: Edits = vec![(l.whole.start..l.whole.start, format!("ghost let _ = {}; ", self.part(&l.value)))];
            let message = format!("each round makes `{}` anew, always the same", self.names.binders[binder].name);
            found.push((l.value.clone(), message, ghost, edits));
        }
        for (at, message, ghost, edits) in found {
            self.add("allocates-in-loop", at, move |answers| match answers {
                [] => Next::Ask(ghost.clone()),
                [false, ..] => never(),
                _ => certain(message.clone(), "Make it once, before the loop", edits.clone()),
            });
        }
    }

    /// The body of a `fn` calls no proc and ends, so what checks as one has no effect as a `proc` either, and gives the same.
    fn could_be_fn(&mut self) {
        let mut found = Vec::new();
        for i in self.names.items.iter().filter(|i| i.kind == Kind::Proc && i.group.is_none()) {
            let Some((name, at)) = &i.name else { continue };
            let signature = &self.names.tokens[i.tokens.clone()];
            let Some(word) = signature.iter().find(|t| t.tok == Tok::Proc) else { continue };
            // One without a result is there for an effect, or for a place that asks for a proc.
            let result = self.names.items.iter().position(|o| o.span == i.span).map(|n| self.names.signature(n));
            let returns = result.is_some_and(|s| s.contains("->") && !s.trim_end().ends_with("-> Unit"));
            if name == "main" || name.starts_with("test.") || !returns || self.for_others(name) {
                continue;
            }
            found.push((name.clone(), at.clone(), range(word)));
        }
        for (name, at, word) in found {
            let edits: Edits = vec![(word, "fn".into())];
            let next = move |_: &[bool]| {
                let message = format!("`{name}` does nothing that a `fn` cannot; as one it can also be used in conditions and proofs");
                certain(message, "Make it a `fn`", edits.clone())
            };
            self.out.push(Candidate { rule: "could-be-fn", at, next: Box::new(next), outward: true, places: None });
        }
    }

    /// `a + b` as it is written, if `t` is one: where it, `a` and `b` are, and the operator.
    fn sum(&self, t: &Term) -> Option<Sum> {
        let Term::App { fun, arg: b, span } = t else { return None };
        let Term::App { fun, arg: a, .. } = &**fun else { return None };
        let Term::Global { name, .. } = &**fun else { return None };
        let sign = match &**name {
            "i64.add" | "i64.add_or_stop" => "+",
            "i64.sub" | "i64.sub_or_stop" => "-",
            "i64.mul" | "i64.mul_or_stop" => "*",
            _ => return None,
        };
        let bytes = |s: Span| s.start as usize..s.end as usize;
        let (at, a, b) = (bytes(*span), bytes(a.span()), bytes(b.span()));
        // Written like that, and not what something short stands for.
        let written = at.start == a.start && at.end == b.end && a.end < b.start;
        (written && a.end <= b.start && self.code(&(a.end..b.start)).trim() == sign).then_some(([at, a, b], sign))
    }

    /// In a condition `+` wraps around, whatever holds for the program. Values from outside meet the condition of a type (`T.check`,
    /// `from_json`), so each sum in one has to fit where all of the condition holds. `auto` is asked in a function behind the type.
    fn conditions_that_wrap(&mut self) {
        let mut found: Vec<(Sum, usize, String)> = Vec::new();
        for d in self.file.decls() {
            let Decl::Data(d) = d else { continue };
            let text = |t: &Term| self.code(&(t.span().start as usize..t.span().end as usize)).to_string();
            let params: Vec<String> = d.params.iter().map(|p| format!("{}: {}", p.name, text(&p.ty))).collect();
            let end = d.span.end as usize;
            // `type T = i64 where ..;` ends before its semicolon.
            let end = self.next_token(end).filter(|t| t.tok == Tok::Semi).map_or(end, |t| t.span.end as usize);
            for c in &d.ctors {
                let (conditions, values): (Vec<_>, Vec<_>) = c.fields.iter().partition(|f| f.mult == Mult::Ghost && proves(&f.ty));
                let values = values.iter().map(|f| format!("ghost {}: {}", f.name, text(&f.ty)));
                let given = params.iter().cloned().chain(values).collect::<Vec<_>>().join(", ");
                let holds = conditions.iter().map(|f| text(&f.ty)).collect::<Vec<_>>().join(", ");
                for f in &conditions {
                    let Term::Eq { lhs, .. } = &*f.ty else { continue };
                    walk(lhs, true, &mut |t, _| {
                        found.extend(
                            self.sum(t).map(|s| {
                                (s, end, format!("\nfn {}.fits({given}) -> Eq(Bool, FACT, true) where {holds} {{ auto }}", d.name))
                            }),
                        );
                    });
                }
            }
        }
        found.sort_by_key(|f| (f.0 .0[0].start, f.0 .0[0].end));
        found.dedup_by_key(|f| f.0 .0[0].clone());
        for (([at, a, b], sign), end, function) in found {
            let (a, b) = (self.code(&a), self.code(&b));
            let name = named(sign);
            let asks = |fact: &str| vec![(end..end, function.replace("FACT", fact))];
            // What has variables of its own cannot be said behind the type.
            let (plain, fits) =
                (asks(&format!("i64.eq(({a}) {sign} ({b}), ({a}) {sign} ({b}))")), asks(&format!("i64.{name}_fits({a}, {b})")));
            let shown = self.code(&at).split_whitespace().collect::<Vec<_>>().join(" ");
            self.add("condition-may-wrap", at, move |answers| match answers {
                [] => Next::Ask(plain.clone()),
                [true] => Next::Ask(fits.clone()),
                [false, ..] | [_, true, ..] => never(),
                _ => Next::Found(Verdict {
                    message: format!("`{shown}` wraps around for some values, and the condition can hold for them"),
                    help: Some("bound each number first, as in `a in 0..=1000 && b in 0..=1000 && a + b <= 1000`".into()),
                    fixes: Vec::new(),
                    certain: false,
                }),
            });
        }
    }

    /// Of a sum, a difference and a product at run time whether `auto` can show that it fits. Such a one ends the program, or wraps
    /// around with `overflow wrap`.
    fn may_wrap(&mut self, env: Option<&Env>) {
        let mut found: Vec<Sum> = Vec::new();
        let mults = Mults { env, known: std::cell::RefCell::default() };
        for f in self.file.decls().flat_map(Decl::fns).filter(|f| !proves(&f.ret)) {
            walk_run(&f.body, &mults, &mut |t| found.extend(self.sum(t)));
        }
        found.sort_by_key(|f| (f.0[0].start, f.0[0].end));
        found.dedup_by_key(|f| f.0[0].clone());
        for ([at, a, b], sign) in found {
            let (x, y, whole) = (self.code(&a), self.code(&b), self.code(&at).to_string());
            let fits = format!("Eq(Bool, i64.{}_fits({x}, {y}), true)", named(sign));
            // The fact stands where the sum does, so that it sees the same.
            let place = |fact: &str| vec![(at.clone(), format!("({{ ghost let _: {fact} = auto; {whole} }})"))];
            let (plain, bounded) = (place("0 <= 0"), place(&fits));
            let shown = whole.split_whitespace().collect::<Vec<_>>().join(" ");
            self.add("may-wrap", at.clone(), move |answers| match answers {
                [] => Next::Ask(plain.clone()),
                // Its operands call a proc, or it stands where no block can.
                [false, ..] => never(),
                [true] => Next::Ask(bounded.clone()),
                [_, true, ..] => never(),
                _ => Next::Found(Verdict {
                    message: format!("`{shown}` may not fit into an `i64`: nothing here says how large it can be"),
                    help: Some("a condition on the parameters (`where`), or a test before it, says that".into()),
                    fixes: Vec::new(),
                    certain: false,
                }),
            });
        }
    }
}

/// The middle of the names `i64.add_fits` and so on.
fn named(sign: &str) -> &'static str {
    match sign {
        "+" => "add",
        "-" => "sub",
        _ => "mul",
    }
}

/// `a.b.c`, `a.b` and `a`.
fn prefixes(path: &str) -> impl Iterator<Item = &str> {
    std::iter::successors(Some(path), |p| p.rsplit_once('.').map(|(front, _)| front))
}

/// Whether `name` belongs to what the package `p` has for others.
fn of_package(name: &str, p: &str) -> bool {
    name == p || name.strip_prefix(p).is_some_and(|r| r.starts_with('.'))
}

/// The name in front of the arguments.
fn head(t: &Term) -> Option<&str> {
    match t {
        Term::Global { name, .. } => Some(name),
        Term::App { fun, .. } => head(fun),
        _ => None,
    }
}

/// Whether a value of the type `t` is a proof, as far as one sees: an equation, or a function that gives one.
pub fn proves(t: &Term) -> bool {
    match t {
        Term::Eq { .. } => true,
        Term::Pi { cod, .. } => proves(cod),
        _ => head(t) == Some("Eq"),
    }
}

/// Calls `f` for every term in `t`, and says whether it is a proof or a type.
fn walk(t: &Term, ghost: bool, f: &mut dyn FnMut(&Term, bool)) {
    f(t, ghost);
    match t {
        Term::Pi { dom, cod, .. } => {
            walk(dom, true, f);
            walk(cod, true, f);
        }
        Term::Lam { dom, body, .. } => {
            walk(dom, true, f);
            walk(body, ghost, f);
        }
        Term::App { fun, arg, .. } => {
            walk(fun, ghost, f);
            walk(arg, ghost, f);
        }
        Term::Let { mult, ty, val, body, .. } => {
            if let Some(ty) = ty {
                walk(ty, true, f);
            }
            walk(val, ghost || *mult == Mult::Ghost, f);
            walk(body, ghost, f);
        }
        Term::EqElim { proof, base, .. } => {
            walk(proof, true, f);
            walk(base, ghost, f);
        }
        Term::Match { scrut, arms, .. } => {
            walk(scrut, ghost, f);
            for a in arms {
                walk(&a.body, ghost, f);
            }
        }
        Term::Loop { vars, body, .. } => {
            for v in vars {
                walk(&v.init, ghost || v.mult == Mult::Ghost, f);
            }
            walk(body, ghost, f);
        }
        Term::Continue { args, .. } => {
            for a in args {
                walk(a, ghost, f);
            }
        }
        Term::Break { value, .. } => walk(value, ghost, f),
        _ => {}
    }
}

/// Which parameters of a global are ghosts.
struct Mults<'e> {
    env: Option<&'e Env>,
    known: std::cell::RefCell<HashMap<String, Rc<Vec<bool>>>>,
}

impl Mults<'_> {
    fn of(&self, name: &str) -> Rc<Vec<bool>> {
        if let Some(k) = self.known.borrow().get(name) {
            return k.clone();
        }
        let mut ghosts = Vec::new();
        let mut ty = self.env.and_then(|e| e.global_type(name));
        while let Some(Term::Pi { mult, cod, .. }) = ty.as_deref() {
            ghosts.push(*mult == Mult::Ghost);
            let next = cod.clone();
            ty = Some(next);
        }
        let ghosts = Rc::new(ghosts);
        self.known.borrow_mut().insert(name.to_string(), ghosts.clone());
        ghosts
    }
}

/// Calls `f` for every term in `t` that runs, as far as names tell which arguments are ghosts.
fn walk_run(t: &Term, mults: &Mults, f: &mut dyn FnMut(&Term)) {
    f(t);
    match t {
        Term::Lam { body, .. } => walk_run(body, mults, f),
        Term::App { .. } => {
            let (mut args, mut at) = (Vec::new(), t);
            while let Term::App { fun, arg, .. } = at {
                args.push(arg);
                at = fun;
            }
            args.reverse();
            let ghosts = if let Term::Global { name, .. } = at { mults.of(name) } else { Rc::default() };
            walk_run(at, mults, f);
            for (i, a) in args.into_iter().enumerate() {
                if !ghosts.get(i).copied().unwrap_or(false) {
                    walk_run(a, mults, f);
                }
            }
        }
        Term::Let { mult, val, body, .. } => {
            if *mult != Mult::Ghost {
                walk_run(val, mults, f);
            }
            walk_run(body, mults, f);
        }
        Term::EqElim { base, .. } => walk_run(base, mults, f),
        Term::Match { scrut, arms, .. } => {
            walk_run(scrut, mults, f);
            for a in arms {
                walk_run(&a.body, mults, f);
            }
        }
        Term::Loop { vars, body, .. } => {
            for v in vars.iter().filter(|v| v.mult != Mult::Ghost) {
                walk_run(&v.init, mults, f);
            }
            walk_run(body, mults, f);
        }
        Term::Continue { args, .. } => {
            for a in args {
                walk_run(a, mults, f);
            }
        }
        Term::Break { value, .. } => walk_run(value, mults, f),
        _ => {}
    }
}

/// The declarations of the program `own` that nothing leads to from what starts: `main`, tests, benches, exports, and
/// what a package has for others. What only proves something is there for its own sake.
pub fn unused_declarations(files: &[File], own: usize) -> Vec<Finding> {
    let file = &files[own];
    if !file.is_program() {
        return Vec::new();
    }
    let names = &file.names;
    let package = file.package().filter(|p| !p.is_empty());
    let facts: HashSet<usize> =
        file.decls().flat_map(Decl::fns).filter(|f| f.kind == FnKind::Total && proves(&f.ret)).map(|f| f.span.start as usize).collect();
    // What each declaration is for, by the names of its parts.
    let mut owner: HashMap<&str, usize> = HashMap::new();
    for s in &names.sites {
        owner.entry(&s.name).or_insert(s.item);
    }
    let mut leads: Vec<HashSet<usize>> = vec![HashSet::new(); names.items.len()];
    for u in &names.uses {
        let Some(from) = names.item_at(u.at().start) else { continue };
        leads[from].extend(prefixes(&u.path).filter_map(|p| owner.get(p)).copied());
    }
    // A word in a pattern or after a dot says only the last part of the name.
    for u in names.uses.iter().filter(|u| u.kind != UseKind::Field) {
        let Some(from) = names.item_at(u.at().start) else { continue };
        for s in names.sites.iter().filter(|s| s.kind == SiteKind::Constructor) {
            if s.name.rsplit('.').next() == Some(&u.path) {
                leads[from].insert(s.item);
            }
        }
    }
    let importing = files.iter().enumerate().filter(|(i, f)| *i != own && f.imports(file)).map(|(_, f)| &f.names);
    let importing: Vec<&Rc<Names>> = importing.chain(file.others.files.iter().map(|(_, n)| n)).collect();
    let elsewhere: HashSet<&str> = importing.iter().flat_map(|n| n.uses.iter().flat_map(|u| prefixes(&u.path))).collect();
    // What is found by its name is in no text. The checkers would miss what they find like that, and nobody else would: the words of a
    // function for its message, and what `vow test` calls for the types of the parameters of a test.
    for s in &names.sites {
        for (words, _) in BESIDE.iter().filter(|(_, by)| *by == By::Message) {
            leads[s.item].extend(owner.get(format!("{}{words}", s.name).as_str()).copied());
        }
    }
    let mut asked: HashSet<String> = HashSet::new();
    for f in files.iter().enumerate().filter(|(i, f)| *i == own || f.imports(file)).flat_map(|(_, f)| f.decls()).flat_map(Decl::fns) {
        for p in f.params.iter().filter(|_| f.name.starts_with("test.")) {
            walk(&p.ty, true, &mut |t, _| {
                if let Term::Global { name, .. } = t {
                    asked.extend(found::for_tests(name));
                }
            });
        }
    }
    for n in file.others.files.iter().map(|(_, n)| n).filter(|n| vow_syntax::declares_tests(&n.text)) {
        asked.extend(n.uses.iter().flat_map(|u| found::for_tests(&u.path)));
    }
    let mut todo: Vec<usize> = asked.iter().filter_map(|n| owner.get(n.as_str()).copied()).collect();
    for (i, item) in names.items.iter().enumerate() {
        let name = item.name.as_ref().map_or("", |n| n.0.as_str());
        let public = package.as_ref().is_some_and(|p| of_package(name, p));
        let first = names.tokens.get(item.tokens.start).map(|t| &t.tok);
        let starts = name == "main" || name.starts_with("test.") || item.kind == Kind::Bench || first == Some(&Tok::Export);
        let kept =
            !matches!(item.kind, Kind::Fn | Kind::Proc | Kind::Type | Kind::Const) || item.group.is_some() || first == Some(&Tok::Extern);
        if public || starts || kept || name.is_empty() || facts.contains(&item.span.start) || elsewhere.contains(name) {
            todo.push(i);
        }
    }
    let mut reached: HashSet<usize> = todo.iter().copied().collect();
    let mut follow = |mut todo: Vec<usize>| {
        while let Some(i) = todo.pop() {
            todo.extend(leads[i].iter().copied().filter(|n| reached.insert(*n)));
        }
        reached.clone()
    };
    let used = follow(todo);
    // One that a comment allows stays, and what it uses is needed.
    let allowed = super::allowed(names);
    let allows = |at: usize| allowed.iter().any(|a| a.covers(at) && a.names.iter().any(|(n, _)| n == "unused-declaration"));
    let stays = |i: &usize| !used.contains(i) && names.items[*i].name.as_ref().is_some_and(|(_, at)| allows(at.start));
    let kept: Vec<usize> = (0..names.items.len()).filter(stays).collect();
    let needed = follow(kept.clone());
    let left: Vec<usize> = (0..names.items.len()).filter(|i| kept.contains(i) || !needed.contains(i)).collect();
    let removed: Vec<Range<usize>> = left.iter().map(|i| with_its_lines(names, &names.items[*i].span)).collect();
    let mut users: Vec<Vec<usize>> = vec![Vec::new(); names.items.len()];
    for l in &left {
        leads[*l].iter().for_each(|to| users[*to].push(*l));
    }
    let finding = |i: &usize| {
        let (name, at) = names.items[*i].name.clone()?;
        // What uses it is not used either, and does not check without it. A fix has to be good alone, too: an editor can make one.
        let (mut gone, mut todo) = (HashSet::from([*i]), vec![*i]);
        while let Some(n) = todo.pop() {
            todo.extend(users[n].iter().copied().filter(|u| gone.insert(*u)));
        }
        let parts: Vec<Range<usize>> = left.iter().zip(&removed).filter(|(l, _)| gone.contains(l)).map(|(_, r)| r.clone()).collect();
        let fix = Fix::removes(if parts.len() == 1 { "Remove it" } else { "Remove it and what only uses it" }, parts);
        Some(Finding { rule: "unused-declaration", at, message: format!("nothing uses `{name}`"), help: None, fix: Some(fix) })
    };
    left.iter().filter_map(finding).collect()
}

/// The bytes that go with the declaration at `span`: with the comment above it, the one behind it and the empty line below when it has its lines
/// for itself. Otherwise nobody knows whose these are, and it goes alone, with the space on one side.
fn with_its_lines(names: &Names, span: &Range<usize>) -> Range<usize> {
    let text = &*names.text;
    let line = |at: usize| text[..at].rfind('\n').map_or(0, |i| i + 1);
    let mut start = line(span.start);
    let mut end = text[span.end..].find('\n').map_or(text.len(), |i| span.end + i + 1);
    let behind = text[span.end..end].trim();
    if !text[start..span.start].trim().is_empty() {
        return text[..span.start].trim_end_matches([' ', '\t']).len()..span.end;
    }
    if !(behind.is_empty() || behind.starts_with("//")) {
        return span.start..end - text[span.end..end].trim_start().len();
    }
    // A text can have such a line, too, and ends above the declaration then.
    let code = |r: &Range<usize>| names.tokens.iter().any(|t| range(t).start < r.end && r.start < range(t).end);
    while start > 0 {
        let above = line(start - 1)..start;
        if !text[above.clone()].trim_start().starts_with("//") || code(&above) {
            break;
        }
        start = above.start;
    }
    end += empty_line(&text[end..]);
    start..end
}

/// `text` without its comments, each with the space before it and the end of its line. A word before it and one behind it stay two.
fn without_comments(text: &str) -> Cow<'_, str> {
    let all = if text.contains("//") { comments(text) } else { Vec::new() };
    if all.is_empty() {
        return text.into();
    }
    let (mut out, mut done) = (String::new(), 0);
    for c in all {
        out.push_str(&text[done..c.start]);
        out.truncate(out.trim_end().len());
        let rest = &text[c.end..];
        done = c.end + rest.find('\n').map_or(rest.len(), |n| n + 1);
        let word = |c: char| c.is_alphanumeric() || c == '_';
        if out.ends_with(word) && text[done..].starts_with(word) {
            out.push(' ');
        }
    }
    (out + &text[done..]).into()
}

/// The bytes of an empty line at the start of `text`.
fn empty_line(text: &str) -> usize {
    ["\n", "\r\n"].iter().find(|l| text.starts_with(**l)).map_or(0, |l| l.len())
}
