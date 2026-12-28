//! Completion and help with arguments, in a text that is being typed.
//!
//! What is before the cursor counts. To learn a type there, the declaration is cut off behind
//! the value in question and closed so that it parses ([`closed`]); the checker then looks at that.

use std::collections::HashMap;
use std::ops::Range;
use std::path::Path;
use std::rc::Rc;

use vow_core::builtins::{SPECIAL_EQ, SPECIAL_EQ_ELIM, SPECIAL_REFL, UNFOLD_SUFFIX};
use vow_kernel::Look;
use vow_syntax::{tree_text, Derived, Tok, Token, C_WORDS, DERIVE_WORDS, GOT};

use crate::names::{derived, Binder, Names, Role, SiteKind, UseKind};
use crate::outline::{self, range};
use crate::program::{FileView, Made, Target, View};
use crate::session::{one_line, written, Session, Stop, Stopped};

/// What a completion is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Variable,
    Field,
    Site(SiteKind),
    /// The first part of longer names.
    Module,
    /// A word of the language.
    Word,
}

#[derive(Clone, Debug)]
pub struct Completion {
    pub label: String,
    pub kind: Kind,
    pub detail: String,
    pub comment: String,
}

pub struct Completions {
    /// The bytes that a completion replaces: what is typed of it.
    pub range: Range<usize>,
    /// The best ones first.
    pub items: Vec<Completion>,
}

/// The call around a place.
pub struct Call {
    pub label: String,
    pub comment: String,
    /// The parameters, as bytes of `label`.
    pub parameters: Vec<Range<usize>>,
    /// The parameter that the place is in, from 0.
    pub active: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Open {
    Bracket,
    /// The value in a `$"..{x}.."`.
    Value,
    /// With how many arguments it needs behind the one that the place is in.
    Paren(usize),
    /// After `match`, before its arms.
    Match,
    /// The arms of a `match`.
    Arms(Arms),
    /// The branches of a `par let`, with `true` from the second one on.
    Par,
    If,
    Loop,
    /// `for x`, with `true` after its `in`.
    For,
    /// The first branch of an `if`.
    Then,
    Block,
    /// `provide`, with `true` when its last service is given.
    Provide,
    /// The operations that a `provide` gives.
    Given,
}

/// What is known of the arms of a `match`.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Arms {
    /// Whether the place is in a pattern.
    pattern: bool,
    /// Whether a pattern has a number or a string in it.
    literal: bool,
}

/// How many arguments the form has that `tokens` end with, when it is one that needs them all to parse.
fn special(tokens: &[Token]) -> Option<usize> {
    let word = |back: usize| match tokens.len().checked_sub(back).map(|i| &tokens[i].tok) {
        Some(Tok::Ident(w)) => Some(w.as_str()),
        _ => None,
    };
    let behind_dot = |back: usize| tokens.len().checked_sub(back).is_some_and(|i| tokens[i].tok == Tok::Dot);
    match word(1)? {
        SPECIAL_EQ if !behind_dot(2) => Some(3),
        SPECIAL_REFL if !behind_dot(2) => Some(2),
        w if behind_dot(2) && !behind_dot(4) => SPECIAL_EQ_ELIM.split_once('.').filter(|e| word(3) == Some(e.0) && w == e.1).map(|_| 6),
        _ => None,
    }
}

/// Whether what stands at `at` is the name of a parameter or a field that has no type yet.
fn names_parameter(names: &Names, at: usize) -> bool {
    let Some(item) = names.item_at(at).map(|i| &names.items[i]) else { return false };
    let mut open = Vec::new();
    let mut before = None;
    for (i, t) in names.tokens[item.rest..item.tokens.end].iter().enumerate().take_while(|(_, t)| range(t).start < at) {
        match t.tok {
            Tok::LParen | Tok::LBrace => open.push((i, &t.tok)),
            Tok::RParen | Tok::RBrace => {
                open.pop();
            }
            _ => {}
        }
        before = Some(&t.tok);
    }
    let list = match *open {
        [(0, Tok::LParen)] => true,
        [(_, Tok::LBrace), (_, Tok::LParen)] => {
            matches!(item.kind, outline::Kind::Type | outline::Kind::Service | outline::Kind::Interface)
        }
        _ => false,
    };
    list && matches!(before, Some(Tok::LParen | Tok::Comma | Tok::Ghost | Tok::Ref))
}

/// `text` up to `cut`, the end of a value in its last declaration, and then what is missing so that
/// this declaration parses. What follows is left out: nothing before it depends on it, but for the
/// other members of a group, which stay with their signatures. A `match` with a number or a string in a
/// pattern gets an arm for all others with `others`. It needs one, unless the arms with constructors
/// around those cover everything; then there must be none.
pub fn closed(text: &str, cut: usize, others: bool) -> String {
    let before = &text[..cut];
    let tokens = vow_syntax::tokens(before);
    let mut out = before.to_string();
    let Some(item) = outline::items(&tokens).pop() else { return out };
    // What is open, and whether a `let` has begun in it.
    let mut open: Vec<(Open, bool)> = Vec::new();
    // Whether the result type and the body have begun.
    let mut arrow = false;
    let body = outline::body(&tokens[item.rest..item.tokens.end]).is_some();
    for (i, t) in tokens[..item.tokens.end].iter().enumerate().skip(item.rest) {
        let outside = open.is_empty();
        if let Tok::Int(_) | Tok::Float(_) | Tok::Str(_) = t.tok {
            let around = open.iter_mut().rev().find_map(|o| if let Open::Arms(a) = &mut o.0 { Some(a) } else { None });
            around.into_iter().for_each(|a| a.literal |= a.pattern);
        }
        let top = open.last_mut();
        match t.tok {
            Tok::LParen => open.push((Open::Paren(special(&tokens[item.rest..i]).map_or(0, |n| n - 1)), false)),
            Tok::RParen => {
                if let Some(i) = open.iter().rposition(|o| matches!(o.0, Open::Paren(_))) {
                    open.truncate(i);
                }
            }
            Tok::Match => open.push((Open::Match, false)),
            Tok::If => open.push((Open::If, false)),
            Tok::Loop => open.push((Open::Loop, false)),
            Tok::LBracket => open.push((Open::Bracket, false)),
            Tok::RBracket => {
                if let Some(i) = open.iter().rposition(|o| o.0 == Open::Bracket) {
                    open.truncate(i);
                }
            }
            Tok::TextOpen(_) => open.push((Open::Value, false)),
            Tok::TextClose(_) => {
                if let Some(i) = open.iter().rposition(|o| o.0 == Open::Value) {
                    open.truncate(i);
                }
            }
            Tok::Ident(ref w) if w == "provide" && matches!(tokens[i + 1].tok, Tok::Ident(_)) => open.push((Open::Provide, false)),
            Tok::Ident(ref w) if w == "for" && tokens[i - 1].tok != Tok::Dot && matches!(tokens[i + 1].tok, Tok::Ident(_)) => {
                open.push((Open::For, false))
            }
            Tok::Ident(ref w) if w == "in" => {
                top.into_iter().filter(|o| o.0 == Open::For).for_each(|o| o.1 = true);
            }
            Tok::Assign | Tok::Comma if top.as_ref().is_some_and(|o| o.0 == Open::Provide) => {
                top.into_iter().for_each(|o| o.1 = t.tok == Tok::Assign);
            }
            Tok::Comma => match top {
                Some((Open::Paren(missing), _)) => *missing = missing.saturating_sub(1),
                Some((Open::Arms(arms), _)) => arms.pattern = true,
                Some((Open::Par, second)) => *second = true,
                _ => {}
            },
            Tok::FatArrow => {
                if let Some((Open::Arms(arms), _)) = top {
                    arms.pattern = false;
                }
            }
            Tok::LBrace => match open.last_mut() {
                Some(o) if o.0 == Open::Match => *o = (Open::Arms(Arms { pattern: true, literal: false }), false),
                Some(o) if o.0 == Open::Loop || (o.0 == Open::For && outline::ends_value(&tokens[i - 1].tok)) => *o = (Open::Block, false),
                Some(o) if o.0 == Open::If => *o = (Open::Then, false),
                Some(o) if *o == (Open::Provide, true) => *o = (Open::Block, false),
                Some(o) if o.0 == Open::Provide => {
                    o.1 = true;
                    open.push((Open::Given, false));
                }
                _ => open.push((Open::Block, false)),
            },
            Tok::RBrace => {
                open.pop();
            }
            Tok::Arrow if outside => arrow = true,
            // The result of a loop has begun.
            Tok::Arrow => match top {
                Some(o) if o.0 == Open::Loop => o.1 = true,
                _ => {}
            },
            Tok::Let if i > item.rest && matches!(&tokens[i - 1].tok, Tok::Ident(w) if w == "par") => open.push((Open::Par, false)),
            Tok::Semi if top.as_ref().is_some_and(|o| o.0 == Open::Par) => {
                open.pop();
            }
            Tok::Let | Tok::Semi => match top {
                Some(o) if matches!(o.0, Open::Block | Open::Then) => o.1 = t.tok == Tok::Let,
                _ => {}
            },
            _ => {}
        }
    }
    for (o, started) in open.into_iter().rev() {
        if let Open::Paren(missing) = o {
            out.push_str(&", ?".repeat(missing));
        }
        out.push_str(match (o, started) {
            (Open::Paren(_), _) => ")",
            (Open::Bracket, _) => "]",
            (Open::Value, _) => "}\"",
            (Open::Match, _) => " { _ => ? }",
            (Open::Arms(arms), _) if arms.literal && others => ", _ => ? }",
            (Open::Arms(_), _) => " }",
            (Open::Par, false) => ", other = ?; ?",
            (Open::Par, true) => "; ?",
            (Open::If, _) => " { ? } else { ? }",
            (Open::For, false) => " in 0..0 { }",
            (Open::For, true) => " { }",
            (Open::Loop, false) => " -> Unit { ? }",
            (Open::Loop, true) => " { ? }",
            (Open::Then, false) => " } else { ? }",
            (Open::Then, true) => "; ? } else { ? }",
            (Open::Block, false) => " }",
            (Open::Block, true) => "; ? }",
            (Open::Provide, true) => " { ? }",
            (Open::Provide, false) => " {} { ? }",
            (Open::Given, _) => " }",
        });
    }
    if matches!(item.kind, outline::Kind::Fn | outline::Kind::Proc) && !body {
        out.push_str(if arrow { " { ? }" } else { " -> Unit { ? }" });
    }
    if let Some(group) = item.group {
        let names = Names::of(text.into());
        for (i, other) in names.items.iter().enumerate() {
            if other.span.start >= cut && other.group.as_ref().is_some_and(|g| g.start == group.start) {
                let short = format!(" {} {{ ? }}", names.signature(i));
                if tree_text(&short).is_ok() {
                    out.push_str(&short);
                }
            }
        }
        out.push_str(" }");
    }
    out
}

impl Session {
    /// What the checker knows of the value at `at`. The text after it does not count.
    fn look_before(&mut self, path: &Path, text: &str, at: Range<usize>, stop: Stop) -> Result<Option<Look>, Stopped> {
        let [others, own] = [true, false].map(|others| Rc::<str>::from(closed(text, at.end, others)));
        let mut look = self.engine.look(path, &others, at.clone(), stop);
        if look.is_none() && own != others {
            look = self.engine.look(path, &own, at, stop);
        }
        if look.is_none() && stop() {
            return Err(Stopped);
        }
        Ok(look)
    }

    /// The data type of the value at `at`, by its full name.
    fn data_at(&mut self, path: &Path, text: &str, at: Range<usize>, step: Option<usize>, stop: Stop) -> Result<Option<String>, Stopped> {
        let look = self.look_before(path, text, at, stop)?;
        Ok(look.and_then(|l| step.map_or(l.types.last(), |s| l.types.get(s)).and_then(|t| t.data.clone())))
    }

    pub fn complete(&mut self, path: &Path, at: usize, stop: Stop) -> Result<Option<Completions>, Stopped> {
        let (Some(text), Some(view)) = (self.engine.text(path).cloned(), self.settled(path, false, stop)?) else { return Ok(None) };
        let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let start = text[..at].trim_end_matches(word).len();
        // What would a name be here?
        let marked: Rc<str> = format!("{}zz{}", &text[..start], text[at..].trim_start_matches(word)).into();
        let names = Names::of(marked);
        if let Some(clause) = names.clauses.iter().find(|c| c.inside.start <= start && start <= c.inside.end) {
            let owner = names.item_at(start).and_then(|i| names.items[i].name.as_ref()).map_or("", |n| &n.0);
            let left = DERIVE_WORDS.iter().filter(|w| clause.words.iter().all(|(there, _)| there != *w) && w.starts_with(&text[start..at]));
            let items = left.map(|w| {
                let functions: Vec<String> = derived(w).iter().filter(|f| f.1).map(|f| format!("{owner}.{}", f.0)).collect();
                Completion { label: w.to_string(), kind: Kind::Word, detail: functions.join(", "), comment: String::new() }
            });
            // `cli` for a `cli.derive` of another file.
            let mut items: Vec<Completion> = items.collect();
            for f in view.visible(view.root).filter(|f| *f != view.root) {
                let names = &view.files[f].names;
                for site in names.sites.iter().filter(|s| matches!(s.kind, SiteKind::Fn | SiteKind::Proc)) {
                    let Some(word) = site.name.strip_suffix(".derive").filter(|w| !w.contains('.') && w.starts_with(&text[start..at]))
                    else {
                        continue;
                    };
                    if clause.words.iter().all(|(there, _)| there != word) {
                        let comment = names.comment_above(names.items[site.item].span.start);
                        items.push(Completion { label: word.to_string(), kind: Kind::Word, detail: site.name.clone(), comment });
                    }
                }
            }
            return Ok(Some(Completions { range: start..at, items }));
        }
        let Some((u, part)) = names.use_at(start + 1) else { return Ok(None) };
        if names_parameter(&names, start) {
            return Ok(None);
        }
        let texts: HashMap<u32, Rc<[Derived]>> =
            view.files.iter().filter_map(|f| Some((f.file, self.engine.derived_before(path, f.file)?))).collect();
        let of = |f: &FileView| texts.get(&f.file).map_or(&[][..], |t| t);
        let written = |f: &FileView, data: &str| written(f.made.as_ref().map_or(of(f), Made::inner), data);
        let globals = |prefix: &str| globals(&view, prefix, u.at().start, &written);
        let mut items = match &u.kind {
            UseKind::Constructor if part == 0 => {
                let Some(m) = names.matches.iter().filter(|m| m.arms.contains(&start)).min_by_key(|m| m.arms.len()) else {
                    return Ok(None);
                };
                match self.data_at(path, &text, m.value.clone(), None, stop)? {
                    Some(data) => {
                        constructors(&view, &data).into_iter().filter(|(name, _)| !m.covered.contains(name)).map(|c| c.1).collect()
                    }
                    None => Vec::new(),
                }
            }
            UseKind::Constructor => Vec::new(),
            // There is one right name, and the signature shows it.
            UseKind::Argument { .. } => Vec::new(),
            // What the `provide` does not give yet.
            UseKind::Operation => {
                let around = |at: usize| names.given.iter().filter(|g| g.start <= at && at <= g.end).min_by_key(|g| g.len());
                let given = |c: &Completion| {
                    names.uses.iter().any(|o| {
                        o.kind == UseKind::Operation && around(o.at().start) == around(start) && o.path.rsplit('.').next() == Some(&c.label)
                    })
                };
                let service = &u.path[..u.path.rfind('.').map_or(0, |i| i + 1)];
                globals(service).into_iter().filter(|c| c.kind == Kind::Site(SiteKind::Operation) && !given(c)).collect()
            }
            UseKind::Field => {
                // The character before the dot belongs to the value. A comment can stand behind both.
                let dot = names.tokens.partition_point(|t| range(t).end <= start);
                let Some(end) = dot.checked_sub(2).map(|value| range(&names.tokens[value]).end) else { return Ok(None) };
                let from = text[..end].char_indices().next_back().map_or(0, |c| c.0);
                self.data_at(path, &text, from..end, None, stop)?.map(|d| fields(&view, &d)).unwrap_or_default()
            }
            // The fields that have no new value yet.
            UseKind::Changed { value, .. } => {
                let from = text[..*value].char_indices().next_back().map_or(0, |c| c.0);
                let given = |c: &Completion| {
                    let same = |k: &UseKind| matches!(k, UseKind::Changed { value: v, .. } if v == value);
                    names.uses.iter().any(|o| same(&o.kind) && o.at().start != start && o.path == c.label)
                };
                let data = self.data_at(path, &text, from..*value, None, stop)?;
                data.map(|d| fields(&view, &d)).unwrap_or_default().into_iter().filter(|c| !given(c)).collect()
            }
            UseKind::Path { variable } if part > 0 => {
                let prefix = &names.text[u.parts[0].start..u.parts[part].start];
                let prefix: String = prefix.chars().filter(|c| word(*c) || *c == '.').collect();
                let mut items = Vec::new();
                let constant = || view.constant(view.root, &prefix).is_some_and(|(n, _)| n == part);
                if variable.is_some() || constant() {
                    let base = u.parts[0].start..u.parts[part - 1].end;
                    let data = self.data_at(path, &text, base, Some(part - 1), stop)?;
                    items = data.map(|d| fields(&view, &d)).unwrap_or_default();
                }
                // Behind a variable a constant cannot be reached.
                items.extend(globals(&prefix).into_iter().filter(|g| variable.is_none() || g.kind != Kind::Site(SiteKind::Const)));
                // `c.int` and the others, in `extern "C"`.
                if names.item_at(start).is_some_and(|i| names.is_c(i)) {
                    items.extend(C_WORDS.iter().filter_map(|(word, meaning)| {
                        let label = word.strip_prefix(prefix.as_str())?.to_string();
                        Some(Completion { label, kind: Kind::Word, detail: meaning.to_string(), comment: String::new() })
                    }));
                }
                items
            }
            UseKind::Path { .. } => {
                let variables = names.variables_at(start).into_iter().map(|b| Completion {
                    label: b.name.clone(),
                    kind: Kind::Variable,
                    detail: String::new(),
                    comment: String::new(),
                });
                let mut items: Vec<Completion> = variables.collect();
                let globals = globals("");
                // A variable hides the global with its name, but not longer names.
                items.extend(
                    globals.into_iter().filter(|g| g.kind == Kind::Module || !names.variables_at(start).iter().any(|b| b.name == g.label)),
                );
                items
            }
        };
        if names.services.contains(&u.at()) {
            items.retain(|i| matches!(i.kind, Kind::Module | Kind::Site(SiteKind::Service)));
        }
        let typed = text[start..at].to_lowercase();
        items.retain(|i| i.label.to_lowercase().starts_with(&typed));
        Ok(Some(Completions { range: start..at, items }))
    }

    /// The innermost call whose arguments byte `at` is in.
    pub fn call(&mut self, path: &Path, at: usize, stop: Stop) -> Result<Option<Call>, Stopped> {
        let (Some(text), Some(view)) = (self.engine.text(path).cloned(), self.settled(path, true, stop)?) else { return Ok(None) };
        let names = view.root().names.clone();
        // The declaration can end before the space in front of `at`.
        let Some(item) = names.items.iter().rfind(|i| i.span.start <= at) else { return Ok(None) };
        let tokens = &names.tokens[item.tokens.clone()];
        // What is open: the token before the bracket, and the commas since.
        let mut open: Vec<(Option<usize>, usize)> = Vec::new();
        for (i, t) in tokens.iter().enumerate().take_while(|(_, t)| range(t).end <= at) {
            match t.tok {
                Tok::LParen => open.push((i.checked_sub(1).filter(|p| matches!(tokens[*p].tok, Tok::Ident(_))), 0)),
                Tok::LBrace => open.push((None, usize::MAX)),
                Tok::RParen | Tok::RBrace => {
                    open.pop();
                }
                Tok::Comma => {
                    if let Some(o) = open.last_mut() {
                        o.1 = o.1.saturating_add(1);
                    }
                }
                _ => {}
            }
        }
        let call = open.into_iter().rev().take_while(|o| o.1 != usize::MAX).find_map(|(callee, commas)| Some((callee?, commas)));
        let Some((callee, active)) = call else { return Ok(None) };
        let end = range(&tokens[callee]).end;
        let Some((u, _)) = names.use_at(end) else { return Ok(None) };
        let found = view.refers(view.root, u, None).into_iter().rfind(|r| r.at.end == end);
        let target = found.and_then(|f| f.targets.first().copied());
        if let Some(site) = target.and_then(|t| view.site(t)) {
            let file = target.map(|t| view.text_of(t)).unwrap_or_else(|| view.root());
            let item = &file.names.items[site.item];
            if let SiteKind::Derived { .. } = site.kind {
                let texts = if file.made.is_some() { None } else { self.engine.derived(path, file.file, &file.names.text, stop) };
                if texts.is_none() && file.made.is_none() && stop() {
                    return Err(Stopped);
                }
                let texts = file.made.as_ref().map(Made::inner).or(texts.as_deref());
                let all = written(texts.unwrap_or_default(), site.name.rsplit_once('.').map_or("", |n| n.0));
                let label = all.into_iter().find(|w| w.0 == site.name).map(|w| w.1);
                return Ok(label.map(|label| Call { parameters: parameters(&label), label, comment: String::new(), active }));
            }
            let label = one_line(&file.names.declaration(site));
            let comment = file.names.comment_above(item.span.start);
            return Ok(Some(Call { parameters: parameters(&label), label, comment, active }));
        }
        if let Some(ty) = view.primitive(&u.path) {
            let label = format!("{}: {ty}", u.path);
            return Ok(Some(Call { parameters: parameters(&label), label, comment: String::new(), active }));
        }
        // A variable: its type tells what it takes.
        let look = self.look_before(path, &text, u.at(), stop)?;
        let ty = look.and_then(|l| l.types.last().map(|t| t.text.clone()));
        Ok(ty.map(|t| Call { label: format!("{}: {t}", u.path), comment: String::new(), parameters: Vec::new(), active }))
    }
}

/// The parameters in the signature `label`.
fn parameters(label: &str) -> Vec<Range<usize>> {
    let tokens = vow_syntax::tokens(label);
    let Some(first) = tokens.iter().position(|t| t.tok == Tok::LParen) else { return Vec::new() };
    let mut out = Vec::new();
    let (mut depth, mut from) = (0usize, None);
    for t in &tokens[first + 1..] {
        let at = range(t);
        match t.tok {
            Tok::Comma | Tok::RParen if depth == 0 => {
                out.extend(from.take());
                if t.tok == Tok::RParen {
                    break;
                }
                continue;
            }
            Tok::LParen => depth += 1,
            Tok::RParen => depth -= 1,
            _ => {}
        }
        from = Some(from.map_or(at.start, |f: Range<usize>| f.start)..at.end);
    }
    out
}

/// What a file derives for a type: names and declarations.
type Written<'a> = &'a dyn Fn(&FileView, &str) -> Vec<(String, String)>;

/// The names under `prefix` that can be used in the root of `view`, before byte `at`. `written`
/// tells what a file derives for a type.
fn globals(view: &View, prefix: &str, at: usize, written: Written) -> Vec<Completion> {
    let mut out: Vec<Completion> = Vec::new();
    let mut modules = std::collections::BTreeSet::new();
    let mut known = std::collections::HashSet::new();
    for f in view.visible(view.root) {
        let names = &view.files[f].names;
        // What was made is there after its type.
        let host = view.files[f].made.as_ref().filter(|m| m.host == view.root);
        if host.is_some_and(|m| view.root().names.items[m.item].span.end > at) {
            continue;
        }
        for site in &names.sites {
            // What is declared further down cannot be used yet, but for a function in its own body,
            // and the members of a group.
            let item = &names.items[site.item];
            let own = item.span.contains(&at) && matches!(site.kind, SiteKind::Fn | SiteKind::Proc | SiteKind::Type);
            let own = own || item.group.as_ref().is_some_and(|g| g.contains(&at));
            if f == view.root && item.span.end > at && !own {
                continue;
            }
            let Some(rest) = site.name.strip_prefix(prefix) else { continue };
            if let Some((module, _)) = rest.split_once('.') {
                modules.insert(module.to_string());
            } else if let SiteKind::Derived { certain } = site.kind {
                let data = site.name.rsplit_once('.').map_or("", |n| n.0);
                let detail = written(&view.files[f], data).into_iter().find(|w| w.0 == site.name).map(|w| w.1);
                if (certain || detail.is_some()) && known.insert(rest.to_string()) {
                    out.push(Completion {
                        label: rest.to_string(),
                        kind: Kind::Site(site.kind),
                        detail: detail.unwrap_or_default(),
                        comment: String::new(),
                    });
                }
            } else if known.insert(rest.to_string()) {
                let signature = one_line(&names.declaration(site));
                let comment = if site.kind.is_member() { String::new() } else { names.comment_above(item.span.start) };
                out.push(Completion { label: rest.to_string(), kind: Kind::Site(site.kind), detail: signature, comment });
            }
        }
    }
    for (name, ty) in view.primitives.iter() {
        let Some(rest) = name.strip_prefix(prefix) else { continue };
        if let Some((module, _)) = rest.split_once('.') {
            modules.insert(module.to_string());
        } else if known.insert(rest.to_string()) {
            let kind = Kind::Site(if ty.starts_with("Type") { SiteKind::Type } else { SiteKind::Fn });
            out.push(Completion { label: rest.to_string(), kind, detail: format!("{name}: {ty}"), comment: String::new() });
        }
    }
    let printing = ["print", "print_line"].into_iter().filter(|n| prefix.is_empty() && view.printing(view.root, n).is_some());
    out.extend(printing.map(|n| Completion {
        label: n.to_string(),
        kind: Kind::Site(SiteKind::Proc),
        detail: format!("proc {n}(x) -> Unit"),
        comment: "Prints the text of `x`: a string, a number, a `Bool`, or a `T` with a `T.show`.".to_string(),
    }));
    // `f.` leads to `f.unfold`, the equation of a function with `decreases`.
    let unfolds = view.global(view.root, &format!("{}{UNFOLD_SUFFIX}", prefix.trim_end_matches('.')));
    if let Some(site) = unfolds.and_then(|t| view.site(t)).filter(|s| prefix.strip_suffix('.') == Some(&s.name)) {
        let file = unfolds.map(|t| view.text_of(t)).unwrap_or_else(|| view.root());
        if file.names.tokens[file.names.items[site.item].tokens.clone()].iter().any(|t| t.tok == Tok::Decreases) {
            let label = UNFOLD_SUFFIX.trim_start_matches('.').to_string();
            out.push(Completion {
                label,
                kind: Kind::Site(SiteKind::Fn),
                detail: format!("the equation of `{}`", site.name),
                comment: String::new(),
            });
        }
    }
    out.sort_by(|a, b| a.label.cmp(&b.label));
    // A type is also the first part of its constructors.
    let types: Vec<String> = out.iter().map(|o| o.label.clone()).collect();
    out.extend(modules.into_iter().filter(|m| !types.contains(m)).map(|label| Completion {
        label,
        kind: Kind::Module,
        detail: String::new(),
        comment: String::new(),
    }));
    out
}

/// The site of the type `data`, and its file.
fn data_site(view: &View, data: &str) -> Option<(usize, usize)> {
    view.files.iter().enumerate().find_map(|(f, v)| {
        let s = v.names.declared_index(data)?;
        (v.names.sites[s].kind == SiteKind::Type).then_some((f, s))
    })
}

/// The constructors of `data`: each name, and the pattern with its fields.
pub fn constructors(view: &View, data: &str) -> Vec<(String, Completion)> {
    if let Some((f, s)) = view.giver(data) {
        let names = &view.files[f].names;
        let results = names.results(names.sites[s].item);
        let fields: Vec<&str> = results.iter().map(|r| r.0).collect();
        let typed: Vec<String> = results.iter().map(|(name, ty)| format!("{name}: {ty}")).collect();
        let shown = |fields: String| format!("{GOT}({fields})");
        let kind = Kind::Site(SiteKind::Constructor);
        let got = Completion { label: shown(fields.join(", ")), kind, detail: shown(typed.join(", ")), comment: String::new() };
        return if results.is_empty() { Vec::new() } else { vec![(GOT.to_string(), got)] };
    }
    let Some((f, s)) = data_site(view, data) else { return Vec::new() };
    let names = &view.files[f].names;
    let item = names.sites[s].item;
    let sites = names.sites.iter().enumerate().filter(|(_, c)| c.kind == SiteKind::Constructor && c.item == item);
    let all = sites.map(|(i, c)| {
        let name = names.text[c.at.clone()].to_string();
        let fields = pattern_names(view, names, i);
        let label = if fields.is_empty() { name.clone() } else { format!("{name}({})", fields.join(", ")) };
        let detail = one_line(&names.text[c.whole.clone()]);
        (name, Completion { label, kind: Kind::Site(SiteKind::Constructor), detail, comment: String::new() })
    });
    all.collect()
}

/// The variables of a pattern for the constructor at the site `ctor` of `names`: the names of its fields, and a number after a name
/// that a pattern may not have there, since it is a constant (E0128) or a constructor of the type of the field (E2083).
fn pattern_names(view: &View, names: &Names, ctor: usize) -> Vec<String> {
    let fields: Vec<&Binder> = names.binders.iter().filter(|b| b.role == Role::Field(ctor)).collect();
    let refused = |b: &Binder, name: &str| {
        let is = |site: Option<(usize, usize)>, kind| site.is_some_and(|(f, s)| view.files[f].names.sites[s].kind == kind);
        let declared = |name: &str| view.files.iter().enumerate().find_map(|(f, v)| Some((f, v.names.declared_index(name)?)));
        let ty = names.typed(b.at.end);
        let data = ty.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.')).next().unwrap_or_default();
        // The constructor stands alone: what follows its name is no list of fields.
        let alone = |(f, s): (usize, usize)| view.files[f].names.sites[s].whole == view.files[f].names.sites[s].at;
        let ctor = declared(&format!("{data}.{name}"));
        is(declared(name), SiteKind::Const) || (is(ctor, SiteKind::Constructor) && ctor.is_some_and(alone))
    };
    let named = |b: &&Binder| {
        let free = |n: &String| !refused(b, n) && fields.iter().all(|o| o.name != *n);
        if refused(b, &b.name) {
            (1..).map(|i| format!("{}{i}", b.name)).find(free).unwrap_or_default()
        } else {
            b.name.clone()
        }
    };
    fields.iter().map(named).collect()
}

/// The fields of `data`, if it has one constructor.
fn fields(view: &View, data: &str) -> Vec<Completion> {
    if let Some((f, s)) = view.giver(data) {
        let names = &view.files[f].names;
        let shown = names.results(names.sites[s].item).into_iter().map(|(name, ty)| Completion {
            label: name.to_string(),
            kind: Kind::Field,
            detail: format!("{name}: {ty}"),
            comment: String::new(),
        });
        return shown.collect();
    }
    let Some((f, s)) = data_site(view, data) else { return Vec::new() };
    let names = &view.files[f].names;
    let item = names.sites[s].item;
    let sites: Vec<usize> =
        (0..names.sites.len()).filter(|c| names.sites[*c].kind == SiteKind::Constructor && names.sites[*c].item == item).collect();
    let [ctor] = sites.as_slice() else { return Vec::new() };
    let fields =
        (0..names.binders.len()).filter(|b| names.binders[*b].role == Role::Field(*ctor)).map(|b| (b, view.binder(Target::Binder(f, b))));
    let shown = fields.filter_map(|(_, b)| {
        let b = b?;
        // `name: T`, up to the end of its type.
        let end = names.binders.iter().filter(|o| o.role == b.role && o.at.start > b.at.start).map(|o| o.at.start).min();
        let ty = &names.text[b.at.start..end.unwrap_or(names.sites[*ctor].whole.end - 1)];
        let ty = one_line(ty);
        let ty = ty.trim_end_matches("ref").trim_end_matches("ghost").trim_end().trim_end_matches(',');
        Some(Completion { label: b.name.clone(), kind: Kind::Field, detail: ty.to_string(), comment: String::new() })
    });
    shown.collect()
}

#[cfg(test)]
mod tests {
    use super::{closed, parameters};

    #[test]
    fn what_is_open_is_closed() {
        let cases = [
            ("fn f(x: P) -> i64 { let a = g(1, x", "); ? }"),
            ("fn f(x: P) -> i64 { let a = 1; x", " }"),
            ("fn f(x: P) -> i64 { match x", " { _ => ? } }"),
            ("proc f(x: P) { for i", " in 0..0 { } }"),
            ("proc f(x: P) { for i in x", " { } }"),
            ("proc f(x: P) { for i in 0..3 with s: i64 = x", " { } }"),
            ("proc f(x: P) { for i in 0..3 { let y = x", "; ? } }"),
            ("proc f(x: P) { for i in { x", " } { } }"),
            ("proc f(x: P) { for i in 0..3 with s: P = { x", " } { } }"),
            ("fn f(x: P) -> i64 { if x.for in 0..3 { x", " } else { ? } }"),
            ("fn f(x: P) -> P { x with { a = 1, b = x", " } }"),
            ("fn f(x: P) -> i64 { match x { a(b) => b", " } }"),
            ("fn f(x: P) -> i64 { if x", " { ? } else { ? } }"),
            ("fn f(x: P) -> i64 { if c { let a = x", "; ? } else { ? } }"),
            ("fn f(x: P) -> i64 { if c { 1 } else { x", " } }"),
            ("proc f(x: P) -> i64 { loop (a: P = x", ") -> Unit { ? } }"),
            ("proc f(x: P) -> i64 { loop (a: P = x) -> i64 { a", " } }"),
            ("fn f(x: P, ghost h: Eq(Bool, x", ", ?)) -> Unit { ? }"),
            ("fn f(x: P, ghost h: Eq(Bool, x, true), i: Eq(x", ", ?, ?)) -> Unit { ? }"),
            ("fn f(x: P) -> i64 { match x { a => match y { b(c) => c", " } } }"),
            ("fn f(x: P) -> i64 { match x { 1 => x", ", _ => ? } }"),
            ("proc f(x: P) -> i64 { par let a = g(1), b = h(x", "); ? }"),
            ("fn a() -> i64 { 1 }\nfn f(x: P) -> Q(x", ") { ? }"),
            ("rec { proc a() -> i64 { 1 } proc f(x: P) -> i64 { x", " } }"),
            ("proc f(x: P) -> i64 needs S { provide A", " {} { ? } }"),
            ("proc f(x: P) -> i64 { provide A = m(1, x", ") { ? } }"),
            ("proc f(x: P) -> i64 { provide A { a(b) => x", " } { ? } }"),
            ("proc f(x: P) -> i64 { provide A = m, B { a() => { x", " } } { ? } }"),
            ("proc f(x: P) -> i64 { provide A = m(1), B { a() => 1 } { let c = x", "; ? } }"),
        ];
        for (text, end) in cases {
            let whole = closed(&format!("{text}.b + ("), text.len(), true);
            assert_eq!(whole, format!("{text}{end}"));
            assert!(vow_syntax::tree_text(&whole).is_ok(), "{whole}");
        }
        let all = "fn f(x: P) -> i64 { match x { 1 => 2, _ => x";
        assert_eq!(closed(all, all.len(), false), format!("{all} }} }}"));
    }

    #[test]
    fn the_rest_of_a_group_stays_with_its_signatures() {
        let text = "rec {\n  proc a(n: i64) -> i64 { let o = c(n); o.x\n  }\n  proc b(\n  export proc c(n: i64) -> P { a(n) }\n}\nfn d() -> i64 { 1 }";
        let whole = closed(text, text.find("o.x").unwrap_or_default() + 1, true);
        assert_eq!(whole, "rec {\n  proc a(n: i64) -> i64 { let o = c(n); o } export proc c(n: i64) -> P { ? } }");
        assert!(vow_syntax::tree_text(&whole).is_ok());
        let text = "rec {\n  fn a(n: i64) -> i64 decreases n { let o = c(n); o.x\n  }\n  fn c(n: i64) -> P decreases n { a(n) }\n}\nfn d() -> i64 { 1 }";
        let whole = closed(text, text.find("o.x").unwrap_or_default() + 1, true);
        assert_eq!(whole, "rec {\n  fn a(n: i64) -> i64 decreases n { let o = c(n); o } fn c(n: i64) -> P decreases n { ? } }");
        assert!(vow_syntax::tree_text(&whole).is_ok());
        // A measure can have braces of its own.
        let text = "rec {\n  fn a(n: i64) -> i64 decreases n { let o = c(n); o.x\n  }\n  fn c(n: i64) -> P decreases if n < 0 { 0 } else { n } { a(n) }\n}";
        let whole = closed(text, text.find("o.x").unwrap_or_default() + 1, true);
        let c = "fn c(n: i64) -> P decreases if n < 0 { 0 } else { n } { ? } }";
        assert_eq!(whole, format!("rec {{\n  fn a(n: i64) -> i64 decreases n {{ let o = c(n); o }} {c}"));
        assert!(vow_syntax::tree_text(&whole).is_ok());
    }

    #[test]
    fn a_measure_with_braces_is_not_the_body() {
        for (text, rest) in [
            ("fn f(p: P) -> i64 decreases if p.n < 0 { p", " } else { ? } { ? }"),
            ("fn f(p: P) -> i64 decreases if p.n < 0 { 0 } else { p", " } { ? }"),
            ("fn f(p: P) -> i64 decreases match p { P(a) => p", " } { ? }"),
            ("fn f(p: P) -> i64 decreases if p.n < 0 { 0 } else { p.n } { p", " }"),
        ] {
            let whole = closed(text, text.len(), false);
            assert_eq!(whole, format!("{text}{rest}"));
            assert!(vow_syntax::tree_text(&whole).is_ok(), "{whole}");
        }
    }

    #[test]
    fn the_parameters_of_a_signature() {
        let label = "fn f(a: i64, ghost h: Eq(Bool, a < 1, true)) -> (x: i64, y: i64) -> i64";
        let found: Vec<&str> = parameters(label).into_iter().map(|r| &label[r]).collect();
        assert_eq!(found, ["a: i64", "ghost h: Eq(Bool, a < 1, true)"]);
        assert!(parameters("fn f() -> i64").is_empty() && parameters("nil").is_empty());
    }
}
