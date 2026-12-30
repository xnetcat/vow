//! Where a text writes in full what has a short form, and where it uses one (docs/LANGUAGE.md
//! 3.6 and 3.7): the changes that `vow fmt --light` and `vow expand` make. [`crate::implied`]
//! completes a declaration and calls this for every form that it meets.
//!
//! A change noted here is a proposal. Whoever makes it compares the core terms: what is written
//! here never decides what a program means.

use std::ops::Range;

use crate::ast::*;
use crate::by::Stands;
use crate::long;
use crate::short;
use crate::shorter;
use vow_core::builtins::{
    BOOL, FLOAT_PUSH, INDEXED, IO_PRINT_STR, REFINED, REFINED_VALUE, SPECIAL_EQ, STD_APPEND, STD_EQ_BOOL, STD_PRINT, STD_PUSH_I64,
    STD_SHOW_BOOL, STR_CONCAT,
};
use vow_core::rewrite::{Change, Piece, Slot};
use vow_core::Span;

/// Which changes of a text to look for.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Wanted {
    #[default]
    Nothing,
    /// Long forms that have a short one: conditions, `where`, `a[i]`, `for`, `with`, texts, `print` and
    /// procs without a result.
    Forms,
    /// First arguments that follow from the others.
    Arguments,
    /// The types of a lambda's parameters.
    Parameters,
    /// Every short form, to be written in full.
    Full,
}

/// What is noted of a file.
#[derive(Default)]
pub(crate) struct Noted {
    pub wanted: Wanted,
    pub written: Vec<Span>,
    pub changes: Vec<Change>,
    /// The comments of the text, once something asks for them.
    pub comments: Option<Vec<Range<usize>>>,
}

impl Noted {
    /// To note things in the text `src`, which is the same each time.
    pub fn at<'a>(&'a mut self, src: &'a str) -> Notes<'a> {
        Notes {
            src,
            wanted: self.wanted,
            written: &mut self.written,
            changes: &mut self.changes,
            comments: &mut self.comments,
            item: Span::NONE,
            lines: Vec::new(),
            invented: Vec::new(),
        }
    }
}

pub(crate) struct Notes<'a> {
    pub src: &'a str,
    pub wanted: Wanted,
    /// The arguments written `auto` that could be left out: from the end of the argument before
    /// them, or of the `(`, to the last.
    pub written: &'a mut Vec<Span>,
    pub changes: &'a mut Vec<Change>,
    comments: &'a mut Option<Vec<Range<usize>>>,
    /// The bytes of the declaration.
    pub item: Span,
    /// The texts with values that `print_line` added a line feed to.
    lines: Vec<Span>,
    /// The variables that long forms have got.
    invented: Vec<String>,
}

/// A condition as a ghost parameter: its name, its type and all of it.
type Fact<'e> = (&'e Ident, &'e Expr, Span);

fn calls(e: &Expr) -> Option<(&str, &Expr, &[Expr])> {
    let ExprKind::Call { callee, groups } = &e.kind else { return None };
    let (ExprKind::Name(f), [g]) = (&callee.kind, groups.as_slice()) else { return None };
    Some((f, callee, &g.args))
}

fn written(e: &Expr) -> bool {
    e.span.start < e.span.end
}

/// `text`, the inside of a string, as that of a text with values.
fn doubled(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        out.push(c);
        match c {
            '\\' => {
                let escape = chars.next();
                out.extend(escape);
                if escape == Some('u') {
                    for c in chars.by_ref() {
                        out.push(c);
                        if c == '}' {
                            break;
                        }
                    }
                }
            }
            '{' | '}' => out.push(c),
            _ => {}
        }
    }
    out
}

/// The inside of a part of a text as that of a string.
fn undoubled(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        out.push(c);
        // The second one, or what `\` protects.
        let next = matches!(c, '\\' | '{' | '}').then(|| chars.next()).flatten();
        out.extend(next.filter(|_| c == '\\'));
        if c == '\\' && next == Some('u') {
            for c in chars.by_ref() {
                out.push(c);
                if c == '}' {
                    break;
                }
            }
        }
    }
    out
}

impl Notes<'_> {
    fn short(&self) -> bool {
        self.wanted == Wanted::Forms
    }

    fn full(&self) -> bool {
        self.wanted == Wanted::Full
    }

    fn text(&self, start: u32, end: u32) -> &str {
        self.src.get(start as usize..end as usize).unwrap_or("")
    }

    pub fn of(&self, span: Span) -> &str {
        self.text(span.start, span.end)
    }

    /// The inside of the string at `span` when it is written on one line, with escapes.
    fn inside(&self, span: Span) -> Option<&str> {
        let text = self.of(span);
        text.strip_prefix('"').and_then(|s| s.strip_suffix('"')).filter(|_| !text.starts_with(LINES))
    }

    fn is_word(c: char) -> bool {
        c.is_alphanumeric() || c == '_'
    }

    /// Whether the declaration uses `name` within `span` more often than where it is declared.
    pub fn is_used(&self, name: &str, span: Span) -> bool {
        let text = self.of(span);
        let whole = |at: &usize| {
            let (before, after) = (text[..*at].chars().next_back(), text[at + name.len()..].chars().next());
            !before.is_some_and(|c| Self::is_word(c) || c == '.') && !after.is_some_and(Self::is_word)
        };
        text.match_indices(name).map(|m| m.0).filter(whole).count() > 1
    }

    /// Whether a part of a comment is in `span`. A `//` in a string is none, and `span` may begin or end in one: `} // {` in a
    /// text with values. So this reads all of the text.
    fn has_comment(&mut self, span: Span) -> bool {
        if !self.of(span).contains("//") {
            return false;
        }
        let src = self.src;
        let all = self.comments.get_or_insert_with(|| crate::comments::comments(src));
        let next = all.partition_point(|c| c.end <= span.start as usize);
        all.get(next).is_some_and(|c| c.start < span.end as usize)
    }

    /// Adds `c` unless it would take a comment away. A `for` through `v[i].items` reads that place several times.
    fn add(&mut self, c: Change) {
        if !c.edits.iter().any(|e| self.has_comment(e.span)) && !self.changes.contains(&c) {
            self.changes.push(c);
        }
    }

    /// The byte after `(` or `,` and space from `at`, if one of `wanted` comes next.
    fn next(&self, at: u32, wanted: char) -> Option<u32> {
        let rest = self.src.get(at as usize..)?;
        let space = rest.len() - rest.trim_start().len();
        rest.trim_start().starts_with(wanted).then(|| at + space as u32 + 1)
    }

    // ---- conditions ----

    /// The type `ty`. If it is `Eq(Bool, c, true)`, `condition` tells whether `c` alone means that.
    pub fn equation(&mut self, ty: &Expr, condition: bool) {
        if !self.short() || !condition || !written(ty) {
            return;
        }
        let Some((SPECIAL_EQ, _, [b, c, t])) = calls(ty) else { return };
        if matches!(&b.kind, ExprKind::Name(n) if n == BOOL) && matches!(t.kind, ExprKind::Bool(true)) {
            let (file, mut change) = (ty.span.file, Change::default());
            change.replace(ty.span.start, c.span.start, file, vec![]).replace(c.span.end, ty.span.end, file, vec![]);
            self.add(change);
        }
    }

    /// The condition at `span`, which stands for an equation.
    pub fn condition(&mut self, span: Span) {
        if self.full() && span.start < span.end {
            let mut change = Change::default();
            change.before(span.start, span.file, vec![format!("{SPECIAL_EQ}({BOOL}, ").as_str().into()]);
            change.after_all(span, vec![", true)".into()]);
            self.add(change);
        }
    }

    /// The conditions among `facts`, the parameters of something: those written after its `where`.
    /// Returns the number of the first and the first byte of the word.
    fn conditions(&self, spans: &[Span]) -> Option<(usize, u32)> {
        spans.iter().enumerate().find_map(|(i, s)| {
            let before = self.src.get(..s.start as usize)?.trim_end().strip_suffix("where")?;
            (!before.ends_with(Self::is_word) && written_span(*s)).then_some((i, before.len() as u32))
        })
    }

    /// `ghost a: T` for each of `facts`, for the end of a list that is not empty.
    fn parameters(&self, facts: &[Fact], value: &str) -> Vec<Piece> {
        facts
            .iter()
            .flat_map(|(name, ty, _)| [format!(", ghost {}: ", name.name).as_str().into(), Piece::Source(ty.span), value.into()])
            .collect()
    }

    /// ` where c, name: c` for `facts`. A name that is `used` nowhere is left out.
    pub fn wheres(&self, facts: &[Fact], used: impl Fn(&str) -> bool) -> Vec<Piece> {
        let mut out = Vec::new();
        for (i, (name, ty, _)) in facts.iter().enumerate() {
            out.push(if i == 0 { " where ".into() } else { ", ".into() });
            if name.name != "_" && used(&name.name) {
                out.push(format!("{}: ", name.name).as_str().into());
            }
            out.push(Piece::Source(ty.span));
        }
        out
    }

    /// The parameters `all` of a function, a constructor or a loop, of which the last `facts` are
    /// conditions. The list starts after byte `open`, and `end` is where the `where` belongs.
    /// `scope` is where the names can be used; without it they are kept. `value` is what follows
    /// each in the list.
    pub fn facts(&mut self, all: &[Fact], facts: usize, open: u32, end: u32, scope: Option<Span>, value: &str) {
        let file = self.item.file;
        let mut change = Change::default();
        if self.full() {
            let spans: Vec<Span> = all.iter().map(|f| f.2).collect();
            let Some((first, word)) = self.conditions(&spans) else { return };
            let (Some(facts), Some(last)) = (all.get(first..), all.last()) else { return };
            let mut new = self.parameters(facts, value);
            match first.checked_sub(1).and_then(|i| all.get(i)) {
                Some(before) => change.after_all(before.2, new),
                None => {
                    if let Some(Piece::Text(first)) = new.first_mut() {
                        *first = first.trim_start_matches(", ").to_string();
                    }
                    // A constructor without fields has no brackets.
                    match self.next(open, '(') {
                        Some(inside) => change.after(inside, file, new),
                        None => {
                            new.insert(0, "(".into());
                            new.push(")".into());
                            change.after(open, file, new)
                        }
                    }
                }
            };
            // After the one condition of a constructor a comma ends the constructor.
            let comma = self.next(last.2.end, ',').filter(|_| scope.is_some()).unwrap_or(last.2.end);
            change.replace(word, comma, file, vec![]);
            self.add(change);
            return;
        }
        let first = all.len() - facts;
        let (Some(from), Some(last)) = (all.get(first), all.last()) else { return };
        // There can be only one `where`.
        if !self.short() || facts == 0 || last.2.start >= end {
            return;
        }
        let new = self.wheres(&all[first..], |n| scope.is_none_or(|s| self.is_used(n, s)));
        match first.checked_sub(1).and_then(|i| all.get(i)) {
            Some(before) => change.replace(before.2.end, last.2.end, file, vec![]),
            None => {
                let close = self.next(last.2.end, ',').unwrap_or(last.2.end);
                change.replace(from.2.start, close, file, vec![])
            }
        };
        change.after(end, file, new);
        self.add(change);
    }

    /// `type T = base where condition`, whose fields are `all` and whose text from `base` on is at `of`.
    pub fn refinement(&mut self, all: &[Fact], of: Span) {
        let Some(sign) = self.src.get(..of.start as usize).map(|s| s.trim_end()).and_then(|s| s.strip_suffix('=')) else { return };
        if !self.full() {
            return;
        }
        let mut change = Change::default();
        change.replace(sign.len() as u32, of.start, of.file, vec![format!("{{ {REFINED}({REFINED_VALUE}: ").as_str().into()]);
        // A type with constructors has no `;` behind it.
        if let Some(end) = self.next(of.end, ';') {
            change.replace(end - 1, end, of.file, vec![]);
        }
        self.add(change);
        self.facts(all, 1, of.start, of.end, None, ") }");
    }

    /// Whether `word` is written at the start of `span`. A `loop` that a `for` stands for is not.
    pub fn starts_with(&self, span: Span, word: &str) -> bool {
        self.src.get(span.start as usize..).is_some_and(|s| s.starts_with(word))
    }

    // ---- procs without a result ----

    /// The result type `ret` of a proc, where `is_unit` says that it is `Unit`.
    pub fn result(&mut self, ret: &Expr, is_unit: bool) {
        let mut change = Change::default();
        match &ret.kind {
            ExprKind::Global(name) if self.full() && !written(ret) => {
                change.after(ret.span.start, ret.span.file, vec![format!(" -> {name}").as_str().into()]);
            }
            ExprKind::Name(_) if self.short() && is_unit && written(ret) => {
                let Some(arrow) = self.src.get(..ret.span.start as usize).and_then(|s| s.trim_end().strip_suffix("->")) else { return };
                change.replace(arrow.trim_end().len() as u32, ret.span.end, ret.span.file, vec![]);
            }
            _ => return,
        }
        self.add(change);
    }

    /// `proc main`, whose result `ret` is the exit code. Without it the code is 0.
    pub fn main(&mut self, ret: &Expr, body: &Expr) {
        let mut ends = Vec::new();
        let (file, mut change) = (body.span.file, Change::default());
        if self.full() && !written(ret) {
            exits(body, true, &mut ends);
            let mut seen = Vec::new();
            for (e, _) in ends {
                let ExprKind::Block(b) = &e.kind else { continue };
                // A pattern can put an arm in several places.
                let at = b.tail.span.start;
                if !matches!(b.tail.kind, ExprKind::Int(0)) || written(&b.tail) || seen.contains(&at) {
                    continue;
                }
                seen.push(at);
                // The parser made the last expression a statement.
                match b.stmts.last() {
                    Some(Stmt::Let { name, val, .. }) if name.name == "_" && name.span == val.span => {
                        if e.span == val.span {
                            change.before(val.span.start, file, vec!["{ ".into()]).after(val.span.end, file, vec!["; 0 }".into()]);
                        } else {
                            change.after(val.span.end, file, vec!["; 0".into()]);
                        }
                    }
                    _ => {
                        change.before(at, file, vec![" 0 ".into()]);
                    }
                }
            }
            change.after(ret.span.start, file, vec![" -> i64".into()]);
        } else if self.short() && written(ret) {
            exits(body, true, &mut ends);
            for (e, in_block) in ends {
                let value = match &e.kind {
                    ExprKind::Block(b) => &b.tail,
                    _ => e,
                };
                if !matches!(value.kind, ExprKind::Int(0)) || self.of(value.span) != "0" {
                    return;
                }
                if in_block {
                    let from = self.text(0, value.span.start).trim_end().len() as u32;
                    change.replace(from, value.span.end, file, vec![]);
                } else {
                    change.replace(value.span.start, value.span.end, file, vec!["{}".into()]);
                }
            }
            let Some(arrow) = self.src.get(..ret.span.start as usize).and_then(|s| s.trim_end().strip_suffix("->")) else { return };
            change.replace(arrow.trim_end().len() as u32, ret.span.end, file, vec![]);
        } else {
            return;
        }
        self.add(change);
    }

    // ---- calls ----

    /// A call of the function at `at`, which could leave out the first `could`. `plan` says what stands for each parameter, and
    /// `given` the arguments that it has, each with the number of its parameter. `end` is the byte after the `)`. `by` gives the text
    /// for an argument that an instance gives, and `hidden` says that a variable hides one: that has no text here.
    pub fn arguments(
        &mut self,
        plan: &[Stands],
        at: Span,
        given: &[(usize, Span)],
        (could, hidden): (usize, bool),
        end: u32,
        by: &dyn Fn(usize) -> String,
    ) {
        let file = at.file;
        let mut change = Change { may_stay: hidden, ..Change::default() };
        let first = plan.first().is_some_and(|s| *s != Stands::Given);
        if self.full() && given.len() < plan.len() {
            let Some(inside) = self.next(at.end, '(') else { return };
            // Each after the argument before it, or in front of all.
            let (mut new, mut before) = (Vec::new(), None);
            let mut spans = given.iter();
            // The first ones that are left out.
            let mut front = true;
            for (k, s) in plan.iter().enumerate() {
                front &= *s != Stands::Given;
                let piece = match s {
                    Stands::Follows => Piece::Found(at, Slot::Argument(k)),
                    // Another argument can show it, or the expected type.
                    Stands::By if front => Piece::FoundOr(at, Slot::Argument(k), by(k)),
                    Stands::By => by(k).as_str().into(),
                    Stands::Proof => "auto".into(),
                    Stands::Given => {
                        match before {
                            _ if new.is_empty() => {}
                            Some(before) => {
                                change.after(before, file, std::mem::take(&mut new));
                            }
                            None => {
                                new.push(", ".into());
                                change.after(inside, file, std::mem::take(&mut new));
                            }
                        }
                        before = spans.next().map(|(_, s)| s.end);
                        continue;
                    }
                };
                new.extend((before.is_some() || !new.is_empty()).then(|| Piece::from(", ")));
                new.push(piece);
            }
            if !new.is_empty() {
                change.after(before.unwrap_or(inside), file, new);
            }
        } else if self.wanted == Wanted::Arguments && !first && could > 0 {
            // Up to the next argument, or to the `)`.
            let Some((_, from)) = given.first().filter(|_| could <= given.len()) else { return };
            let to = given.iter().find(|(k, _)| *k >= could).map_or(end - 1, |(_, s)| s.start);
            change.replace(from.start, to, file, vec![]);
        } else {
            return;
        }
        self.add(change);
    }

    /// `e`, a call that is complete, where `global` tells whether a name means a global.
    pub fn call(&mut self, e: &Expr, global: &dyn Fn(&str) -> bool) {
        if !self.short() || !written(e) {
            return;
        }
        let Some((f, callee, args)) = calls(e) else { return };
        if !global(f) {
            return;
        }
        let (file, mut change) = (e.span.file, Change::default());
        if INDEXED.iter().any(|(_, get)| *get == f) {
            // `T, n, a, i, lo, hi`.
            let given = args.iter().take_while(|a| !matches!(a.kind, ExprKind::Auto)).count();
            let (Some([a, i]), true) =
                (given.checked_sub(2).and_then(|k| args.get(k..given)), args[given..].iter().all(|a| matches!(a.kind, ExprKind::Auto)))
            else {
                return;
            };
            let atom = matches!(a.kind, ExprKind::Name(_) | ExprKind::Call { .. } | ExprKind::Field { .. } | ExprKind::At { .. });
            if atom && written(a) && written(i) {
                change.replace(e.span.start, a.span.start, file, vec![]).replace(a.span.end, i.span.start, file, vec!["[".into()]);
                change.replace(i.span.end, e.span.end, file, vec!["]".into()]);
                self.add(change);
            }
            return;
        }
        if let (IO_PRINT_STR, [x]) = (f, args) {
            let inside = self.inside(x.span);
            if let (ExprKind::Str(bytes), Some(inside)) = (&x.kind, inside) {
                let line = bytes.len() > 1 && inside.ends_with("\\n") && bytes.ends_with(b"\n");
                change.replace(callee.span.start, callee.span.end, file, vec![if line { "print_line" } else { "print" }.into()]);
                if line {
                    change.replace(x.span.end - 3, x.span.end - 1, file, vec![]);
                }
                self.add(change);
            }
            return;
        }
        if let ([.., a, b], true) = (args, f.ends_with(".eq") || f == STD_EQ_BOOL) {
            // A pattern `"yes"` is such a call, too, but nobody wrote it.
            let in_order = [callee.span, a.span, b.span].windows(2).all(|s| s[0].end <= s[1].start) && callee.span.start == e.span.start;
            if in_order && is_operand(a) && is_operand(b) {
                change.replace(e.span.start, a.span.start, file, vec![]).replace(a.span.end, b.span.start, file, vec![" == ".into()]);
                change.replace(b.span.end, e.span.end, file, vec![]);
                self.add(change);
            }
            return;
        }
        if let (STD_PRINT, [_]) = (f, args) {
            change.replace(callee.span.start, callee.span.end, file, vec!["print".into()]);
            self.add(change);
            return;
        }
        self.chain(e, global);
    }

    /// `e` when it adds values to a string, one after another: `$"..{x}.."`.
    fn chain(&mut self, e: &Expr, global: &dyn Fn(&str) -> bool) {
        // What is added, the last one first: a value, or a string as it is written.
        let mut parts: Vec<Result<&Expr, &str>> = Vec::new();
        let mut inner = Vec::new();
        let mut at = e;
        let literal = |x: &Expr| self.inside(x.span).filter(|_| matches!(x.kind, ExprKind::Str(_)));
        let start = loop {
            if let Some(start) = literal(at) {
                break start;
            }
            let Some((f, _, [to, x])) = calls(at) else { return };
            if !global(f) || ![STR_CONCAT, STD_APPEND, STD_PUSH_I64, FLOAT_PUSH].contains(&f) || !written(x) {
                return;
            }
            parts.push(match (f, literal(x), calls(x)) {
                (STR_CONCAT, Some(s), _) => Err(s),
                (STD_APPEND, _, Some((show, _, args))) if global(show) && (show == STD_SHOW_BOOL || show.ends_with(".show")) => {
                    Ok(args.last().filter(|a| written(a)).unwrap_or(x))
                }
                _ => Ok(x),
            });
            inner.push(at.span);
            at = to;
        };
        parts.reverse();
        let values: Vec<&Expr> = parts.iter().filter_map(|p| p.ok()).collect();
        if values.is_empty() || values.iter().any(|v| self.of(v.span).contains('\n')) {
            return;
        }
        let (file, mut change) = (e.span.file, Change::default());
        let mut between = format!("$\"{}", doubled(start));
        let mut from = e.span.start;
        for p in &parts {
            match p {
                Err(s) => between.push_str(&doubled(s)),
                Ok(v) => {
                    between.push('{');
                    change.replace(from, v.span.start, file, vec![between.as_str().into()]);
                    (from, between) = (v.span.end, "}".into());
                }
            }
        }
        between.push('"');
        change.replace(from, e.span.end, file, vec![between.as_str().into()]);
        // The texts that this one starts with were noted before.
        self.changes
            .retain(|c| !(inner.iter().any(|s| s.start == c.start() && c.edits.last().is_some_and(|l| l.span.end == s.end)) && is_text(c)));
        self.add(change);
    }

    // ---- short forms, to be written in full ----

    /// `a[i]` at `span`.
    pub fn element(&mut self, span: Span, a: &Expr, i: &Expr) {
        // The one that a `for x in v` makes is written nowhere.
        if self.full() && a.span.end < i.span.start && i.span.end < span.end {
            let (file, mut change) = (span.file, Change::default());
            change.before(span.start, file, vec![Piece::Found(span, Slot::Element)]);
            change.replace(a.span.end, i.span.start, file, vec![", ".into()]);
            change.replace(i.span.end, span.end, file, vec![Piece::Found(span, Slot::Facts)]);
            self.add(change);
        }
    }

    /// The parameter `name` of a lambda, which has no type.
    pub fn untyped(&mut self, name: &Ident) {
        if self.full() {
            let mut change = Change::default();
            change.after(name.span.end, name.span.file, vec![": ".into(), Piece::Found(name.span, Slot::Parameter)]);
            self.add(change);
        }
    }

    /// The type of a proc, `proc(.., ghost NAME: C) -> R`, with the type `dom` of the parameter
    /// before the last one and the result `ret`; `cond` is `C`, which is after the `where` if there
    /// is one.
    pub fn proc_type(&mut self, dom: &Expr, name: &Ident, cond: &Expr, ret: &Expr) {
        let (file, mut change) = (dom.span.file, Change::default());
        let facts = [(name, cond, cond.span)];
        if self.full() {
            let start = if written_span(name.span) { name.span } else { cond.span };
            let Some((_, word)) = self.conditions(&[start]) else { return };
            change.after(dom.span.end, file, self.parameters(&facts, "")).replace(word, cond.span.end, file, vec![]);
        } else if self.short() && cond.span.end <= ret.span.start {
            let end = self.next(cond.span.end, ',').unwrap_or(cond.span.end);
            change.replace(dom.span.end, end, file, vec![]).after(ret.span.end, file, self.wheres(&facts, |_| false));
        } else {
            return;
        }
        self.add(change);
    }

    /// The parameters of a lambda, whose types may follow from what it is passed to.
    pub fn lambda(&mut self, params: &[Param]) {
        if self.wanted == Wanted::Parameters {
            let mut change = Change::default();
            for p in params.iter().filter(|p| written(&p.ty)) {
                change.replace(p.name.span.end, p.ty.span.end, p.span.file, vec![]);
            }
            if !change.edits.is_empty() {
                self.add(change);
            }
        }
    }

    /// `print(..)` or `print_line(..)`: `callee` stands for `f`, whose argument is the string `one`
    /// or a text with values. `line`: with a line feed after it.
    pub fn print(&mut self, callee: Span, f: &str, one: Option<&Expr>, of: Span, line: bool) {
        if self.full() {
            if line {
                self.lines.push(of);
            }
            let mut change = Change::default();
            change.replace(callee.start, callee.end, callee.file, vec![f.into()]);
            if let Some(x) = one.filter(|x| line && self.inside(x.span).is_some()) {
                change.after(x.span.end - 1, x.span.file, vec!["\\n".into()]);
            }
            self.add(change);
        }
    }

    /// The string `bytes` at `span`: `$".."` without a value is one, too.
    pub fn string(&mut self, span: Span, bytes: &[u8]) {
        let text = self.of(span);
        let mut change = Change::default();
        // Not a part of a text with values.
        let whole = text.ends_with(['"', '#']) && !text.starts_with('}');
        if self.full() && whole && (text.starts_with('r') || text.trim_start_matches('$').starts_with(LINES)) {
            change.replace(span.start, span.end, span.file, vec![escaped(bytes).as_str().into()]);
            self.add(change);
            return;
        }
        if self.short() {
            if let Some(raw) = self.inside(span).and_then(|s| raw(s, bytes)) {
                change.replace(span.start, span.end, span.file, vec![raw.as_str().into()]);
                self.add(change);
            }
            return;
        }
        let inside = self.of(span).strip_prefix("$\"").and_then(|s| s.strip_suffix('"')).filter(|_| self.full());
        if let Some(inside) = inside {
            let end = if self.lines.contains(&span) { "\\n" } else { "" };
            change.replace(span.start, span.end, span.file, vec![format!("\"{}{end}\"", undoubled(inside)).as_str().into()]);
            self.add(change);
        }
    }

    /// The text with values at `span`. Each part is a call around those before it, so one with very many stays: written out it would be
    /// deeper than an expression may be.
    pub fn parts(&mut self, span: Span, parts: &[Expr]) {
        if !self.full() || parts.len() > crate::MAX_NESTING as usize / 2 {
            return;
        }
        let line = self.lines.contains(&span);
        let (file, mut change) = (span.file, Change::default());
        let several = self.of(span).trim_start_matches('$').starts_with(LINES);
        // A string with quotes, if the part is not a value.
        let literal = |i: usize| -> Option<String> {
            let p = parts.get(i)?;
            let ExprKind::Str(bytes) = &p.kind else { return None };
            let text = self.of(p.span);
            // A value that is a string literal starts with its own quotes.
            if several && !text.starts_with(['"', 'r']) {
                return Some(escaped(bytes));
            }
            let Some(last) = text.len().checked_sub(1) else {
                return Some(if bytes.is_empty() { "\"\"" } else { "\"\\n\"" }.to_string());
            };
            let inside = match text.strip_prefix("$\"") {
                Some(_) => text.get(2..last),
                None if text.starts_with('}') => text.get(1..last),
                None => return None,
            }?;
            let end = if line && i + 1 == parts.len() { "\\n" } else { "" };
            Some(format!("\"{}{end}\"", undoubled(inside)))
        };
        // The place of part `i` as the kernel knows it: the text up to its end.
        let place = |i: usize| parts.get(i).map(|p| Span::new(file, span.start, p.span.end));
        // A string between values is added by the function for a string that is lent.
        let adds = |i: usize| if literal(i).is_some() { Some(STR_CONCAT.into()) } else { place(i).map(|s| Piece::Found(s, Slot::Adds)) };
        let mut between: Vec<Piece> = (1..parts.len()).rev().filter_map(adds).flat_map(|f| [f, "(".into()]).collect();
        let mut from = span.start;
        // What closes the value before.
        for (i, part) in parts.iter().enumerate() {
            match (literal(i), place(i)) {
                (Some(s), _) if i == 0 => between.push(s.as_str().into()),
                (Some(s), _) => between.push(format!(", {s})").as_str().into()),
                (None, Some(s)) => {
                    between.extend([", ".into(), Piece::Found(s, Slot::Shows)]);
                    let value = part.span;
                    if from == value.start {
                        change.before(from, file, std::mem::take(&mut between));
                    } else {
                        change.replace(from, value.start, file, std::mem::take(&mut between));
                    }
                    from = value.end;
                    between.extend([Piece::Found(s, Slot::Closes), ")".into()]);
                }
                (None, None) => return,
            }
        }
        if from == span.end {
            change.after(from, file, between);
        } else {
            change.replace(from, span.end, file, between);
        }
        self.add(change);
    }
}

/// The quotes of a string over several lines.
const LINES: &str = "\"\"\"";

/// `bytes` as a string on one line.
fn escaped(bytes: &[u8]) -> String {
    let mut out = String::from("\"");
    for part in bytes.utf8_chunks() {
        for c in part.valid().chars() {
            match c {
                '\n' => out.push_str("\\n"),
                '\t' => out.push_str("\\t"),
                '\r' => out.push_str("\\r"),
                '\\' | '"' => out.extend(['\\', c]),
                c if c.is_ascii_control() => out.push_str(&format!("\\x{:02x}", u32::from(c))),
                c if vow_core::lines::hides(c) => out.push_str(&format!("\\u{{{:x}}}", u32::from(c))),
                c => out.push(c),
            }
        }
        part.invalid().iter().for_each(|b| out.push_str(&format!("\\x{b:02x}")));
    }
    out.push('"');
    out
}

/// The string `inside`, which stands for `bytes`, without escapes, if that takes away at least two
/// `\`.
fn raw(inside: &str, bytes: &[u8]) -> Option<String> {
    let text = std::str::from_utf8(bytes).ok()?;
    if inside.len() < text.len() + 2 || text.contains(|c: char| c.is_control() || vow_core::lines::hides(c)) {
        return None;
    }
    // Only `\\` and `\"`.
    let mut chars = inside.chars();
    while let Some(c) = chars.next() {
        if c == '\\' && !matches!(chars.next(), Some('\\' | '"')) {
            return None;
        }
    }
    let most = text.split('"').skip(1).map(|s| s.len() - s.trim_start_matches('#').len()).max();
    let hashes = "#".repeat(most.map_or(0, |n| n + 1));
    let new = format!("r{hashes}\"{text}\"{hashes}");
    (new.len() < inside.len() + 2 && !text.starts_with("\"\"")).then_some(new)
}

/// The byte `b` as a number for a comparison.
fn byte(b: u8) -> String {
    match b {
        b'\n' => "'\\n'".into(),
        b'\t' => "'\\t'".into(),
        b'\r' => "'\\r'".into(),
        b'\\' | b'\'' => format!("'\\{}'", char::from(b)),
        b' '..=b'~' => format!("'{}'", char::from(b)),
        _ => b.to_string(),
    }
}

/// Whether `e` can stand beside a comparison without parentheses.
fn is_operand(e: &Expr) -> bool {
    let one = matches!(
        e.kind,
        ExprKind::Name(_)
            | ExprKind::Int(_)
            | ExprKind::Str(_)
            | ExprKind::Text(_)
            | ExprKind::Call { .. }
            | ExprKind::Field { .. }
            | ExprKind::At { .. }
            | ExprKind::Bool(_)
    );
    written(e) && (one || short::is_arithmetic(e))
}

/// `a <= b` or `a < b`, however it is written: `a`, `b`, and whether they can be equal.
fn order(e: &Expr) -> Option<(&Expr, &Expr, bool)> {
    let ExprKind::Binary { ops, operands } = &e.kind else { return None };
    let ([(op, _)], [a, b]) = (ops.as_slice(), operands.as_slice()) else { return None };
    match op {
        BinOp::Le => Some((a, b, true)),
        BinOp::Lt => Some((a, b, false)),
        BinOp::Ge => Some((b, a, true)),
        BinOp::Gt => Some((b, a, false)),
        _ => None,
    }
}

fn same_name(a: &Expr, b: &Expr) -> bool {
    matches!((&a.kind, &b.kind), (ExprKind::Name(a), ExprKind::Name(b)) if a == b)
}

impl Notes<'_> {
    /// Whether nothing around the bytes from `from` to `to` could take a part of what is there.
    fn alone(&self, from: u32, to: u32) -> bool {
        let before = self.text(0, from).trim_end();
        let after = self.src.get(to as usize..).unwrap_or("").trim_start();
        let word = |w: &str| before.strip_suffix(w).is_some_and(|b| !b.ends_with(Self::is_word));
        (before.ends_with(['(', ',', '{', ';'])
            || before.ends_with("=>")
            || word("if")
            || word("where")
            || (before.ends_with('=') && !before.ends_with("==")))
            && after.starts_with([')', ',', '{', '}', ';'])
    }

    /// `like`, with a number if something in the declaration has that name.
    pub fn unused(&mut self, like: &str) -> String {
        let text = self.src;
        let used = |n: &str| {
            text.match_indices(n).any(|(at, _)| !text[at + n.len()..].starts_with(Self::is_word) && !text[..at].ends_with(Self::is_word))
        };
        let numbered = (1..).map(|i| format!("{like}{i}"));
        let free = |n: &String| !used(n) && !self.invented.contains(n);
        let name = std::iter::once(like.to_string()).chain(numbered).find(free).unwrap_or_default();
        self.invented.push(name.clone());
        name
    }

    /// What the short form `s` at `span` is in full. It is added when the changes of its parts are. `local` and `global`
    /// say what a name is around it.
    pub fn short_form(&mut self, s: &Short, span: Span, local: &dyn Fn(&str) -> bool, global: &dyn Fn(&str) -> bool) -> Option<Change> {
        if !self.full() {
            return None;
        }
        let mut change = Change::default();
        match s {
            Short::For(f) => return long::rounds(self, f, span, local, global),
            Short::With { value, fields } => return long::with(self, value, fields, span, local, global),
            Short::Rest { .. } => return None,
            Short::In { value, within, .. } => {
                let (file, from) = (value.span.file, value.span.start);
                let to = match within {
                    Within::Range { hi, .. } => hi.span.end,
                    Within::Bytes(_, set) => set.end,
                };
                let equal = |x: &str, bytes: &[u8]| bytes.iter().map(|b| format!("{x} == {}", byte(*b))).collect::<Vec<_>>().join(" || ");
                if short::is_simple(value) {
                    let x = self.of(value.span);
                    let (open, close) = if self.alone(from, to) { ("", "") } else { ("(", ")") };
                    match within {
                        // The bounds stay where they are, so what others write after the last one comes after the `)`.
                        Within::Range { lo, hi, closed } => {
                            let below = if *closed { "<=" } else { "<" };
                            change.replace(from, lo.span.start, file, vec![open.into()]);
                            change.replace(lo.span.end, hi.span.start, file, vec![format!(" <= {x} && {x} {below} ").as_str().into()]);
                            change.after(to, file, vec![close.into()]);
                        }
                        Within::Bytes(bytes, _) => {
                            change.replace(from, to, file, vec![format!("{open}{}{close}", equal(x, bytes)).as_str().into()]);
                        }
                    }
                } else {
                    let x = self.unused(short::TESTED);
                    change.before(from, file, vec![format!("{{ let {x} = ").as_str().into()]);
                    match within {
                        Within::Range { lo, hi, closed } => {
                            let below = if *closed { "<=" } else { "<" };
                            change.replace(value.span.end, lo.span.start, file, vec!["; ".into()]);
                            change.replace(lo.span.end, hi.span.start, file, vec![format!(" <= {x} && {x} {below} ").as_str().into()]);
                            change.after(to, file, vec![" }".into()]);
                        }
                        Within::Bytes(bytes, _) => {
                            change.replace(value.span.end, to, file, vec![format!("; {} }}", equal(&x, bytes)).as_str().into()]);
                        }
                    }
                }
            }
        }
        Some(change)
    }

    /// The same for a match whose last arm has a name for the value.
    pub fn rest(&mut self, m: &Match, span: Span, global: &dyn Fn(&str) -> bool) -> Option<Change> {
        if self.full() {
            long::rest(self, m, span, global)
        } else {
            None
        }
    }

    /// The `for` that the `loop` at `span` is, to be added when the changes of its parts are.
    pub fn counted(&mut self, vars: &[LoopVar], ret: &Expr, body: &Expr, span: Span) -> Option<Change> {
        let looked = self.short() && self.starts_with(span, "loop");
        looked.then(|| shorter::rounds(self, vars, ret, body, span)).flatten()
    }

    /// The call `e` with `args` of a constructor with the fields `names`, of which the first `skipped` follow from the others.
    pub fn copied(&mut self, args: &[Expr], names: &[String], skipped: usize, span: Span, local: &dyn Fn(&str) -> bool) {
        let change = if self.short() { shorter::with(self, args, names, skipped, span, local) } else { None };
        self.written_out(change);
    }

    /// Adds what [`Notes::short_form`], [`Notes::rest`] or [`Notes::counted`] gave.
    pub fn written_out(&mut self, change: Option<Change>) {
        change.into_iter().for_each(|c| self.add(c));
    }

    /// `a op b op ..`.
    pub fn comparison(&mut self, ops: &[(BinOp, Span)], operands: &[Expr]) {
        let ([(op @ (BinOp::Eq | BinOp::Ne), _)], [a, b]) = (ops, operands) else { return };
        if !self.full() || !written(a) || !written(b) || short::is_number(a) || short::is_number(b) {
            return;
        }
        let (span, not) = (a.span.to(b.span), *op == BinOp::Ne);
        let mut change = Change::default();
        change.before(a.span.start, span.file, vec![Piece::Found(span, Slot::Compares(not))]);
        change.replace(a.span.end, b.span.start, span.file, vec![Piece::Found(span, Slot::Between(not))]);
        change.after(b.span.end, span.file, vec![Piece::Found(span, Slot::Closes)]);
        self.add(change);
    }

    /// `!e`, whose `!` is at `at`: `a != b` if `e` is a call that compares them.
    pub fn negated(&mut self, at: Span, e: &Expr) {
        let Some((_, _, [.., a, b])) = calls(e).filter(|_| self.short() && written(e)) else { return };
        let is_equal = |c: &Change| {
            c.start() == e.span.start
                && matches!(c.edits.as_slice(), [_, x, _] if matches!(x.by.as_slice(), [Piece::Text(t)] if t == " == "))
        };
        let Some(i) = self.changes.iter().position(is_equal) else { return };
        self.changes.remove(i);
        let (file, mut change) = (e.span.file, Change::default());
        change.replace(at.start, a.span.start, file, vec![]).replace(a.span.end, b.span.start, file, vec![" != ".into()]);
        change.replace(b.span.end, e.span.end, file, vec![]);
        self.add(change);
    }

    /// `operands`, joined by `&&` or `||`: the last ones can be what an `in` stands for.
    pub fn logic(&mut self, and: bool, operands: &[Expr]) {
        if !self.short() {
            return;
        }
        let mut change = Change::default();
        if and {
            let [.., a, b] = operands else { return };
            let (Some((lo, x, true)), Some((y, hi, closed))) = (order(a), order(b)) else { return };
            if !same_name(x, y) || ![lo, x, hi].into_iter().all(written) {
                return;
            }
            let dots = if closed { "..=" } else { ".." };
            let by = vec![Piece::Source(x.span), " in ".into(), Piece::Source(lo.span), dots.into(), Piece::Source(hi.span)];
            change.replace(a.span.start, b.span.end, a.span.file, by);
        } else {
            // `x == 'c'`, with the byte as it is written.
            let test = |e: &'_ Expr| -> Option<(Expr, u8)> {
                let ExprKind::Binary { ops, operands } = &e.kind else { return None };
                match (ops.as_slice(), operands.as_slice()) {
                    ([(BinOp::Eq, _)], [x, c]) if matches!(x.kind, ExprKind::Name(_)) && self.of(c.span).starts_with('\'') => {
                        match c.kind {
                            ExprKind::Int(b) => Some((x.clone(), u8::try_from(b).ok().filter(u8::is_ascii)?)),
                            _ => None,
                        }
                    }
                    _ => None,
                }
            };
            let mut tests: Vec<(Expr, u8)> = operands.iter().rev().map_while(test).collect();
            tests.reverse();
            let Some((x, _)) = tests.last().cloned() else { return };
            let from = tests.iter().rposition(|(y, _)| !same_name(&x, y)).map_or(0, |i| i + 1);
            let bytes: Vec<u8> = tests[from..].iter().map(|(_, b)| *b).collect();
            let (Some(a), Some(b), true) = (operands.get(operands.len() - bytes.len()), operands.last(), bytes.len() > 1) else { return };
            change.replace(
                a.span.start,
                b.span.end,
                a.span.file,
                vec![Piece::Source(x.span), format!(" in {}", escaped(&bytes)).as_str().into()],
            );
        }
        self.add(change);
    }
}

/// The ends of the body `e` of a proc: the blocks without a `let` with a pattern at their end, and
/// the arms after the `else` of one, with whether it is a block.
fn exits<'e>(e: &'e Expr, block: bool, out: &mut Vec<(&'e Expr, bool)>) {
    match &e.kind {
        ExprKind::Block(b) if matches!(b.tail.kind, ExprKind::Match(_) | ExprKind::If { .. } | ExprKind::Rename { .. }) => {
            exits(&b.tail, false, out)
        }
        ExprKind::Match(m) => m.arms.iter().for_each(|a| exits(&a.body, false, out)),
        ExprKind::If { then_, else_, .. } => [then_, else_].into_iter().for_each(|e| exits(e, false, out)),
        ExprKind::Rename { body, .. } => exits(body, false, out),
        kind => out.push((e, block || matches!(kind, ExprKind::Block(_)))),
    }
}

fn written_span(s: Span) -> bool {
    s.start < s.end
}

/// Whether `c` writes a text with values.
fn is_text(c: &Change) -> bool {
    matches!(c.edits.first().map(|e| e.by.as_slice()), Some([Piece::Text(t)]) if t.starts_with("$\""))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn braces_and_escapes_of_a_text() {
        for (string, text) in [("a{b}", "a{{b}}"), (r"\u{41}{", r"\u{41}{{"), (r"\\{", r"\\{{"), (r#"\"}"#, r#"\"}}"#), ("", "")] {
            assert_eq!(doubled(string), text);
            assert_eq!(undoubled(text), string);
        }
    }
}
