//! Changes of a source text that leave its program the same: what `vow fmt --light` writes
//! shorter and `vow expand` in full (docs/LANGUAGE.md 3.7). The parser says where a short form
//! is or could be, and the kernel what each thing is that it leaves out.

use std::rc::Rc;

use crate::Span;

/// What the kernel finds for a place that leaves something out.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Slot {
    /// This argument, from 0, of the call whose function is at the place.
    Argument(usize),
    /// The type of the parameter of a lambda whose name is at the place.
    Parameter,
    /// The type of the variable of a `let` whose value is at the place.
    Variable,
    /// The type of this variable, from 0, of the pattern of the arm at the place.
    Pattern(usize),
    /// The call that the `a[i]` at the place stands for, up to `a`.
    Element,
    /// There, what follows the number: the facts that the function asks for, and the end of the call.
    Facts,
    /// The function that adds a value to a text; the place is the text up to that value.
    Adds,
    /// There, the call that gives the text of the value, up to the value. Empty if there is none.
    Shows,
    /// There, what ends that call.
    Closes,
    /// The start of the call that `a == b` at the place stands for, up to `a`: of `a != b` when it is
    /// `true`. Empty for numbers. [`Slot::Closes`] is what ends it.
    Compares(bool),
    /// What stands between the two there: a comma, or for numbers the operator.
    Between(bool),
    /// The call that counts the elements of the value at the place, up to it.
    Length,
    /// Whether the element that a `for x in v` gives the name at the place is copied: `true`, or `false` when the name
    /// is another one for the place in `v`.
    Copied,
    /// What makes a value of a refinement type of the value at the place: up to it. [`Slot::Refined`] is what follows it.
    Refines,
    Refined,
    /// The call that a `with` at the place stands for, as [`Taken`] reads it.
    With,
    /// How the last arm of a match, whose name for the value is at the place, gets that name, as [`Taken`] reads it.
    Rest,
}

/// `text` is what stands for `slot` at `at`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Found {
    pub at: Span,
    pub slot: Slot,
    pub text: String,
    /// Whether it has a variable that cannot be named there: one that a later variable of the same name hides, which
    /// has a number after its name in `text`, or one without a name.
    pub hidden: bool,
}

/// A piece of what is written in place of something.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Piece {
    Text(String),
    /// These bytes of the source, with the changes in them.
    Source(Span),
    Found(Span, Slot),
    /// The same, and this text if the kernel found nothing there.
    FoundOr(Span, Slot, String),
    /// These pieces, if what the kernel found there starts with this word.
    When(Span, Slot, &'static str, Vec<Piece>),
    /// These, if it starts with another one.
    Unless(Span, Slot, &'static str, Vec<Piece>),
    New(Rc<New>),
    /// In a new value of a `with` this field of the old one.
    Field(Rc<New>, String),
    Other(Rc<Other>),
}

/// `value with { .. }` at `at`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct New {
    pub at: Span,
    pub value: Span,
    /// A name for the value, for when it needs one, and whether it does in any case.
    pub name: String,
    pub always: bool,
    /// The new values, as they are written.
    pub new: Vec<Span>,
}

/// The arm `name => body` at `at`, which stands for the rest of the constructors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Other {
    pub at: Span,
    pub name: String,
    pub body: Span,
}

/// How a form takes a value apart that is put together again: what the kernel says for [`Slot::With`] and
/// [`Slot::Rest`], one thing in each line.
pub struct Taken<'t> {
    /// `place`: it does not, because the value may be copied and is a variable; `value`: the same for one that is no variable;
    /// `parts`: with a match, because the value has an owner.
    pub how: &'t str,
    /// Of each constructor its name in a pattern, the start of its call, and its fields. After the name of a field of a
    /// `with` there is a space and the number of its new value, or `auto` for a proof that has to be found again.
    pub ctors: Vec<(&'t str, &'t str, Vec<&'t str>)>,
}

impl Taken<'_> {
    pub fn read(text: &str) -> Option<Taken<'_>> {
        let mut lines = text.lines();
        let how = lines.next()?;
        let ctors = lines.map(|l| {
            let mut parts = l.split('\t');
            Some((parts.next()?, parts.next()?, parts.collect()))
        });
        Some(Taken { how, ctors: ctors.collect::<Option<_>>()? })
    }
}

/// Whether `name` is a word of `text` that does not follow a `.`.
fn mentions(text: &str, name: &str) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    text.match_indices(name).any(|(at, _)| !text[at + name.len()..].starts_with(word) && !text[..at].ends_with(|c| word(c) || c == '.'))
}

/// A name for the field `f` in a pattern around `inside`, places in `src`: `f`, or with a number when that is a variable there.
fn binder(src: &str, f: &str, inside: &[Span]) -> String {
    let used = |n: &str| inside.iter().filter_map(|s| src.get(s.start as usize..s.end as usize)).any(|t| mentions(t, n));
    let numbered = (1..).map(|i| format!("{f}{i}"));
    std::iter::once(f.to_string()).chain(numbered).find(|n| !used(n)).unwrap_or_default()
}

impl From<&str> for Piece {
    fn from(s: &str) -> Piece {
        Piece::Text(s.to_string())
    }
}

/// Bytes of the source, possibly none, and what is written instead.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edit {
    pub span: Span,
    pub by: Vec<Piece>,
    /// Of an insertion that belongs to what ends at the place: where that starts, as far as it
    /// matters. Otherwise it belongs to what starts at the place.
    pub after: Option<u32>,
}

/// Edits that are made together or not at all. Of two changes at one place the one further
/// inside comes first in a list of them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Change {
    pub edits: Vec<Edit>,
    /// Of a short form that is written in full: whether it may stay when its long form is not the same program there.
    pub may_stay: bool,
}

impl Change {
    /// Puts `by` in place of the bytes from `start` to `end`.
    pub fn replace(&mut self, start: u32, end: u32, file: u32, by: Vec<Piece>) -> &mut Change {
        debug_assert!(start <= end, "from {start} to {end}");
        self.edits.push(Edit { span: Span::new(file, start, end), by, after: None });
        self
    }

    /// Writes `by` before what starts at `at`.
    pub fn before(&mut self, at: u32, file: u32, by: Vec<Piece>) -> &mut Change {
        self.replace(at, at, file, by)
    }

    /// Writes `by` after what ends at `at`.
    pub fn after(&mut self, at: u32, file: u32, by: Vec<Piece>) -> &mut Change {
        self.after_all(Span::new(file, at, at), by)
    }

    /// Writes `by` after the end of `of`, and leaves it there when a part of `of` is moved away.
    pub fn after_all(&mut self, of: Span, by: Vec<Piece>) -> &mut Change {
        self.edits.push(Edit { span: Span::new(of.file, of.end, of.end), by, after: Some(of.start) });
        self
    }

    /// The first byte that the change touches.
    pub fn start(&self) -> u32 {
        self.edits.iter().map(|e| e.span.start).min().unwrap_or(0)
    }
}

/// The bytes `within` of `src` with `changes`. `None` when two of them take the same bytes and
/// neither contains the other, or `found` does not know something that they need.
pub fn apply(src: &str, within: Span, changes: &[&Change], found: &dyn Fn(Span, Slot) -> Option<String>) -> Option<String> {
    let mut edits: Vec<(usize, &Edit)> = changes.iter().enumerate().flat_map(|(n, c)| c.edits.iter().map(move |e| (n, e))).collect();
    // At one place: what belongs to its left from the inside out, what belongs to its right from
    // the outside in, and then what takes the bytes there, the longest first.
    edits.sort_by_key(|(n, e)| match e.span.end - e.span.start {
        0 if e.after.is_some() => (e.span.start, 0, *n, 0),
        0 => (e.span.start, 1, usize::MAX - n, 0),
        long => (e.span.start, 2, 0, u32::MAX - long),
    });
    let edits: Vec<&Edit> = edits.into_iter().map(|(_, e)| e).collect();
    render(src, within, &edits, &edits, found)
}

/// Writes `pieces` to `out`. `source` gives the text of a part of the source `src` with its changes.
fn write(
    out: &mut String,
    src: &str,
    pieces: &[Piece],
    source: &mut dyn FnMut(Span) -> Option<String>,
    found: &dyn Fn(Span, Slot) -> Option<String>,
) -> Option<()> {
    for p in pieces {
        match p {
            Piece::Text(t) => out.push_str(t),
            Piece::Source(s) => out.push_str(&source(*s)?),
            Piece::Found(at, slot) => out.push_str(&found(*at, *slot)?),
            Piece::FoundOr(at, slot, text) => out.push_str(found(*at, *slot).as_ref().unwrap_or(text)),
            Piece::New(new) => new.write(out, src, source, &Taken::read(&found(new.at, Slot::With)?)?)?,
            Piece::Field(new, field) => {
                let text = found(new.at, Slot::With)?;
                match new.old(source, Taken::read(&text)?.how)? {
                    Some(old) => out.push_str(&format!("{old}.{field}")),
                    None => out.push_str(&binder(src, field, &new.new)),
                }
            }
            Piece::Other(other) => other.write(out, src, source, &Taken::read(&found(other.at, Slot::Rest)?)?)?,
            Piece::When(at, slot, word, then) | Piece::Unless(at, slot, word, then) => {
                if (found(*at, *slot)?.lines().next() == Some(word)) == matches!(p, Piece::When(..)) {
                    write(out, src, then, source, found)?;
                }
            }
        }
    }
    Some(())
}

impl New {
    /// What the old value is called in the call, and `None` inside where a match gives its fields names. The value may be a
    /// field of one that a `with` around this one takes apart, and is called as that says then.
    fn old(&self, source: &mut dyn FnMut(Span) -> Option<String>, how: &str) -> Option<Option<String>> {
        Some(match how {
            "parts" => None,
            "place" if !self.always => Some(source(self.value)?),
            _ => Some(self.name.clone()),
        })
    }

    fn write(&self, out: &mut String, src: &str, source: &mut dyn FnMut(Span) -> Option<String>, taken: &Taken) -> Option<()> {
        let [(ctor, call, fields)] = taken.ctors.as_slice() else { return None };
        let old = self.old(source, taken.how)?;
        let first = self.always || taken.how == "value";
        if first {
            out.push_str(&format!("{{ let {} = {}; ", self.name, source(self.value)?));
        }
        let of = match old {
            None if first => self.name.clone(),
            None => source(self.value)?,
            Some(_) => String::new(),
        };
        let mut values = Vec::new();
        for f in fields {
            values.push(match (f.split_once(' '), &old) {
                (Some((_, "auto")), _) => "auto".to_string(),
                (Some((_, new)), _) => source(*self.new.get(new.parse::<usize>().ok()?)?)?,
                (None, Some(old)) => format!("{old}.{f}"),
                (None, None) => binder(src, f, &self.new),
            });
        }
        let values = values.join(", ");
        if old.is_none() {
            // An unused variable could have the name of a constructor, which a pattern may not have.
            let name = |f: &&str| Some(binder(src, f.split(' ').next()?, &self.new)).filter(|n| mentions(&values, n));
            let names: Vec<String> = fields.iter().map(|f| name(f).unwrap_or_else(|| "_".into())).collect();
            out.push_str(&format!("match {of} {{ {ctor}({}) => ", names.join(", ")));
        }
        out.push_str(&format!("{call}{values})"));
        out.push_str(if old.is_none() { " }" } else { "" });
        out.push_str(if first { " }" } else { "" });
        Some(())
    }
}

impl Other {
    fn write(&self, out: &mut String, src: &str, source: &mut dyn FnMut(Span) -> Option<String>, taken: &Taken) -> Option<()> {
        if taken.how != "parts" {
            out.push_str(&format!("_ => {}", source(self.body)?));
            return Some(());
        }
        for (i, (ctor, call, fields)) in taken.ctors.iter().enumerate() {
            let names: Vec<String> = fields.iter().map(|f| binder(src, f, &[self.body])).collect();
            let list = names.join(", ");
            // A constructor without fields and parameters is no call.
            let (pattern, value) = match (list.is_empty(), call.strip_suffix('(')) {
                (true, Some(global)) => (ctor.to_string(), global.to_string()),
                (true, None) => (ctor.to_string(), format!("{})", call.trim_end_matches(", "))),
                _ => (format!("{ctor}({list})"), format!("{call}{list})")),
            };
            let comma = if i == 0 { "" } else { ", " };
            out.push_str(&format!("{comma}{pattern} => {{ let {} = {value}; {} }}", self.name, source(self.body)?));
        }
        Some(())
    }
}

/// The bytes `within` with those of the `edits` that are in them. `all` are those of the whole text.
fn render(src: &str, within: Span, edits: &[&Edit], all: &[&Edit], found: &dyn Fn(Span, Slot) -> Option<String>) -> Option<String> {
    let mut out = String::new();
    let mut at = within.start;
    // The last piece of the source that was moved: what belongs to its end is with it.
    let mut moved: Option<Span> = None;
    let first = edits.partition_point(|e| e.span.start < within.start);
    for e in edits.iter().skip(first) {
        let (start, end) = (e.span.start, e.span.end);
        if start > within.end || (start == within.end && e.after.is_none() && within.start < within.end) {
            break;
        }
        let with = |from: u32| start == within.start || moved.is_some_and(|m| m.end == start && m.start <= from);
        let taken = start < at || e.after.is_some_and(with);
        if taken {
            // It is in bytes that are gone, unless it reaches out of them.
            if end > at {
                return None;
            }
            continue;
        }
        if end > within.end {
            return None;
        }
        out.push_str(src.get(at as usize..start as usize)?);
        let mut source = |s: Span| {
            // All of it lies in what this edit takes away or outside of every edit, so this ends. The old value of a `with` lies
            // before the new ones, in which a field of it is read: what is changed there is not among `edits`.
            let near = if within.start <= s.start && s.end <= within.end { edits } else { all };
            let own: Vec<&Edit> = near
                .iter()
                .filter(|o| {
                    !std::ptr::eq(**o, *e) && o.span.start >= s.start && o.span.end <= s.end && o.after.is_none_or(|from| s.start <= from)
                })
                .copied()
                .collect();
            moved = Some(s);
            render(src, s, &own, all, found)
        };
        write(&mut out, src, &e.by, &mut source, found)?;
        at = end;
    }
    out.push_str(src.get(at as usize..within.end as usize)?);
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn span(src: &str, part: &str) -> Span {
        let at = src.find(part).expect("a part") as u32;
        Span::new(0, at, at + part.len() as u32)
    }

    fn whole(src: &str) -> Span {
        Span::new(0, 0, src.len() as u32)
    }

    fn run(src: &str, changes: &[&Change]) -> Option<String> {
        apply(src, whole(src), changes, &|_, slot| (slot == Slot::Element).then(|| "get(".to_string()))
    }

    #[test]
    fn insertions_at_one_place_nest() {
        let src = "a[i][j]";
        let mut inner = Change::default();
        inner.before(0, 0, vec![Piece::Found(whole(src), Slot::Element)]).replace(1, 2, 0, vec![", ".into()]).replace(
            3,
            4,
            0,
            vec![")".into()],
        );
        let mut outer = Change::default();
        outer.before(0, 0, vec!["GET(".into()]).replace(4, 5, 0, vec![", ".into()]).replace(6, 7, 0, vec![")".into()]);
        assert_eq!(run(src, &[&inner, &outer]).as_deref(), Some("GET(get(a, i), j)"));
        assert_eq!(run(src, &[&outer]).as_deref(), Some("GET(a[i], j)"));
        let mut both = Change::default();
        both.after(7, 0, vec![")".into()]).before(0, 0, vec!["(".into()]);
        let mut around = Change::default();
        around.after(7, 0, vec!["]".into()]).before(0, 0, vec!["[".into()]);
        assert_eq!(run(src, &[&both, &around]).as_deref(), Some("[(a[i][j])]"));
    }

    #[test]
    fn a_new_value_is_what_the_kernel_says() {
        let src = "l with { n = f(items, l.n) }";
        let (value, new) = (span(src, "l"), span(src, "f(items, l.n)"));
        let of = Rc::new(New { at: whole(src), value, name: "old".into(), always: false, new: vec![new] });
        let mut change = Change::default();
        change.replace(0, src.len() as u32, 0, vec![Piece::New(of.clone())]);
        change.replace(new.end - 4, new.end - 1, 0, vec![Piece::Field(of.clone(), "n".into())]);
        let found = |said: &'static str| apply(src, whole(src), &[&change], &|_, _| Some(said.to_string()));
        // The field `items` of the pattern would hide the variable that the new value uses.
        let parts = found("parts\nl\tL.l(\titems\tn 0\t_ auto").expect("a text");
        assert_eq!(parts, "match l { l(items1, n, _) => L.l(items1, f(items, n), auto) }");
        assert_eq!(found("place\nl\tL.l(\titems\tn 0").as_deref(), Some("L.l(l.items, f(items, l.n))"));
        assert_eq!(found("value\nl\tL.l(\titems\tn 0").as_deref(), Some("{ let old = l; L.l(old.items, f(items, old.n)) }"));
        // An old value that the new one does not use has no name: `n` could be a constructor.
        let mut alone = Change::default();
        alone.replace(0, src.len() as u32, 0, vec![Piece::New(of.clone())]).replace(new.start, new.end, 0, vec!["7".into()]);
        let parts = apply(src, whole(src), &[&alone], &|_, _| Some("parts\nl\tL.l(\titems\tn 0".to_string()));
        assert_eq!(parts.as_deref(), Some("match l { l(items1, _) => L.l(items1, 7) }"));
        // What it does not say is no text, and neither is a new value that is not there.
        assert_eq!(found("place"), None);
        assert_eq!(found("place\nl\tL.l(\tn 7"), None);
    }

    #[test]
    fn what_moves_takes_its_changes_along() {
        let src = "f(x: T, ghost lo: Eq(Bool, a, true)) -> R {}";
        let (ty, a) = (span(src, "Eq(Bool, a, true)"), span(src, "a, true"));
        let mut cond = Change::default();
        cond.replace(ty.start, a.start, 0, vec![]).replace(a.start + 1, ty.end, 0, vec![]);
        let mut wh = Change::default();
        let r = span(src, " {}").start;
        wh.replace(span(src, ", ghost").start, ty.end, 0, vec![]).after(r, 0, vec![" where ".into(), Piece::Source(ty)]);
        assert_eq!(run(src, &[&cond, &wh]).as_deref(), Some("f(x: T) -> R where a {}"));
        assert_eq!(run(src, &[&wh]).as_deref(), Some("f(x: T) -> R where Eq(Bool, a, true) {}"));
        assert_eq!(run(src, &[&cond]).as_deref(), Some("f(x: T, ghost lo: a) -> R {}"));
    }

    #[test]
    fn a_moved_end_belongs_to_what_moves() {
        let src = "f() where c {}";
        let c = span(src, "c {");
        let c = Span::new(0, c.start, c.start + 1);
        let mut full = Change::default();
        full.before(c.start, 0, vec!["Eq(".into()]).after(c.end, 0, vec![")".into()]);
        let mut wh = Change::default();
        wh.before(2, 0, vec!["ghost _: ".into(), Piece::Source(c)]).replace(3, c.end, 0, vec![]);
        assert_eq!(run(src, &[&full, &wh]).as_deref(), Some("f(ghost _: Eq(c)) {}"));
    }

    #[test]
    fn what_cannot_be_done_is_not() {
        let src = "abcdef";
        let (mut x, mut y, mut z) = (Change::default(), Change::default(), Change::default());
        x.replace(0, 3, 0, vec![]);
        y.replace(2, 5, 0, vec![]);
        z.before(1, 0, vec![Piece::Found(whole(src), Slot::Adds)]);
        assert_eq!(run(src, &[&x, &y]), None);
        assert_eq!(run(src, &[&z]), None);
    }
}
