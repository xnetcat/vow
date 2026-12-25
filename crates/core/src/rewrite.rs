//! Changes of a source text that leave its program the same: what `vow fmt --light` writes
//! shorter and `vow expand` in full (docs/LANGUAGE.md 3.7). The parser says where a short form
//! is or could be, and the kernel what each thing is that it leaves out.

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
    render(src, within, &edits, found)
}

fn render(src: &str, within: Span, edits: &[&Edit], found: &dyn Fn(Span, Slot) -> Option<String>) -> Option<String> {
    let mut out = String::new();
    let mut at = within.start;
    // The last piece of the source that was moved: what belongs to its end is with it.
    let mut moved: Option<Span> = None;
    let first = edits.partition_point(|e| e.span.start < within.start);
    for (i, e) in edits.iter().enumerate().skip(first) {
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
        for p in &e.by {
            match p {
                Piece::Text(t) => out.push_str(t),
                Piece::Source(s) => {
                    // All of it lies in what this edit takes away or outside of every edit, so
                    // this ends.
                    let own: Vec<&Edit> = edits
                        .iter()
                        .enumerate()
                        .filter(|(j, o)| {
                            *j != i && o.span.start >= s.start && o.span.end <= s.end && o.after.is_none_or(|from| s.start <= from)
                        })
                        .map(|(_, o)| *o)
                        .collect();
                    out.push_str(&render(src, *s, &own, found)?);
                    moved = Some(*s);
                }
                Piece::Found(at, slot) => out.push_str(&found(*at, *slot)?),
            }
        }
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
