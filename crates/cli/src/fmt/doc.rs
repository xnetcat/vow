//! A small layout engine (after Wadler's "A prettier printer"): a document says where
//! lines may be broken, and [`print`] breaks as few of them as keep lines within
//! [`WIDTH`] columns.

/// The column the layout stays within where the code allows.
pub const WIDTH: usize = 100;
const INDENT: usize = 2;

pub enum Doc {
    Text(String),
    /// Text with more lines after it, each indented like the code around it.
    Lines(String, Vec<String>),
    /// A space, or a line break when its group is broken.
    Line,
    /// Nothing, or a line break when its group is broken.
    Soft,
    /// Always a line break.
    Hard,
    /// An empty line before what follows, at a place where a line has been broken.
    Blank,
    /// A comment: ends its line. With `own_line` it also starts one.
    Comment {
        text: String,
        own_line: bool,
    },
    Concat(Vec<Doc>),
    /// Line breaks inside are indented one step more.
    Nest(Box<Doc>),
    /// Printed on one line if it fits, otherwise its own `Line`s and `Soft`s all break.
    Group {
        docs: Box<Doc>,
        forced: bool,
    },
    /// A group that is broken only when nothing before it on its line can be.
    Last(Box<Doc>),
    /// Text only when the group around is broken (a trailing comma).
    IfBroken(&'static str),
    /// Items separated by a space or, for each item that does not fit, a line break;
    /// `indent` indents the items after a break.
    Fill {
        items: Vec<Doc>,
        indent: bool,
    },
    /// The arguments of a call, of which the last one is a lambda with a block: when they do not fit on one line but
    /// all up to the `{` does, they stay on the line, and the block is indented like one of a statement. Otherwise
    /// they are on lines of their own, indented one step more, with a comma at the end.
    Call(Vec<Doc>),
}

/// A token: a string over several lines, whose last line is only its closing quotes, is written with these
/// lines indented like the code around it. A text on one line, whose values have such strings, stays as it is.
pub fn literal(s: &str) -> Doc {
    if !s.trim_start_matches(['$', 'r', '#']).starts_with("\"\"\"") {
        return text(s);
    }
    let mut lines = s.split('\n').map(|l| l.strip_suffix('\r').unwrap_or(l));
    let (Some(first), Some(last)) = (lines.next(), lines.next_back()) else { return text(s) };
    let indent = &last[..last.len() - last.trim_start().len()];
    let inside = lines.map(|l| l.strip_prefix(indent).unwrap_or("").to_string());
    Doc::Lines(first.trim_end().to_string(), inside.chain([last.trim_start().to_string()]).collect())
}

pub fn text(s: impl Into<String>) -> Doc {
    Doc::Text(s.into())
}

/// Whether `d` holds a break that happens whatever the width.
fn forced(d: &Doc) -> bool {
    match d {
        Doc::Hard | Doc::Blank | Doc::Comment { .. } => true,
        Doc::Concat(v) | Doc::Fill { items: v, .. } | Doc::Call(v) => v.iter().any(forced),
        Doc::Nest(d) | Doc::Last(d) => forced(d),
        Doc::Group { forced, .. } => *forced,
        // A text with strings over several lines in it.
        Doc::Text(s) => s.contains('\n'),
        Doc::Lines(..) | Doc::Line | Doc::Soft | Doc::IfBroken(_) => false,
    }
}

pub fn group(d: Doc) -> Doc {
    let forced = forced(&d);
    Doc::Group { docs: Box::new(d), forced }
}

pub fn nest(d: Doc) -> Doc {
    Doc::Nest(Box::new(d))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Flat,
    Broken,
}

type Cmd<'a> = (usize, Mode, &'a Doc);

/// Whether `first`, then what follows it up to the next possible line break, fits in
/// `room` columns.
fn fits(room: usize, first: Cmd, rest: &[Cmd]) -> bool {
    let mut room = room as isize;
    let mut todo = vec![first];
    let mut next_rest = rest.len();
    loop {
        let Some((indent, mode, d)) = todo.pop().or_else(|| {
            next_rest = next_rest.checked_sub(1)?;
            Some(rest[next_rest])
        }) else {
            return true;
        };
        match d {
            Doc::Text(s) => room -= s.chars().count() as isize,
            Doc::Lines(s, _) => return room >= s.chars().count() as isize,
            Doc::Line if mode == Mode::Flat => room -= 1,
            Doc::Soft if mode == Mode::Flat => {}
            // A comment ends the line, and may run past the width.
            Doc::Line | Doc::Soft | Doc::Hard | Doc::Blank | Doc::Comment { .. } => return true,
            Doc::Concat(v) => todo.extend(v.iter().rev().map(|d| (indent, mode, d))),
            Doc::Nest(d) => todo.push((indent, mode, d)),
            Doc::Group { docs, forced } => {
                let mode = if *forced { Mode::Broken } else { mode };
                todo.push((indent, mode, docs));
            }
            Doc::Last(d) => todo.push((indent, Mode::Flat, d)),
            Doc::IfBroken(s) => {
                if mode == Mode::Broken {
                    room -= s.len() as isize;
                }
            }
            // The line may end in front of the first argument.
            Doc::Call(_) if mode == Mode::Broken => return true,
            Doc::Fill { items, .. } | Doc::Call(items) => {
                for (i, item) in items.iter().enumerate().rev() {
                    todo.push((indent, mode, item));
                    if i > 0 {
                        todo.push((indent, mode, &Doc::Line));
                    }
                }
            }
        }
        if room < 0 {
            return false;
        }
    }
}

/// Whether the arguments of a [`Doc::Call`] fit into `room` columns up to the first `{` of the last one, with no line broken before it.
fn fits_to_block(room: usize, items: &[Doc]) -> bool {
    let mut room = room as isize;
    for (i, item) in items.iter().enumerate() {
        let last = i + 1 == items.len();
        let mut todo = vec![item];
        while let Some(d) = todo.pop() {
            match d {
                Doc::Text(s) => {
                    room -= s.chars().count() as isize;
                    if last && s.starts_with('{') {
                        return room >= 0;
                    }
                }
                Doc::Lines(..) => return false,
                Doc::Line => room -= 1,
                Doc::Soft | Doc::IfBroken(_) => {}
                Doc::Hard | Doc::Blank | Doc::Comment { .. } => return false,
                Doc::Concat(v) => todo.extend(v.iter().rev()),
                Doc::Fill { items: v, .. } | Doc::Call(v) => {
                    room -= v.len().saturating_sub(1) as isize;
                    todo.extend(v.iter().rev());
                }
                Doc::Nest(d) | Doc::Last(d) | Doc::Group { docs: d, .. } => todo.push(d),
            }
            if room < 0 {
                return false;
            }
        }
        room -= 1;
    }
    false
}

struct Out {
    text: String,
    column: usize,
    /// A line break that is due before the next text, with its indentation.
    pending: Option<usize>,
    blank: bool,
    /// Whether the last thing written is a comment, after which only a new line may come.
    closed: bool,
}

impl Out {
    fn newline(&mut self, indent: usize) {
        self.pending = Some(indent);
    }

    fn write(&mut self, s: &str, indent: usize) {
        if self.closed && self.pending.is_none() {
            self.pending = Some(indent);
        }
        if let Some(indent) = self.pending.take() {
            if !self.text.is_empty() {
                self.text.truncate(self.text.trim_end_matches(' ').len());
                self.text.push('\n');
                if self.blank {
                    self.text.push('\n');
                }
            }
            self.text.extend(std::iter::repeat_n(' ', indent));
            self.column = indent;
            self.blank = false;
            self.closed = false;
            // The space before a token is not needed where a comment has sent that to a new line.
            if s == " " {
                return;
            }
        }
        self.text.push_str(s);
        self.column += s.chars().count();
    }

    /// Whether the line so far is what follows a closing bracket, such as `) -> R`.
    fn after_closing(&self) -> bool {
        self.text.rsplit('\n').next().is_some_and(|l| l.trim_start().starts_with(')'))
    }

    /// The columns left on the line the next text goes on, which is a new one after a comment: that has
    /// the `indent` of the text.
    fn room(&self, indent: usize) -> usize {
        let column = if self.closed { indent } else { self.column };
        WIDTH.saturating_sub(self.pending.unwrap_or(column))
    }
}

pub fn print(doc: &Doc) -> String {
    let mut out = Out { text: String::new(), column: 0, pending: None, blank: false, closed: false };
    run(&mut out, &mut Vec::new(), 0, (0, Mode::Broken, doc));
    let mut text = out.text;
    if !text.is_empty() {
        text.push('\n');
    }
    text
}

/// Prints a fill item by item, each to completion before the next is placed.
fn fill<'a>(out: &mut Out, todo: &mut Vec<Cmd<'a>>, indent: usize, mode: Mode, items: &'a [Doc], step: bool) {
    let Some((first, rest)) = items.split_first() else { return };
    if mode == Mode::Flat {
        for (i, item) in items.iter().enumerate().rev() {
            todo.push((indent, Mode::Flat, item));
            if i > 0 {
                todo.push((indent, Mode::Flat, &Doc::Line));
            }
        }
        return;
    }
    let base = todo.len();
    let flat_first = !forced(first) && fits(out.room(indent), (indent, Mode::Flat, first), if rest.is_empty() { todo } else { &[] });
    run(out, todo, base, (indent, if flat_first { Mode::Flat } else { Mode::Broken }, first));
    let mut broke = !flat_first;
    let inner = if step { indent + INDENT } else { indent };
    for (i, item) in rest.iter().enumerate() {
        let after: &[Cmd] = if i + 1 == rest.len() { todo } else { &[] };
        // A forced break inside an item ends its first line, so only that has to fit.
        let mode = if forced(item) { Mode::Broken } else { Mode::Flat };
        // Plain operands after a broken item start a line of their own; what follows a
        // closing bracket, such as `-> R`, may stay on it.
        let same_line = !out.closed
            && out.pending.is_none()
            && (!broke || out.text.ends_with(')') || (step && out.after_closing()))
            && fits(out.room(inner).saturating_sub(1), (inner, mode, item), after);
        if same_line {
            out.write(" ", indent);
            run(out, todo, base, (indent, mode, item));
            broke = mode == Mode::Broken;
        } else {
            out.newline(inner);
            let after: &[Cmd] = if i + 1 == rest.len() { todo } else { &[] };
            let flat = !forced(item) && fits(out.room(inner), (inner, Mode::Flat, item), after);
            run(out, todo, base, (inner, if flat { Mode::Flat } else { Mode::Broken }, item));
            broke = !flat;
        }
    }
}

/// Prints one command and everything it pushes, leaving `todo` as it was.
fn run<'a>(out: &mut Out, todo: &mut Vec<Cmd<'a>>, base: usize, cmd: Cmd<'a>) {
    todo.push(cmd);
    while todo.len() > base {
        let Some((indent, mode, d)) = todo.pop() else { break };
        match d {
            Doc::Text(s) => out.write(s, indent),
            Doc::Lines(first, rest) => {
                out.write(first, indent);
                for l in rest {
                    out.text.push('\n');
                    out.column = if l.is_empty() { 0 } else { indent };
                    out.text.extend(std::iter::repeat_n(' ', out.column));
                    out.text.push_str(l);
                    out.column += l.chars().count();
                }
            }
            Doc::Line if mode == Mode::Flat => out.write(" ", indent),
            Doc::Soft if mode == Mode::Flat => {}
            Doc::Line | Doc::Soft | Doc::Hard => out.newline(indent),
            Doc::Blank => out.blank = true,
            Doc::Comment { text, own_line } => {
                // After another comment there is no line to stay on.
                if *own_line || out.closed {
                    out.newline(indent);
                    out.write(text, indent);
                } else {
                    let pending = out.pending.take();
                    out.write(" ", indent);
                    out.write(text, indent);
                    out.pending = pending;
                }
                out.closed = true;
            }
            Doc::Concat(v) => todo.extend(v.iter().rev().map(|d| (indent, mode, d))),
            Doc::Last(d) => todo.push((indent, mode, d)),
            Doc::Nest(d) => todo.push((indent + INDENT, mode, d)),
            Doc::Group { docs, forced } => {
                let flat = !forced && (mode == Mode::Flat || fits(out.room(indent), (indent, Mode::Flat, docs), todo));
                todo.push((indent, if flat { Mode::Flat } else { Mode::Broken }, docs));
            }
            Doc::IfBroken(s) => {
                if mode == Mode::Broken {
                    out.write(s, indent);
                }
            }
            Doc::Fill { items, indent: step } => fill(out, todo, indent, mode, items, *step),
            Doc::Call(items) if mode == Mode::Flat => fill(out, todo, indent, mode, items, false),
            Doc::Call(items) if fits_to_block(out.room(indent), items) => {
                for (i, item) in items.iter().enumerate().rev() {
                    todo.push((indent, if i + 1 == items.len() { Mode::Broken } else { Mode::Flat }, item));
                    if i > 0 {
                        todo.push((indent, Mode::Flat, &Doc::Line));
                    }
                }
            }
            Doc::Call(items) => {
                out.newline(indent + INDENT);
                fill(out, todo, indent + INDENT, mode, items, false);
                out.write(",", indent + INDENT);
                out.newline(indent);
            }
        }
    }
}
