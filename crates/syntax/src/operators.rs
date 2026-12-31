//! When a file has [`OPERATORS`] without an import: it names an interface of that module, or it calls a function of the
//! library that takes the function of such an interface (`by`, `docs/LANGUAGE.md` 5.14).

use std::cmp::Ordering;
use std::ops::Range;

/// The interfaces that the operators call, which are in [`OPERATORS`].
pub(crate) const OPERATED: [&str; 6] = ["Ord", "Equal", "Show", "Add", "Sub", "Mul"];
/// The module of the library that a file imports by naming one of its interfaces.
pub const OPERATORS: &str = "std/operators.vow";

/// The declarations of the library that have a parameter `by` one of these interfaces, in order, each with the most
/// arguments that a call has which leaves it out: with the types in front, and without. A test of the library compares this
/// with what [`crate::Globals::left_to_instances`] says.
pub const ASKING: &[(&str, usize, usize)] = &[
    ("arc.eq", 3, 2),
    ("box.eq", 3, 2),
    ("heap.First", 2, 2),
    ("heap.Heap", 1, 1),
    ("heap.Order", 1, 1),
    ("heap.Popped", 3, 3),
    ("heap.Replaced", 3, 3),
    ("heap.new", 1, 0),
    ("heap.new_ordered", 1, 0),
    ("heap.of_vec", 2, 1),
    ("intmap.eq", 3, 2),
    ("list.eq", 3, 2),
    ("map.eq", 3, 2),
    ("ordmap.Beside", 6, 6),
    ("ordmap.Found", 4, 4),
    ("ordmap.Inserted", 2, 2),
    ("ordmap.Map", 2, 2),
    ("ordmap.Place", 3, 3),
    ("ordmap.Removed", 2, 2),
    ("ordmap.Right", 3, 3),
    ("ordmap.new", 2, 0),
    ("ordmap.right_new", 2, 0),
    ("par.sort", 3, 2),
    ("sort.Preorder", 1, 1),
    ("sort.Sorted", 2, 2),
    ("sort.SortedArray", 3, 3),
    ("sort.array", 3, 1),
    ("sort.sorted", 2, 1),
    ("sort.sorted_array", 3, 1),
    ("sort.stable", 2, 1),
    ("sort.stable_keeps", 11, 10),
    ("sort.stable_len", 2, 1),
    ("sort.stable_moves", 2, 1),
    ("sort.stable_ordered", 9, 8),
    ("sort.stable_sorted", 2, 1),
    ("sort.vec", 2, 1),
    ("sort.vec_len", 2, 1),
    ("sort.vec_moves", 2, 1),
    ("sort.vec_ordered", 9, 8),
    ("table.eq", 4, 2),
    ("vec.eq", 3, 2),
];

/// Where `src` needs [`OPERATORS`]: at the name of one of its interfaces, such as `std.Ord`, or at a call that may take a
/// function of one, such as `sort.vec(v)`. In a comment it counts, too; that is only a module more.
///
/// A file of the `library` does not need it for a declaration that says `by std.Ord.le`, only a call of it does. Nor for
/// a comment, since its comments explain this.
pub fn names_operators(src: &str, library: bool) -> Option<Range<usize>> {
    let named = src.match_indices("std").find_map(|(at, _)| {
        // `std . Ord` is the same name.
        let rest = after_space(after_space(&src[at + "std".len()..]).strip_prefix('.')?);
        let word = &rest[..rest.find(|c| !part(c)).unwrap_or(rest.len())];
        let whole = whole(src, at) && OPERATED.contains(&word);
        (whole && !(library && (after_by(src, at) || in_comment(src, at)))).then(|| at..src.len() - rest.len() + word.len())
    });
    named.or_else(|| asks(src, library))
}

/// `src` without the space and the comments that it begins with.
fn after_space(src: &str) -> &str {
    let mut rest = src.trim_start();
    while let Some(comment) = rest.strip_prefix("//") {
        rest = comment[comment.find('\n').unwrap_or(comment.len())..].trim_start();
    }
    rest
}

/// `src` without the space and the comments that it ends with.
fn before_space(src: &str) -> &str {
    let mut rest = src;
    while rest.ends_with(char::is_whitespace) {
        rest = rest.trim_end();
        let line = rest.rfind('\n').map_or(0, |n| n + 1);
        rest = rest[line..].find("//").map_or(rest, |n| &rest[..line + n]);
    }
    rest
}

/// A character of a name.
fn part(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Whether what begins at `at` is no later part of a longer name.
fn whole(src: &str, at: usize) -> bool {
    !src[..at].ends_with(|c| part(c) || c == '.')
}

fn after_by(src: &str, at: usize) -> bool {
    src[..at].trim_end().strip_suffix("by").is_some_and(|before| !before.ends_with(part))
}

/// Whether there is a `//` before `at` in its line. In a text it counts, too.
fn in_comment(src: &str, at: usize) -> bool {
    src[src[..at].rfind('\n').map_or(0, |n| n + 1)..at].contains("//")
}

/// The first call in `src` of one of [`ASKING`] with few enough arguments.
fn asks(src: &str, library: bool) -> Option<Range<usize>> {
    // Every name begins with a word and a `.`. Going through the words is less than looking for each name.
    let mut from = 0;
    while let Some(dot) = src[from..].find('.').map(|n| from + n) {
        from = dot + 1;
        let module = before_space(&src[..dot]);
        let start = module.rfind(|c| !part(c)).map_or(0, |n| n + src[n..].chars().next().map_or(1, char::len_utf8));
        let function = after_space(&src[from..]);
        let at = src.len() - function.len();
        let end = src[at..].find(|c| !part(c)).map_or(src.len(), |n| at + n);
        let (module, function) = (&module[start..], &src[at..end]);
        let named = |name: &str| name.split_once('.').map(|(m, f)| (m, f).cmp(&(module, function)));
        let Ok(k) = ASKING.binary_search_by(|(name, ..)| named(name).unwrap_or(Ordering::Less)) else { continue };
        // `%` is no part of a name in a file.
        let (_, typed, short) = ASKING[k];
        let most = if begins_with_type(src, end) { typed } else { short };
        if whole(src, start) && !(library && in_comment(src, start)) && few(&src[end..], most) {
            return Some(start..end);
        }
    }
    None
}

/// Whether the first argument of the call whose name ends at `end` looks like a type: `Str`, `vec.Vec(T)`, `u8`, or a name that
/// the text declares as one. A type of another file with a small letter is not known here.
fn begins_with_type(src: &str, end: usize) -> bool {
    let Some(first) = after_space(&src[end..]).strip_prefix('(').map(after_space) else { return false };
    let mut word = &first[..first.find(|c| !part(c)).unwrap_or(first.len())];
    let path = word;
    let mut rest = &first[word.len()..];
    // The last one of a path: `Vec` in `vec.Vec(T)`.
    while let Some(next) = after_space(rest).strip_prefix('.').map(after_space) {
        word = &next[..next.find(|c| !part(c)).unwrap_or(next.len())];
        rest = &next[word.len()..];
    }
    let number =
        |w: &str| w.strip_prefix(['i', 'u', 'f']).is_some_and(|n| n == "size" || !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
    word.starts_with(char::is_uppercase)
        || number(word)
        || !path.is_empty()
            && word == path
            && src
                .match_indices("type")
                .any(|(at, t)| whole(src, at) && after_space(&src[at + t.len()..]).strip_prefix(path).is_some_and(|r| !r.starts_with(part)))
}

/// Whether `rest` begins with a list of at most `most` arguments, none of which is written as a function: with one the call
/// leaves none out.
fn few(rest: &str, most: usize) -> bool {
    let rest = after_space(rest);
    if !rest.starts_with('(') {
        return false;
    }
    let (mut depth, mut commas, mut chars) = (0, 0, rest.char_indices().peekable());
    // Whether an argument begins here.
    let mut begins = false;
    while let Some((at, c)) = chars.next() {
        match c {
            c if c.is_whitespace() => continue,
            '"' => {
                while let Some((_, c)) = chars.next() {
                    match c {
                        '"' => break,
                        '\\' => drop(chars.next()),
                        _ => {}
                    }
                }
            }
            '/' if chars.peek().is_some_and(|(_, c)| *c == '/') => {
                while chars.next_if(|(_, c)| *c != '\n').is_some() {}
                continue;
            }
            '(' | '[' | '{' => {
                depth += 1;
                begins = depth == 1;
                continue;
            }
            ')' | ']' | '}' => {
                depth -= 1;
                if depth == 0 {
                    // A comma behind the last argument is one too many.
                    return commas < most + usize::from(begins);
                }
            }
            ',' if depth == 1 => {
                commas += 1;
                begins = true;
                continue;
            }
            'f' if begins && rest[at..].strip_prefix("fn").is_some_and(|r| after_space(r).starts_with('(')) => return false,
            _ => {}
        }
        begins = false;
    }
    // The text is not finished, and somebody may be writing it.
    true
}
