//! Names that a program may have meant instead of one that does not exist.

/// The most names that a note lists.
const LISTED: usize = 3;

/// The names among `known` closest to `name`, the closest first; none when all are unlike it.
pub(crate) fn similar<'a>(name: &str, known: impl Iterator<Item = &'a str>) -> Vec<&'a str> {
    let wanted = name.to_lowercase();
    let mut found: Vec<(usize, usize, &str)> =
        known.filter_map(|k| Some((distance(&wanted, &k.to_lowercase())?, k.len(), k))).collect();
    found.sort_unstable();
    found.dedup();
    found.into_iter().take(LISTED).map(|(_, _, k)| k).collect()
}

/// The part before the last dot, or nothing, and the part after it.
fn split(name: &str) -> (&str, &str) {
    name.rsplit_once('.').unwrap_or(("", name))
}

/// How unlike two names in lower case are, or `None` if nobody would mistake one for the
/// other: a few letters differ, the same word is in another module, or one word starts with
/// the other and is not much longer.
fn distance(a: &str, b: &str) -> Option<usize> {
    let ((module_a, word_a), (module_b, word_b)) = (split(a), split(b));
    let allowed = (a.len().max(b.len()) / 4).max(usize::from(a.len() > 2));
    if a.len().abs_diff(b.len()) <= allowed {
        let n = edits(a.as_bytes(), b.as_bytes());
        if n <= allowed {
            return Some(n);
        }
    }
    if word_a == word_b {
        return Some(allowed + 1);
    }
    let shorter = word_a.starts_with(word_b) && word_b.len() * 2 >= word_a.len();
    let starts = word_a.len().min(word_b.len()) > 2 && (shorter || word_b.starts_with(word_a));
    let near = module_a == module_b || module_a.is_empty();
    (starts && near).then_some(allowed + 2)
}

/// The fewest letters to insert, delete or replace, or neighbours to swap, that make `a` to `b`.
fn edits(a: &[u8], b: &[u8]) -> usize {
    let mut rows: Vec<Vec<usize>> = vec![(0..=b.len()).collect()];
    for i in 1..=a.len() {
        let mut row = vec![i];
        for j in 1..=b.len() {
            let replaced = rows[i - 1][j - 1] + usize::from(a[i - 1] != b[j - 1]);
            let mut n = replaced.min(rows[i - 1][j] + 1).min(row[j - 1] + 1);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                n = n.min(rows[i - 2][j - 2] + 1);
            }
            row.push(n);
        }
        rows.push(row);
    }
    rows[a.len()][b.len()]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_what_was_meant() {
        let known = ["io.print_i64", "io.print_str", "Str.len", "Str.push", "vec.push", "vec.len", "count", "i64", "index"];
        let find = |name| similar(name, known.into_iter());
        assert_eq!(find("io.print"), ["io.print_i64", "io.print_str"]);
        assert_eq!(find("print_i64"), ["io.print_i64"]);
        assert_eq!(find("print"), ["io.print_i64", "io.print_str"]);
        assert_eq!(find("Vec.push"), ["vec.push", "Str.push"]);
        assert_eq!(find("Str.length"), ["Str.len"]);
        assert_eq!(find("cuont"), ["count"]);
        assert_eq!(find("indx"), ["index"]);
        assert_eq!(find("int"), ["i64"; 0]);
        assert_eq!(find("k"), ["i64"; 0]);
        assert_eq!(find("lengthen"), ["i64"; 0]);
        assert_eq!((edits(b"", b"abc"), edits(b"abc", b"abc"), edits(b"ab", b"ba"), edits(b"kitten", b"sitting")), (3, 0, 1, 3));
    }
}
