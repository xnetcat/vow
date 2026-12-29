//! The comments of a text, for whoever writes one anew: `vow fmt`, the fixes of `vow lint`, the changes of an editor. Each of
//! them compares what it has made with what was there.

use std::ops::Range;

/// The comments of `src`, each from its `//` to the end of its line without the space there. What a string says is none.
pub fn comments(src: &str) -> Vec<Range<usize>> {
    let mut out = Vec::new();
    let mut end = 0;
    for t in crate::tokens(src) {
        let gap = src.get(end..t.span.start as usize).unwrap_or_default();
        let mut line = end;
        for l in gap.split_inclusive('\n') {
            if let Some(at) = l.find("//") {
                out.push(line + at..line + l.trim_end().len());
            }
            line += l.len();
        }
        end = end.max(t.span.end as usize);
    }
    out
}

/// Whether `after`, made from `before`, has its comments: each of them, once, with the same words and in the same order, but
/// for those that lie in `gone`, which somebody asked to remove as a whole.
pub fn keeps_comments(before: &str, after: &str, gone: &[Range<usize>]) -> bool {
    let left = |c: &Range<usize>| !gone.iter().any(|g| g.start <= c.start && c.end <= g.end);
    let had = comments(before).into_iter().filter(left).map(|c| &before[c]);
    had.eq(comments(after).into_iter().map(|c| &after[c]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_is_a_comment() {
        let src = "// a\r\nfn f() -> Str { \"// no\" } // b  \n\n  // c // d\nfn g() -> Str { $\"{1} // no {2}\" }//e";
        let found: Vec<&str> = comments(src).into_iter().map(|c| &src[c]).collect();
        assert_eq!(found, ["// a", "// b", "// c // d", "//e"]);
        assert_eq!(comments("").len() + comments("fn").len() + comments("\n\n").len(), 0);
        let whole = 0..2;
        assert_eq!(comments("//"), [whole]);
    }

    #[test]
    fn what_is_kept() {
        let src = "a // 1\nb // 2\nc";
        let (line, half) = (7..14, 7..12);
        assert!(keeps_comments(src, "// 1\n// 2", &[]));
        assert!(!keeps_comments(src, "b // 2\na // 1\nc", &[]));
        assert!(!keeps_comments(src, "a // 1\nb // 2 c", &[]));
        assert!(!keeps_comments(src, "a // 1\na // 1\nb // 2", &[]));
        assert!(!keeps_comments(src, "a // 1\nc", &[]) && keeps_comments(src, "a // 1\nc", &[line]));
        // Half of a comment is no whole one.
        assert!(!keeps_comments(src, "a // 1\nc", &[half]));
    }
}
