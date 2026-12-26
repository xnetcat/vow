//! What the tests of the language server share: random edits, and what `vow check` says.
#![allow(dead_code)]

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use vow_cli::load::load_to_read;
use vow_cli::{check_loaded, new_checker, FIRST_USER_FILE};
use vow_core::Span;
use vow_lsp::engine::identity;

/// The root of the repository, as the engine names its files.
pub fn repository() -> PathBuf {
    identity(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
}

/// An empty directory for the test `name`.
pub fn directory(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("lsp-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a directory for the test");
    identity(&dir)
}

/// Runs `f` for each of `items` in a thread of its own.
pub fn at_once<T: Sync>(items: &[T], f: impl Fn(usize, &T) + Sync) {
    std::thread::scope(|s| {
        for (i, item) in items.iter().enumerate() {
            let f = &f;
            s.spawn(move || vow_core::stack::with_big_stack(|| f(i, item)));
        }
    });
}

/// xorshift64*.
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        ((self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) as usize) % n.max(1)
    }

    pub fn pick<'a, T>(&mut self, from: &'a [T]) -> &'a T {
        &from[self.below(from.len())]
    }
}

/// A replacement of bytes.
#[derive(Clone, Debug)]
pub struct Edit {
    pub range: std::ops::Range<usize>,
    pub text: String,
}

impl Edit {
    pub fn apply(&self, text: &str) -> String {
        format!("{}{}{}", &text[..self.range.start], self.text, &text[self.range.end..])
    }
}

fn boundary(text: &str, mut at: usize) -> usize {
    at = at.min(text.len());
    while !text.is_char_boundary(at) {
        at -= 1;
    }
    at
}

/// A change such as people and agents make, sensible or not.
pub fn edit(text: &str, r: &mut Random) -> Edit {
    let tokens = vow_syntax::tokens(text);
    let bytes = |t: &vow_syntax::Token| t.span.start as usize..t.span.end as usize;
    let at = boundary(text, r.below(text.len() + 1));
    match r.below(12) {
        // Typing.
        0 | 1 => {
            let new =
                *r.pick(&["x", " ", "\n", "(", ")", "}", "{", ".", ",", ";", "?", "0", "\"", "/", "é", "𝕏", "-", "auto", "// c\n", "fn "]);
            Edit { range: at..at, text: new.into() }
        }
        2 => Edit { range: at..boundary(text, at + 1 + r.below(12)).max(at), text: String::new() },
        // A token for another one of the same text.
        3..=6 if tokens.len() > 2 => {
            let (to, from) = (r.below(tokens.len()), r.below(tokens.len()));
            Edit { range: bytes(&tokens[to]), text: text[bytes(&tokens[from])].to_string() }
        }
        7 if !tokens.is_empty() => Edit { range: bytes(&tokens[r.below(tokens.len())]), text: String::new() },
        // Declarations that move, vanish, or are there twice.
        8..=10 => {
            let items = vow_lsp::outline::items(&tokens);
            if items.is_empty() {
                return Edit { range: at..at, text: "fn f() -> i64 { 1 }\n".into() };
            }
            let (a, b) = (r.below(items.len()), r.below(items.len()));
            let (a, b) = (items[a.min(b)].span.clone(), items[a.max(b)].span.clone());
            match r.below(3) {
                0 => Edit { range: a, text: String::new() },
                1 => Edit { range: b.end..b.end, text: format!("\n{}\n", &text[a]) },
                _ if a.end <= b.start => {
                    let swapped = format!("{}{}{}", &text[b.clone()], &text[a.end..b.start], &text[a.clone()]);
                    Edit { range: a.start..b.end, text: swapped }
                }
                _ => Edit { range: at..at, text: "\n\n".into() },
            }
        }
        // A whole new text.
        _ if r.below(8) == 0 => {
            Edit { range: 0..text.len(), text: r.pick(&["", "fn", "import \"", "\u{feff}", "fn f() -> i64 { ? }"]).to_string() }
        }
        _ => Edit { range: at..at, text: format!("{}", r.below(1000)) },
    }
}

/// A diagnostic, with the path of its file.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Said {
    pub path: PathBuf,
    pub code: String,
    pub range: (u32, u32),
    pub message: String,
    pub notes: Vec<String>,
}

/// What `vow check PATH` says when the files have the texts `open`.
pub fn fresh(path: &Path, shown: &str, open: &HashMap<PathBuf, String>, cached: bool) -> Vec<Said> {
    let text = open.get(path).cloned();
    let loaded = load_to_read(shown, text, FIRST_USER_FILE, &|p| open.get(p).cloned()).expect("the root is there");
    let checked = check_loaded(new_checker(!cached, true), &loaded);
    let said = checked.diags.iter().map(|d| {
        let none = d.span == Span::NONE;
        let file = d.span.file.checked_sub(FIRST_USER_FILE).and_then(|i| loaded.files.get(i as usize));
        Said {
            path: if none { path.to_path_buf() } else { file.map(|f| f.canon.clone()).unwrap_or_default() },
            code: d.code.to_string(),
            range: if none { (0, 0) } else { (d.span.start, d.span.end) },
            message: d.message.clone(),
            notes: d.notes.clone(),
        }
    });
    said.collect()
}

/// Whether `code` belongs to loading or to the front end, whose errors keep `vow check` from
/// running the checkers.
pub fn is_front(code: &str) -> bool {
    // What the parser says of `ends`.
    matches!(code, "E2704" | "E2705") || !code.starts_with("E2") && !code.starts_with("E3") && code != "E5050"
}
