//! What an editor can run: a program, its tests and its benchmarks.

use std::ops::Range;

use crate::names::Names;
use crate::outline::Kind;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Runs {
    Main,
    Test,
    Bench,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lens {
    pub runs: Runs,
    /// Of a test or a benchmark, as `--filter` takes it.
    pub name: String,
    pub at: Range<usize>,
}

/// What `names`, a text, has to run.
pub fn lenses(names: &Names) -> Vec<Lens> {
    let of = |item: &crate::outline::Item| {
        let (name, at) = item.name.clone()?;
        let name = name.strip_prefix(vow_syntax::BENCH).and_then(|n| n.strip_suffix('"')).map_or(name.clone(), str::to_string);
        let runs = match item.kind {
            Kind::Bench => Runs::Bench,
            Kind::Proc if name == "main" => Runs::Main,
            Kind::Proc if name.starts_with("test.") => Runs::Test,
            _ => return None,
        };
        Some(Lens { runs, name, at })
    };
    names.items.iter().filter_map(of).collect()
}
