//! `vow check --waits`: threads that wait for each other without an order (docs/THREADS.md 4). What `std/order.vow` may not be used for is
//! found by `vow_lower::check_whole`.

use std::collections::BTreeSet;

use vow_core::{Diag, Span};
use vow_lower::Wait;

use crate::json::Json;
use crate::load::WINDOW_START;
use crate::stack::{place_text, position, Place};
use crate::Checked;

/// What the list does not have.
const NOT_SEEN: &str =
    "not looked at: loops that ask again and again, writing, other processes, C, and what is waited for outside without a lock";

/// What `vow check --waits` says.
pub struct Report {
    pub waits: Vec<Wait>,
}

impl Report {
    /// For a checked program with a `main`, or for a page with its `window` (`load::load_window`).
    pub fn of(checked: &Checked, window: bool) -> Result<Report, Vec<Diag>> {
        let own: BTreeSet<u32> = checked.user_decls.iter().map(|d| d.span().file).collect();
        let library: Vec<u32> = (0..checked.sources.len() as u32).filter(|f| !own.contains(f)).collect();
        Ok(Report { waits: vow_lower::waits(checked.checker.env(), window.then_some(WINDOW_START), &library)? })
    }

    pub fn text(&self, checked: &Checked) -> String {
        let of = |outside: bool| self.waits.iter().filter(|w| w.outside == outside).collect::<Vec<_>>();
        let (inside, outside) = (of(false), of(true));
        let mut out = String::new();
        if inside.is_empty() {
            out.push_str("every wait for a lock, a channel, a cell or a token has its place in an order: no threads wait for each other in a circle there\n");
        } else {
            let places = count(inside.len());
            out.push_str(&format!("{places} without a place in an order, so threads may wait for each other in a circle:\n"));
            inside.iter().for_each(|w| out.push_str(&line(checked, w)));
        }
        if !outside.is_empty() {
            let places = count(outside.len());
            out.push_str(&format!(
                "{places} for something outside while the thread may have a lock, which nobody else gets until it comes:\n"
            ));
            outside.iter().for_each(|w| out.push_str(&line(checked, w)));
        }
        out.push_str(NOT_SEEN);
        out
    }

    pub fn json(&self, checked: &Checked) -> Json {
        let number = |n: usize| Json::Num(i64::try_from(n).unwrap_or(i64::MAX));
        let at = |span: Span| {
            let found = position(checked, span);
            found.map_or(Vec::new(), |(file, line, col)| vec![("file", Json::str(file)), ("line", number(line)), ("column", number(col))])
        };
        let one = |w: &Wait| {
            let mut out = vec![("name", Json::str(w.decl.to_string()))];
            out.extend(at(w.span));
            out.push(("way", Json::Arr(w.way.iter().map(|n| Json::str(n.clone())).collect())));
            out.push(("outside", Json::Bool(w.outside)));
            Json::Obj(out)
        };
        Json::Arr(self.waits.iter().map(one).collect())
    }
}

fn count(n: usize) -> String {
    if n == 1 {
        "1 place waits".into()
    } else {
        format!("{n} places wait")
    }
}

fn line(checked: &Checked, w: &Wait) -> String {
    let place = Place { name: w.decl.to_string(), span: w.span };
    format!("  {}: {}\n", place_text(checked, &place), w.way.join(" -> "))
}
