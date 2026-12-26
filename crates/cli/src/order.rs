//! Threads that wait for each other: what `std/order.vow` may not be used for, and `vow check --waits` (docs/THREADS.md 4).

use std::collections::{BTreeSet, HashSet};

use vow_core::{Decl, Diag, Name, Span};
use vow_kernel::Env;
use vow_lower::Wait;

use crate::codes::E_ORDER_BY_HAND;
use crate::effects::{mentions, Mention};
use crate::json::Json;
use crate::load::WINDOW_START;
use crate::stack::{place_text, position, Place};
use crate::Checked;

/// What only `std/order.vow` may use: a turn, or a lock from a cell, that is made elsewhere has any level its maker writes.
const ITS_OWN: [&str; 4] = ["order.Turn.turn", "order.Lock.lock", "order.Row.row", "order.inside"];

/// The errors of a program that checked and has `std/order.vow`: a turn or a lock made by hand in `user`, its own declarations, and a
/// thread with two turns.
pub(crate) fn check(env: &Env, user: &[Decl], library: &HashSet<Name>) -> Vec<Diag> {
    if !library.contains("order.run") {
        return Vec::new();
    }
    let mut out = Vec::new();
    for f in user.iter().flat_map(Decl::fns) {
        mentions(f, &mut |m, span| {
            if let Mention::Global(name, _) = m {
                if ITS_OWN.contains(&&**name) {
                    let msg = format!("`{name}` outside of `std/order.vow`: nothing shows that its level is right");
                    let hint = "hint: `order.run` gives a thread its turn, and `order.new` and `order.row` make locks";
                    out.push(Diag::new(E_ORDER_BY_HAND, span, msg).note(hint));
                }
            }
        });
    }
    let window = env.decl(WINDOW_START).is_some();
    if out.is_empty() && (window || env.decl("main").is_some()) {
        out = vow_lower::check_order(env, window.then_some(WINDOW_START));
    }
    out
}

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
        if self.waits.is_empty() {
            return "no threads can wait for each other in a circle: each wait has its place in an order".into();
        }
        let mut out = format!("{} without a place in an order, so threads may wait for each other in a circle:\n", count(self.waits.len()));
        for w in &self.waits {
            let place = Place { name: w.decl.to_string(), span: w.span };
            out.push_str(&format!("  {}: {}\n", place_text(checked, &place), w.way.join(" -> ")));
        }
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
