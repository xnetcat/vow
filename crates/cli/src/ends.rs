//! `vow check --ends`: which procs of a program end, and what is in the way in the others (docs/LANGUAGE.md 5.12).

use vow_core::shown::written;
use vow_core::{Ends, FnKind, Span};
use vow_kernel::Endless;

use crate::json::Json;
use crate::stack::{place_text, position, Place};
use crate::Checked;

/// A proc of the user's files.
pub struct Proc {
    pub place: Place,
    pub ends: Ends,
    /// What may go on for ever, in the order of the text.
    pub open: Vec<Endless>,
}

/// What `vow check --ends` says.
pub struct Report {
    pub procs: Vec<Proc>,
}

impl Report {
    /// For a program that checked.
    pub fn of(checked: &Checked) -> Report {
        let env = checked.checker.env();
        let procs = checked.user_decls.iter().flat_map(|d| d.fns()).filter(|f| f.kind == FnKind::Proc);
        let procs = procs.map(|f| Proc {
            place: Place { name: written(&f.name).into_owned(), span: f.span },
            ends: f.ends,
            open: env.endless(&f.name),
        });
        Report { procs: procs.collect() }
    }

    pub fn text(&self, checked: &Checked) -> String {
        let ends = self.procs.iter().filter(|p| p.ends == Ends::Always).count();
        let mut out = format!("{ends} of {} procs end\n", self.procs.len());
        for p in self.procs.iter().filter(|p| p.ends != Ends::Always) {
            let known = p.ends == Ends::Forever;
            out.push_str(&format!("{}: {}", if known { "goes on `forever`" } else { "not known to end" }, place_text(checked, &p.place)));
            if let Some(o) = p.open.iter().find(|o| known || !o.forever) {
                let at = position(checked, o.span).map_or_else(String::new, |(file, line, col)| format!(" ({file}:{line}:{col})"));
                out.push_str(&format!(": it {}{at}", written(&o.what)));
            }
            out.push('\n');
        }
        out
    }

    pub fn json(&self, checked: &Checked) -> Json {
        let number = |n: usize| Json::Num(i64::try_from(n).unwrap_or(i64::MAX));
        let at = |span: Span| {
            let found = position(checked, span);
            found.map_or(Vec::new(), |(file, line, col)| vec![("file", Json::str(file)), ("line", number(line)), ("column", number(col))])
        };
        let open = |o: &Endless| {
            let mut out = vec![("what", Json::str(&*written(&o.what))), ("forever", Json::Bool(o.forever))];
            out.extend(at(o.span));
            Json::Obj(out)
        };
        let one = |p: &Proc| {
            let word = match p.ends {
                Ends::Always => "ends",
                Ends::Forever => "forever",
                Ends::Unsaid => "unknown",
            };
            let mut out = vec![("name", Json::str(p.place.name.clone())), ("ends", Json::str(word))];
            out.extend(at(p.place.span));
            out.push(("open", Json::Arr(p.open.iter().map(open).collect())));
            Json::Obj(out)
        };
        Json::Arr(self.procs.iter().map(one).collect())
    }
}
